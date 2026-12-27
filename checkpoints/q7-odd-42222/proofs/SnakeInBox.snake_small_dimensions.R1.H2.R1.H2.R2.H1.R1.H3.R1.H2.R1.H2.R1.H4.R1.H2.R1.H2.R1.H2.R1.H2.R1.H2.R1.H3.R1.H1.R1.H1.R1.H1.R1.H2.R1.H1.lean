import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2481343 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3195197) (lf 286725) (lf 286725)) (lf 1335331) (lf 34638576148511) (lf 70375053164576)) (node (node (lf 6198790635083801870468) (lf 14362001415) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 56628540203047) (lf 125907571875973) (lf 7047274537)) (node (node (lf 5704425491) (lf 126455917625396) (lf 5704425491) (lf 5704425491)) (lf 3984766962290204639244) (lf 3984911095072614285324) (lf 17248936173)) (node (node (lf 119307817394313) (lf 15436734566) (lf 119307817394313) (lf 119307817394313)) (lf 12550824083) (lf 52232641470535) (lf 69827243663423))) (node (node (node (lf 1089541) (lf 3260747) (lf 1089541) (lf 1089541)) (lf 8338730055520019054755) (lf 140200686117023) (lf 15772442787)) (node (node (lf 9961593105864873607174) (lf 109961363914776) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 22542605918217) (lf 1646665) (lf 1049465172316979368)) (node (node (lf 99516071190661) (lf 13087752250) (lf 99516071190661) (lf 99516071190661)) (lf 11879702699) (lf 1695943) (lf 1007667)) (node (lf 120409073868947) (lf 34638307581975) (lf 119311441666201) (lf 2105473))) (node (node (node (lf 11074183301) (lf 3211631) (lf 11074183301) (lf 11074183301)) (lf 55528357404677) (lf 141300197630113) (lf 1062975421309026468)) (node (node (lf 5435957257) (lf 11274936360) (lf 5435957257) (lf 5435957257)) (lf 6789194545579406164104) (lf 119310502109321) (lf 59930162339885)) (node (node (lf 84023517546408279781031942) (lf 15302393956) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 11879702701) (lf 5704933395) (lf 17114783975)) (node (lf 1302559) (lf 101717107974313) (lf 14967070875) (lf 3350935))) (node (node (node (lf 40134925950981) (lf 12214919222) (lf 40134925950981) (lf 40134925950981)) (lf 125906229502117) (lf 1613893) (lf 131407143526567)) (node (node (lf 1812127763) (lf 116559775957036) (lf 1812127763) (lf 1812127763)) (lf 102815948431523) (lf 1679555) (lf 1957999)) (node (node (lf 18143619768341) (lf 17046683715) (lf 18143619768341) (lf 18143619768341)) (lf 3959857203) (lf 46734747664404) (lf 2056379)) (node (lf 14966579355) (lf 4501284810151336230954) (lf 8523604059) (lf 3227927)))) (node (node (node (node (lf 548883) (lf 3350935) (lf 548883) (lf 548883)) (lf 6644080675) (lf 69823216672815) (lf 6913040483)) (node (node (lf 3020038157) (lf 15435874311) (lf 3020038157) (lf 3020038157)) (lf 127004935774371) (lf 7822338331541218279556) (lf 57731139051561)) (node (node (lf 5704458261) (lf 12214362166) (lf 5704458261) (lf 5704458261)) (lf 8707655931444491223180) (lf 14027432077) (lf 17248919785)) (node (node (lf 7969822190145161576596) (lf 125358553464916) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 29140413874196) (lf 51682885648406) (lf 576530579479969854))) (node (node (node (lf 4630585349) (lf 3211601) (lf 4630585349) (lf 4630585349)) (lf 55528088969251) (lf 140200551866543) (lf 59930162274341)) (node (node (lf 1302663) (lf 117657945423896) (lf 1302663) (lf 1302663)) (lf 57727649128485) (lf 44535120437257) (lf 7449960547)) (node (node (lf 810731505810817156) (lf 116560715481146) (lf 810731505810817156) (lf 810731505810817156)) (lf 11745452199) (lf 5436448841) (lf 67076786634802)) (node (lf 2214813717) (lf 34088551759894) (lf 119311374549144) (lf 17249067201))) (node (node (node (lf 1105927) (lf 3252619) (lf 1105927) (lf 1105927)) (lf 99517145063587) (lf 1153027620231053472) (lf 57731273252903)) (node (node (lf 10805715085) (lf 125355600674856) (lf 10805715085) (lf 10805715085)) (lf 8560118009301034123400) (lf 8560226109437932765320) (lf 15906726061)) (node (node (lf 100615985504407) (lf 13423370312) (lf 100615985504407) (lf 100615985504407)) (lf 106114751766697) (lf 14430150867) (lf 16577781943)) (node (lf 2080595991) (lf 101717107875993) (lf 6241869909) (lf 3326217))) (node (node (node (lf 40134926082057) (lf 1572999) (lf 40134926082057) (lf 40134926082057)) (lf 8412526040113757855906) (lf 46734143692805) (lf 135805189808295)) (node (node (lf 10403094675) (lf 139649520484396) (lf 10403094675) (lf 10403094675)) (lf 837765199746654370) (lf 1925327) (lf 69826438291503)) (node (node (lf 13745371906056) (lf 116561655005256) (lf 13745371906056) (lf 13745371906056)) (lf 3691405347) (lf 121510330785989) (lf 16846250171)) (node (lf 1318945) (lf 1126004372998078634) (lf 69825364451415) (lf 3244315)))) (node (node (node (node (lf 1335429) (lf 3211591) (lf 1335429) (lf 1335429)) (lf 11476967587) (lf 106115691405495) (lf 6913024035)) (node (node (lf 112711552868493) (lf 92369177608216) (lf 112711552868493) (lf 112711552868493)) (lf 100617059360931) (lf 56630687899719) (lf 128108608659625)) (node (node (lf 3556941829) (lf 13893025846) (lf 3556941829) (lf 3556941829)) (lf 1433647) (lf 15906611405) (lf 1153052362330144976)) (node (node (lf 1269787) (lf 126458199326806) (lf 1269787) (lf 1269787)) (lf 101716973625493) (lf 9076798002144061571270) (lf 141304358756543))) (node (node (node (lf 4630814725) (lf 3277139) (lf 4630814725) (lf 4630814725)) (lf 29140078370853) (lf 9371810785588751483038) (lf 486445941139210276)) (node (node (lf 1695919) (lf 94569274638376) (lf 1695919) (lf 1695919)) (lf 468400752277372936) (lf 468418346611146760) (lf 15906726115)) (node (node (lf 30238247673875) (lf 139650460008506) (lf 30238247673875) (lf 30238247673875)) (lf 16040452263) (lf 14027432137) (lf 2023603)) (node (lf 6241624097) (lf 105015642742935) (lf 6376087635) (lf 3195139))) (node (node (node (lf 581639) (lf 10201653272) (lf 581639) (lf 581639)) (lf 125906229436579) (lf 565315) (lf 61029808136231)) (node (node (lf 11879587985) (lf 100067101294636) (lf 11879587985) (lf 11879587985)) (lf 58827026571307) (lf 647245) (lf 1941733)) (node (node (lf 118208171532435) (lf 14227767363) (lf 118208171532435) (lf 118208171532435)) (lf 12953460909) (lf 14430134419) (lf 8523833451)) (node (lf 6375858207) (lf 106115288604825) (lf 761941) (lf 3211535))) (node (node (node (lf 92918464454789) (lf 1597575) (lf 92918464454789) (lf 92918464454789)) (lf 8412526040113757855876) (lf 97926090784102505085681668) (lf 9076843046387410583718)) (node (node (lf 12013756563) (lf 12080144436) (lf 12013756563) (lf 12013756563)) (lf 1417261) (lf 1053962173398220994) (lf 17114718443)) (node (node (lf 101715094462613) (lf 139651399532616) (lf 101715094462613) (lf 101715094462613)) (lf 12282405043) (lf 119311307415701) (lf 16846266589)) (node (lf 2214797329) (lf 9224227823600260169882) (lf 140202699579551) (lf 3309863)))) (node (node (node (node (lf 1335443) (lf 3342663) (lf 1335443) (lf 1335443)) (lf 12013854883) (lf 106115691372719) (lf 15772459235)) (node (node (lf 647185) (lf 102264782405656) (lf 647185) (lf 647185)) (lf 8486285992611741450374) (lf 127008023060679) (lf 15638241481)) (node (node (lf 83418980840614172431630340) (lf 126456051843126) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (lf 7449468971) (lf 647239) (lf 1153052362061512880)) (node (node (lf 50031738707987) (lf 139653412798566) (lf 50031738707987) (lf 50031738707987)) (lf 99517749035156) (lf 9076798002144061472918) (lf 9445881521099733975230))) (node (node (node (lf 13221568645) (lf 3244383) (lf 13221568645) (lf 13221568645)) (lf 55528894308389) (lf 106115691389089) (lf 128108474179749)) (node (node (lf 2214731789) (lf 12886278184) (lf 2214731789) (lf 2214731789)) (lf 128104447402149) (lf 114912455614601) (lf 16846250155)) (node (node (lf 47832446984211) (lf 1572943) (lf 47832446984211) (lf 47832446984211)) (lf 26941055115281) (lf 941365585509941392) (lf 1859795)) (node (lf 414364153214615572) (lf 9076626847213796245654) (lf 14832853203) (lf 3260675))) (node (node (node (lf 1630343) (lf 11543830572) (lf 1630343) (lf 1630343)) (lf 99517145063557) (lf 1614019) (lf 495453140528185382)) (node (node (lf 1204243) (lf 13087637548) (lf 1204243) (lf 1204243)) (lf 10994520702001000833058) (lf 876623) (lf 15906676941)) (node (node (lf 7895918115861830975622) (lf 15301640259) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 11879653521) (lf 46734814781461) (lf 8255135803)) (node (lf 12819112095) (lf 864792845361676440) (lf 14832804045) (lf 3326223))) (node (node (node (lf 92919001391241) (lf 1105999) (lf 92919001391241) (lf 92919001391241)) (lf 30239724216359) (lf 125907840344261) (lf 7047274597)) (node (node (lf 1677893651) (lf 13893009460) (lf 1677893651) (lf 1677893651)) (lf 59927477755949) (lf 7315529805) (lf 140203773485287)) (node (node (lf 88520954912905) (lf 14362992726) (lf 88520954912905) (lf 88520954912905)) (lf 12550856883) (lf 972894631594852500) (lf 16779149532)) (node (lf 106113677910169) (lf 4094074925) (lf 6376005665) (lf 3309867))))) (node (node (node (node (node (lf 548869) (lf 3211583) (lf 548869) (lf 548869)) (lf 2617548835) (lf 69823216705591) (lf 70375053066272)) (node (node (lf 7379382255801213173892) (lf 14362402902) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 88859811084653856798556166) (lf 125908377247941) (lf 57731273269289)) (node (node (lf 46732801122323) (lf 139650057355316) (lf 46732801122323) (lf 46732801122323)) (lf 97318390292645) (lf 14027432133) (lf 16040960209)) (node (node (lf 119309428007049) (lf 17046683727) (lf 119309428007049) (lf 119309428007049)) (lf 1482805) (lf 47834326425623) (lf 69827243532351))) (node (node (node (lf 872488965) (lf 3293515) (lf 872488965) (lf 872488965)) (lf 1351717) (lf 105015911309487) (lf 8634112179769926238370)) (node (node (lf 1187975) (lf 10201194520) (lf 1187975) (lf 1187975)) (lf 57727112241189) (lf 44535120453701) (lf 1925227)) (node (node (lf 117108257235077) (lf 109963645616186) (lf 117108257235077) (lf 117108257235077)) (lf 11879702695) (lf 1827023) (lf 811091)) (node (lf 102265185853586) (lf 34088551858214) (lf 119311307448473) (lf 1056895))) (node (node (node (lf 13221666949) (lf 3285391) (lf 13221666949) (lf 13221666949)) (lf 55528894275589) (lf 869299194036617376) (lf 1062977070777794724)) (node (node (lf 3288604689) (lf 13892911144) (lf 3288604689) (lf 3288604689)) (lf 8560118009301034123428) (lf 119311039013001) (lf 1639370194860736556)) (node (node (lf 87421443301523) (lf 15436611686) (lf 87421443301523) (lf 87421443301523)) (lf 106114751783081) (lf 6107619411) (lf 17114783959)) (node (lf 2214846487) (lf 101717107974297) (lf 14698569883) (lf 3178761))) (node (node (node (lf 22541666230281) (lf 12482723847) (lf 22541666230281) (lf 22541666230281)) (lf 125905692565637) (lf 46734412161093) (lf 127008828350631)) (node (node (lf 5570224147) (lf 117659287601196) (lf 5570224147) (lf 5570224147)) (lf 129205167038635) (lf 1794253) (lf 69826438324327)) (node (node (lf 13745439023113) (lf 17047249022) (lf 13745439023113) (lf 13745439023113)) (lf 3557187619) (lf 414377900465750036) (lf 17114816747)) (node (lf 12819095703) (lf 4501284810151336230938) (lf 8523604055) (lf 3277079)))) (node (node (node (node (lf 9518817198302440767492) (lf 3178821) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 2886000675) (lf 69823216672799) (lf 7181475939)) (node (node (lf 3020005381) (lf 15436144742) (lf 3020005381) (lf 3020005381)) (lf 100617059377319) (lf 8412634141899923931268) (lf 7047028777)) (node (node (lf 29138736029701) (lf 13087719478) (lf 29138736029701) (lf 29138736029701)) (lf 1062946280693907596) (lf 14832738501) (lf 17248919761)) (node (node (lf 7969822186296669536392) (lf 126458065109076) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 270245118056103956) (lf 47834259308566) (lf 576530579479838782))) (node (node (node (lf 2483134469) (lf 3293521) (lf 2483134469) (lf 2483134469)) (lf 29140078338083) (lf 140200551866527) (lf 486445941139456068)) (node (node (lf 1433735) (lf 125354526933016) (lf 1433735) (lf 1433735)) (lf 216195324652584968) (lf 468418346611163204) (lf 7449960491)) (node (node (lf 954846693886673028) (lf 117660227125306) (lf 954846693886673028) (lf 954846693886673028)) (lf 12819226795) (lf 5436448785) (lf 2056439)) (node (lf 4093911061) (lf 105015777091735) (lf 119311240331416) (lf 2105537))) (node (node (node (lf 73735) (lf 3187075) (lf 73735) (lf 73735)) (lf 125905424130211) (lf 9445602264933327044768) (lf 61029808365639)) (node (node (lf 14026940557) (lf 126455112319016) (lf 14026940557) (lf 14026940557)) (lf 8560118009301034107016) (lf 8560262138234951729288) (lf 15906726117)) (node (node (lf 118208171548823) (lf 1695811) (lf 118208171548823) (lf 118208171548823)) (lf 97318390276241) (lf 14698586323) (lf 16577650871)) (node (lf 6375596059) (lf 106115288703145) (lf 761947) (lf 3195149))) (node (node (node (lf 79790579942186610048679940) (lf 548871) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 8412490009117514285188) (lf 55530236715013) (lf 9076870068535266394310)) (node (node (lf 12013707411) (lf 100067638165556) (lf 12013707411) (lf 12013707411)) (lf 1053937981860438178) (lf 1794243) (lf 13503516619794991923246)) (node (node (lf 17593863946248) (lf 117661166649416) (lf 17593863946248) (lf 17593863946248)) (lf 3691405331) (lf 121510330785941) (lf 16846119099)) (node (lf 2214846489) (lf 1126004372998078618) (lf 69825364418591) (lf 3227941)))) (node (node (node (node (lf 1597573) (lf 3227975) (lf 1597573) (lf 1597573)) (lf 12013838499) (lf 106115691405487) (lf 7181459491)) (node (node (lf 112159850864772) (lf 94568200896536) (lf 112159850864772) (lf 112159850864772)) (lf 127005875298467) (lf 98530627489893313900199942) (lf 15638257865)) (node (node (lf 5704425477) (lf 116560447045686) (lf 5704425477) (lf 5704425477)) (lf 3288719399) (lf 14832738445) (lf 1153052362330144944)) (node (node (lf 3959676955) (lf 139652339056726) (lf 3959676955) (lf 3959676955)) (lf 101167217918116) (lf 8191327264458147414166) (lf 140204578693311))) (node (node (node (lf 2508919334607006007301) (lf 3342675) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 24741763391493) (lf 9371810785588483047582) (lf 130307497681093)) (node (node (lf 927837191354318982) (lf 98967321215016) (lf 927837191354318982) (lf 927837191354318982)) (lf 468400752277356552) (lf 114912455614661) (lf 15906726059)) (node (node (lf 47830433718291) (lf 1572931) (lf 47830433718291) (lf 47830433718291)) (lf 16040583343) (lf 114912724066449) (lf 2056419)) (node (lf 6241624085) (lf 7010591510958326464662) (lf 6376087579) (lf 3219847))) (node (node (node (lf 1122439) (lf 11274616839) (lf 1122439) (lf 1122439)) (lf 99517413531813) (lf 581699) (lf 495453140528414790)) (node (node (lf 14027071633) (lf 102266124582956) (lf 14027071633) (lf 14027071633)) (lf 32438613270563) (lf 630851) (lf 15906676909)) (node (node (lf 118209782145171) (lf 14228676692) (lf 118209782145171) (lf 118209782145171)) (lf 11879686289) (lf 14698569875) (lf 8523833435)) (node (lf 3468267126628559306774) (lf 864792845495992488) (lf 761933) (lf 3244303))) (node (node (node (lf 92919001325701) (lf 13422362631) (lf 92919001325701) (lf 92919001325701)) (lf 1368103) (lf 97926681079912863791333380) (lf 9076870068535266164902)) (node (node (lf 14161240211) (lf 13087703092) (lf 14161240211) (lf 14161240211)) (lf 59926672416811) (lf 1679437) (lf 17114718439)) (node (node (lf 119307280507029) (lf 14227767375) (lf 119307280507029) (lf 119307280507029)) (lf 12550840499) (lf 121510330671253) (lf 140754267504860)) (node (lf 270361) (lf 33539064504365) (lf 1004422578034032798) (lf 3326247)))) (node (node (node (node (lf 1597587) (lf 3162443) (lf 1597587) (lf 1597587)) (lf 15235080355) (lf 106115691372703) (lf 15369789603)) (node (node (lf 385055) (lf 12886147096) (lf 385055) (lf 385055)) (lf 8486322024707362447494) (lf 7896134315035445444742) (lf 15638241449)) (node (node (lf 99516071190675) (lf 139650191573046) (lf 99516071190675) (lf 99516071190675)) (lf 4228243495) (lf 778319) (lf 1153051262549885104)) (node (lf 10404369013426501148690) (lf 101167217803412) (lf 9076798001593970114710) (lf 9445881521099197104318))) (node (node (node (lf 10000375941) (lf 3318163) (lf 10000375941) (lf 10000375941)) (lf 55528088969221) (lf 106115691323553) (lf 1062977070778040516)) (node (node (lf 5435957261) (lf 11274838056) (lf 5435957261) (lf 5435957261)) (lf 101716705222823) (lf 128107668906183) (lf 9224444023324234498218)) (node (node (lf 47832447049751) (lf 1695936) (lf 47832447049751) (lf 47832447049751)) (lf 1369121227842879504) (lf 1728595) (lf 1859763)) (node (lf 414364153214615564) (lf 9076653869361651826838) (lf 16846135515) (lf 3285391))) (node (node (node (lf 1122313) (lf 12080021511) (lf 1122313) (lf 1122313)) (lf 125906229469349) (lf 1630403) (lf 495452590436827174)) (node (node (lf 1543675923) (lf 109962706092076) (lf 1543675923) (lf 1543675923)) (lf 10994736874783114616866) (lf 745539) (lf 15906676909)) (node (node (lf 7896026205551489900678) (lf 15302418532) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 12953460881) (lf 51132995510293) (lf 2089211)) (node (lf 14966595743) (lf 1531963) (lf 121510666338508) (lf 3178773))) (node (node (node (lf 110511187435657) (lf 1695879) (lf 110511187435657) (lf 110511187435657)) (lf 56628003282983) (lf 112713432342661) (lf 57731273498697)) (node (node (lf 29138736029715) (lf 116560312827956) (lf 29138736029715) (lf 29138736029715)) (lf 3984766962290204688420) (lf 6241755205) (lf 140203773452463)) (node (node (lf 119307817394325) (lf 15301640271) (lf 119307817394325) (lf 119307817394325)) (lf 12282388643) (lf 990909030104334484) (lf 17181802716)) (node (lf 106113677861009) (lf 1423171021246464044) (lf 6241787937) (lf 3178801))))) (node (node (node (node (node (lf 286727) (lf 3244351) (lf 286727) (lf 286727)) (lf 2885984291) (lf 69823216705583) (lf 70374918848544)) (node (node (lf 7379454313395251101828) (lf 15301640199) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 96218610196643) (lf 125908377182341) (lf 7047258185)) (node (node (lf 1677893637) (lf 102266795671606) (lf 1677893637) (lf 1677893637)) (lf 130303739125925) (lf 14832771277) (lf 16040960177)) (node (node (lf 6789122479188201341064) (lf 17047347326) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 32988906012708) (lf 52232641372183) (lf 69826438225983))) (node (node (node (lf 1409359877) (lf 3342667) (lf 1409359877) (lf 1409359877)) (lf 24741763391523) (lf 105015911309471) (lf 1876069)) (node (node (lf 1302673) (lf 13892780056) (lf 1302673) (lf 1302673)) (lf 26940786663433) (lf 40136939708425) (lf 7449976939)) (node (node (lf 117110136316053) (lf 12482895930) (lf 117110136316053) (lf 117110136316053)) (lf 12819243183) (lf 1958095) (lf 811059)) (node (lf 119857371898002) (lf 34088551858198) (lf 119311374647496) (lf 2105599))) (node (node (node (lf 13221798021) (lf 3309935) (lf 13221798021) (lf 13221798021)) (lf 88253503491431971867082756) (lf 1153027620231119024) (lf 1892455)) (node (node (lf 5436088337) (lf 116559507521576) (lf 5436088337) (lf 5436088337)) (lf 8560081976655523119240) (lf 8560262142083443769540) (lf 15906726117)) (node (node (lf 100615582834835) (lf 17047224446) (lf 100615582834835) (lf 100615582834835)) (lf 11879702697) (lf 5839151123) (lf 17114783927)) (node (lf 4228128799) (lf 106115288719529) (lf 9224371956933029675162) (lf 3211529))) (node (node (node (lf 40133852274697) (lf 12483354682) (lf 40133852274697) (lf 40133852274697)) (lf 125906229436549) (lf 55530505183301) (lf 135805726941383)) (node (node (lf 3025491222364862709779) (lf 125355869110316) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 129205167055019) (lf 1925325) (lf 61030076833839)) (node (node (lf 144128933447761928) (lf 13422420040) (lf 144128933447761928) (lf 144128933447761928)) (lf 3557187603) (lf 50583239688212) (lf 17114816731)) (node (lf 14966579351) (lf 4501284809600976371738) (lf 6376054815) (lf 3326231)))) (node (node (node (node (lf 1106053) (lf 3195205) (lf 1106053) (lf 1106053)) (lf 3615787041520735256611) (lf 11732412989545260630046) (lf 6778806307)) (node (node (lf 5167751181) (lf 17046683655) (lf 5167751181) (lf 5167751181)) (lf 127005338443943) (lf 8412670172895966150788) (lf 15638257893)) (node (node (lf 46730922074117) (lf 109963377180726) (lf 46730922074117) (lf 46730922074117)) (lf 1062944631225090188) (lf 15906480325) (lf 15906513073)) (node (node (lf 7969822190145161576584) (lf 139652204838996) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 32988905898004) (lf 51682885550102) (lf 576530578674532414))) (node (node (node (lf 2483200005) (lf 3342673) (lf 2483200005) (lf 2483200005)) (lf 55528357404707) (lf 140200551833775) (lf 486445941139456036)) (node (node (lf 1433759) (lf 126454038577176) (lf 1433759) (lf 1433759)) (lf 468400752277372964) (lf 468414498119122952) (lf 4501501009324950700074)) (node (node (lf 954862087049461892) (lf 125356808634426) (lf 954862087049461892) (lf 954862087049461892)) (lf 16040452267) (lf 5436416017) (lf 2023651)) (node (lf 6241394709) (lf 135802505339063) (lf 1794139) (lf 3162371))) (node (node (node (lf 188423) (lf 3219847) (lf 188423) (lf 188423)) (lf 99517413499043) (lf 1153027619828400288) (lf 61029808365607)) (node (node (lf 10805715081) (lf 139649252048936) (lf 10805715081) (lf 10805715081)) (lf 1400875) (lf 8560262142083443769480) (lf 130307900350637)) (node (node (lf 118209782161559) (lf 1597519) (lf 118209782161559) (lf 118209782161559)) (lf 11879686313) (lf 14295916691) (lf 1144050110474928310)) (node (lf 4228112407) (lf 106115288703129) (lf 6241869909) (lf 3244301))) (node (node (node (lf 79791760533807327459983364) (lf 1597447) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 8412526037914533249156) (lf 55531042086981) (lf 9076870068535266394278)) (node (node (lf 14161191059) (lf 102266661453876) (lf 14161191059) (lf 14161191059)) (lf 1053944579064430763) (lf 1925315) (lf 13503584176538449985582)) (node (node (lf 17593863929864) (lf 125357748158536) (lf 17593863929864) (lf 17593863929864)) (lf 3959840803) (lf 121510599237829) (lf 17249034477)) (node (lf 270367) (lf 1126004372998013082) (lf 105785658223678075989245982) (lf 3309861)))) (node (node (node (node (lf 1204359) (lf 3260743) (lf 1204359) (lf 1204359)) (lf 15235063971) (lf 106115691405471) (lf 106993846205060452603936802)) (node (node (lf 112161729912964) (lf 98966247473176) (lf 112161729912964) (lf 112161729912964)) (lf 127005875364007) (lf 98531217785703672605851654) (lf 15638257833)) (node (node (lf 5704687637) (lf 117659958689846) (lf 5704687637) (lf 5704687637)) (lf 4228259887) (lf 15906480269) (lf 1071986469257216176)) (node (node (lf 3959644179) (lf 126459138850916) (lf 3959644179) (lf 3959644179)) (lf 101167217918100) (lf 9076798002144061571222) (lf 9445881521099734106334))) (node (node (node (lf 10000343173) (lf 3162463) (lf 10000343173) (lf 10000343173)) (lf 55528357437477) (lf 9371806279240076607646) (lf 125909316706469)) (node (node (lf 1187857) (lf 100066832859176) (lf 1187857) (lf 1187857)) (lf 97318121824421) (lf 110514274869385) (lf 16040943787)) (node (node (lf 30238650343447) (lf 1597632) (lf 30238650343447) (lf 30238650343447)) (lf 1450033) (lf 14027432081) (lf 2056403)) (node (lf 270233571573268492) (lf 9076653869361651925158) (lf 4501428942933745877018) (lf 3227907))) (node (node (node (lf 1237127) (lf 11275395112) (lf 1237127) (lf 1237127)) (lf 95119098552453) (lf 680003) (lf 495453140528414758)) (node (node (lf 14027202705) (lf 12886310956) (lf 14027202705) (lf 14027202705)) (lf 58827831877675) (lf 876621) (lf 1941709)) (node (node (lf 118209782210711) (lf 14362001475) (lf 118209782210711) (lf 118209782210711)) (lf 106114751733905) (lf 8043744303020015894674) (lf 8523833403)) (node (lf 10805829787) (lf 833265998702641304) (lf 6241820749) (lf 3260687))) (node (node (node (lf 110511187370117) (lf 13422878792) (lf 110511187370117) (lf 110511187370117)) (lf 30239321546787) (lf 97926681115943859833552900) (lf 9076870067985174806694)) (node (node (lf 7748434236364146507923) (lf 109963242962996) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 33538393350181) (lf 5436448837) (lf 16040911023)) (node (node (lf 88520954929289) (lf 14228774996) (lf 88520954929289) (lf 88520954929289)) (lf 12148170915) (lf 990910679573217476) (lf 17181917420)) (node (lf 270353) (lf 4094124085) (lf 1144036915530023070) (lf 3195179)))) (node (node (node (node (lf 1597603) (lf 3195211) (lf 1597603) (lf 1597603)) (lf 12013887651) (lf 140200686117047) (lf 15772475619)) (node (node (lf 647199) (lf 10201096216) (lf 647199) (lf 647199)) (lf 8486322024707295297670) (lf 8486430125394151096454) (lf 128108474212521)) (node (node (lf 117108257235091) (lf 12886425658) (lf 117108257235091) (lf 117108257235091)) (lf 7449468967) (lf 909391) (lf 1007715)) (node (lf 102815008776339) (lf 1499191) (lf 119311441764553) (lf 9445881518900173848766))) (node (node (node (lf 11074117765) (lf 3195235) (lf 11074117765) (lf 11074117765)) (lf 29140078338053) (lf 141300197744801) (lf 1062977070778040484)) (node (node (lf 2214731785) (lf 13087604776) (lf 2214731785) (lf 2214731785)) (lf 101716168335497) (lf 119310502125705) (lf 1941613)) (node (node (lf 84022336846697872777953286) (lf 14228652116) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 1369121227842846736) (lf 5839167571) (lf 1728691)) (node (lf 414364152811913228) (lf 9076653868811560468630) (lf 14832853147) (lf 3293443))) (node (node (node (lf 22541666164741) (lf 12080701492) (lf 22541666164741) (lf 22541666164741)) (lf 125905424130181) (lf 1728707) (lf 128108608413863)) (node (node (lf 1812111379) (lf 11543371820) (lf 1812111379) (lf 1812111379)) (lf 10994736881380318601250) (lf 12175328519692063703106) (lf 130307497500845)) (node (node (lf 7896026205551422750854) (lf 15435874371) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1466419) (lf 50583239802948) (lf 2056427)) (node (lf 10671579287) (lf 34638710399019) (lf 1826911) (lf 3195157))) (node (node (node (lf 110512261177481) (lf 14227767303) (lf 110512261177481) (lf 110512261177481)) (lf 56628540153895) (lf 125908377215173) (lf 57731273498665)) (node (node (lf 46730922074131) (lf 117659824472116) (lf 46730922074131) (lf 46730922074131)) (lf 3984766962290204688396) (lf 7315497029) (lf 9372022478413690945710)) (node (node (lf 119307280490633) (lf 15302516836) (lf 119307280490633) (lf 119307280490633)) (lf 12282388627) (lf 990910679573102740) (lf 2089087)) (node (lf 88521290481808) (lf 1564735) (lf 70375053164624) (lf 3309873))))) (node (node (node (node (node (lf 286739) (lf 3277119) (lf 286739) (lf 286739)) (lf 3422855203) (lf 69823216705567) (lf 1859683)) (node (node (lf 1140957189) (lf 15301927012) (lf 1140957189) (lf 1140957189)) (lf 100616656707747) (lf 8412670172896167502018) (lf 7047258153)) (node (node (lf 3556974613) (lf 12886392886) (lf 3556974613) (lf 3556974613)) (lf 1062946280693907620) (lf 15906513101) (lf 17248936145)) (node (node (lf 7969714099905612644488) (lf 117661971955796) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 32988906012692) (lf 51682885648454) (lf 576530579479969886))) (node (node (node (lf 2483101701) (lf 3178833) (lf 2483101701) (lf 2483101701)) (lf 29139809902627) (lf 140200551866551) (lf 57731139018789)) (node (node (lf 1433745) (lf 116558433779736) (lf 1433745) (lf 1433745)) (lf 26940786647049) (lf 44535120453641) (lf 7315742763)) (node (node (lf 117110136283269) (lf 13893058618) (lf 117110136283269) (lf 117110136283269)) (lf 16040468655) (lf 1712209) (lf 679987)) (node (lf 119859250970779) (lf 30239925518358) (lf 119311374647448) (lf 17249067201))) (node (node (node (lf 7231862348606289805445) (lf 3342703) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 95119098552483) (lf 1153027620231119008) (lf 61029942616103)) (node (node (lf 5436219409) (lf 117659019165736) (lf 5436219409) (lf 5436219409)) (lf 8560118005452542083208) (lf 7969930299079227113608) (lf 1941739)) (node (node (lf 118207768879251) (lf 13422362691) (lf 118207768879251) (lf 118207768879251)) (lf 12953460911) (lf 102157552558725185994768402) (lf 16577781975)) (node (lf 6375612447) (lf 106115288719513) (lf 1810525) (lf 3227913))) (node (node (node (lf 40134926016521) (lf 1572871) (lf 40134926016521) (lf 40134926016521)) (lf 6641602578041397330052) (lf 55531042054213) (lf 131407143297191)) (node (node (lf 10134659219) (lf 126455380754476) (lf 10134659219) (lf 10134659219)) (lf 129205167022243) (lf 1794255) (lf 69826438324271)) (node (node (lf 17593863946260) (lf 13893173320) (lf 17593863946260) (lf 17593863946260)) (lf 3959873587) (lf 121510599237843) (lf 17114816699)) (node (lf 14966841503) (lf 855786745484361882) (lf 8523603999) (lf 3195163)))) (node (node (node (node (lf 1204357) (lf 3227973) (lf 1204357) (lf 1204357)) (lf 11208532131) (lf 11732696719070832476190) (lf 7181492323)) (node (node (lf 9887797121270329483268) (lf 17046757502) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 127005875314855) (lf 1630279) (lf 128108608659657)) (node (node (lf 46732801155093) (lf 12214460470) (lf 46732801155093) (lf 46732801155093)) (lf 1062946280693858444) (lf 13758931085) (lf 17248886961)) (node (node (lf 7969822190145161560200) (lf 125358687682646) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 99517816152213) (lf 119311441748119) (lf 572024230268092478))) (node (node (node (lf 4630683653) (lf 3227987) (lf 4630683653) (lf 4630683653)) (lf 55528894275619) (lf 140200551833759) (lf 468429893160960036)) (node (node (lf 1695903) (lf 139648178307096) (lf 1695903) (lf 1695903)) (lf 468396903785332744) (lf 468418346611163144) (lf 16040960235)) (node (node (lf 1237015) (lf 126456320278586) (lf 1237015) (lf 1237015)) (lf 12819226791) (lf 12396576851988690042896) (lf 2023635)) (node (lf 6241394701) (lf 101717107859607) (lf 6376104027) (lf 3187075))) (node (node (node (lf 319495) (lf 10200743943) (lf 319495) (lf 319495)) (lf 125905692565667) (lf 1597507) (lf 56631493189671)) (node (node (lf 14026940553) (lf 98967589650476) (lf 14026940553) (lf 14026940553)) (lf 32438747504683) (lf 8560262142083443753096) (lf 15906726061)) (node (node (lf 100615985488019) (lf 1695939) (lf 100615985488019) (lf 100615985488019)) (lf 106114751766673) (lf 14698602707) (lf 2056315)) (node (lf 6375596055) (lf 101716973658265) (lf 6241820749) (lf 3162383))) (node (node (node (lf 79791760605864921497911300) (lf 1105987) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 8412526040113556504708) (lf 55531042021381) (lf 8781695141208057757862)) (node (node (lf 10403111059) (lf 12886376500) (lf 10403111059) (lf 10403111059)) (lf 1053944579064422562) (lf 1925339) (lf 16040943847)) (node (node (lf 88520954929301) (lf 126457259802696) (lf 88520954929301) (lf 88520954929301)) (lf 3959840787) (lf 121510599237781) (lf 17249034461)) (node (lf 2214846489) (lf 1126002723126591642) (lf 140202699612375) (lf 3211559)))) (node (node (node (node (lf 1335431) (lf 3293511) (lf 1335431) (lf 1335431)) (lf 11476983971) (lf 140200686117051) (lf 15504023779)) (node (node (lf 253969) (lf 100065759117336) (lf 253969) (lf 253969)) (lf 6715398561535624495238) (lf 98531217821735768159698950) (lf 128108608430249)) (node (node (lf 46732801122309) (lf 125356540198966) (lf 46732801122309) (lf 46732801122309)) (lf 7449485359) (lf 663631) (lf 1153052362329948336)) (node (node (lf 6107389979) (lf 139653278580836) (lf 6107389979) (lf 6107389979)) (lf 828761849185206420) (lf 9076770979996205891734) (lf 9445881521099734106302))) (node (node (node (lf 11074084997) (lf 3211615) (lf 11074084997) (lf 11074084997)) (lf 29139809902597) (lf 106115691389105) (lf 130307766132901)) (node (node (lf 1140957193) (lf 102265856147496) (lf 1140957193) (lf 1140957193)) (lf 92919941079177) (lf 119311039013063) (lf 15772442795)) (node (node (lf 47832447000599) (lf 13423345736) (lf 47832447000599) (lf 47832447000599)) (lf 26941189365801) (lf 14027399313) (lf 2056371)) (node (lf 414348759649124364) (lf 9076653869361651925142) (lf 14967087323) (lf 3252619))) (node (node (node (lf 1368199) (lf 11543085063) (lf 1368199) (lf 1368199)) (lf 125905692598437) (lf 811075) (lf 468430992672604198)) (node (node (lf 7674638256168252833928) (lf 11543273516) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 58827831861283) (lf 745551) (lf 1941677)) (node (node (lf 6715326495144419672198) (lf 14362894422) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 12953460905) (lf 1744981) (lf 8255266875)) (node (lf 10805829783) (lf 864792845495894168) (lf 14832853205) (lf 3293455))) (node (node (node (lf 110512261111941) (lf 1695751) (lf 110512261111941) (lf 110512261111941)) (lf 56627600613411) (lf 117111747322053) (lf 1908841)) (node (node (lf 1220629) (lf 12080242740) (lf 1220629) (lf 1220629)) (lf 33538393350157) (lf 6241787981) (lf 17114718383)) (node (node (lf 119307280507017) (lf 14362001487) (lf 119307280507017) (lf 119307280507017)) (lf 12148170899) (lf 990910679573217428) (lf 17181917404)) (node (lf 2214797329) (lf 4094124077) (lf 6376103969) (lf 3244331)))) (node (node (node (node (lf 873787397950718084) (lf 3244363) (lf 873787397950718084) (lf 873787397950718084)) (lf 15235113123) (lf 140200686117039) (lf 15504007331)) (node (node (lf 647215) (lf 13087473688) (lf 647215) (lf 647215)) (lf 1384489) (lf 8486466157489704943750) (lf 15638012073)) (node (node (lf 117110136283283) (lf 12482797626) (lf 117110136283283) (lf 117110136283283)) (lf 7449600047) (lf 1712335) (lf 1007699)) (node (lf 120409073901723) (lf 34638307680279) (lf 119311441764505) (lf 9408965512754617893054))) (node (node (node (lf 13221601413) (lf 3309933) (lf 13221601413) (lf 13221601413)) (lf 55528894341157) (lf 141300197695649) (lf 1044961022799544484)) (node (node (lf 3288473609) (lf 109962437656616) (lf 3288473609) (lf 3288473609)) (lf 128105521160359) (lf 128107668906181) (lf 59930565189677)) (node (node (lf 84023517438318590189256710) (lf 14362869846) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 106114751783085) (lf 6107603027) (lf 1126035161941164210)) (node (lf 414364153214566412) (lf 106115288719541) (lf 14967070931) (lf 3326211))) (node (node (node (lf 40133852209157) (lf 12214255623) (lf 40133852209157) (lf 40133852209157)) (lf 99517413499013) (lf 1859779) (lf 131407143526599)) (node (node (lf 5570207763) (lf 13892943916) (lf 5570207763) (lf 5570207763)) (lf 102816082665643) (lf 1695949) (lf 15906480301)) (node (node (lf 1253401) (lf 15436636262) (lf 1253401) (lf 1253401)) (lf 3691421747) (lf 50583239802900) (lf 2056411)) (node (lf 12819095707) (lf 34638576050203) (lf 6376087639) (lf 3211543))) (node (node (node (lf 110512261243017) (lf 14228185172) (lf 110512261243017) (lf 110512261243017)) (lf 56628540137507) (lf 117111478853765) (lf 7047274569)) (node (node (lf 3556941843) (lf 125356405981236) (lf 3556941843) (lf 3556941843)) (lf 3984766960640735870988) (lf 7315628109) (lf 16040960233)) (node (node (lf 119309428007061) (lf 15435874383) (lf 119309428007061) (lf 119309428007061)) (lf 12550824099) (lf 1761367) (lf 69827243663455)) (node (lf 105563922088080) (lf 34638576148527) (lf 51683221176352) (lf 3326257))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x18024cdc47d0ae9 0x18124cec5cb0bbe 0x1c9c1d2499f8ba6 0x4dc2c549a18b12) (w 0x96408d801e9347 0x26961e78393072a 0xbac276c4ed003d 0xa3c16449a78422)) (q (w 0x96400f49a98d2a 0x1d9427849ab8492 0x1b443ba49ad8ec6 0x1ed4424881e935f) (w 0xe924d8c00b09ba 0x176427849b3825e 0xd7c1c349b58bae 0x26e62a7859a936f))) (q (q (w 0x2c4ddc7b70f69 0x1ec442687d0937b 0x64c4dfc00b0142 0x6fc0dc808b032a) (w 0x270e10a86229383 0x2716007801904d5 0xd6416580cf0e35 0x39c1dc49c78d36)) (q (w 0x18b24e4c01f0532 0x273630489cb846a 0xbba4e7c3cb0889 0x2746187830b0422) (w 0xb224e9c2390709 0x18f24eac35900f2 0xa724ebc6d304c2 0x50c07a49d9842e)))) (q (q (q (w 0x277611f838493b7 0x1f624efc2310709 0x20643e0c0a10f82 0x4941e7839a8fb3) (w 0x195439283a693c3 0x1f3c42587c293c7 0x112a4f2c0a100de 0x16424f3c35703f2)) (q (w 0x9f432a49e98a92 0x944132801e93d7 0x27be2f1860093db 0x27c60ee80ef02ad) (w 0x26aa4f9c7610e7d 0x27d61c98395023e 0x27de1bb811f0729 0x1dd24fcc5490b2d))) (q (q (w 0x11842bc49fb8eb6 0xee40f1815893fb 0x213440e49ff876a 0x280605084dd0fa2) (w 0xe52501c4030f15 0x1cfa502c1250e62 0x1c62503c75d0c42 0xf3c45c4a0986ae)) (q (w 0x168c0c54a0b879a 0x219400f4a0d824a 0x153407a4a0f9242 0x284e08e801e9423) (w 0x285643f89750165 0x23ba4a9c953003d 0x1de250bc3cf07a2 0xd241604a198e6e))))) (q (q (q (q (w 0x21343fa4a1b87a2 0x168c08e818a8feb 0x23bc506893c943b 0xd341ab88d4941b) (w 0x94c1e582c0943f 0x46c1ca4a218692 0x2842512c3771447 0x21343f34a27823e)) (q (w 0x28a62e885648fcf 0x27b2515c4990ce1 0x28b61c983950236 0x1582517c21104d5) (w 0x284c2bc4a318a7a 0x1232509c7390c36 0x28ce26684cb0a06 0x1dd251ac54b0aed))) (q (q (w 0xdd41c94a378dae 0x28ee12483929473 0x9ba4d2c3cf134a 0x28f616582c9041e) (w 0xb2251fc3430165 0xeca520c3430516 0x7640594a438832 0xeca523c325148b)) (q (w 0xeea524c28706f6 0x290c20c8a4b8e62 0x10540594a438516 0x116422d84ca949b) (w 0x1e5a528c01f149f 0x18ba529c41d0e8a 0xe2252ac6090cf2 0xa141604a5786be)))) (q (q (q (w 0xa1c1bd83b8850b 0x296e23e863e94b3 0x297622681d90889 0xedc52fc72b07d5) (w 0x298e2a6857894c3 0x299624c87470b2d 0x1e5a40ac8431029 0x1d6c3b94a678de6)) (q (w 0x1434285877294d3 0xd3436b871a94d7 0x1af42e3877294db 0x29c6368863c94df) (w 0x18f2539c24d0725 0x9341cc4a758db6 0x29e630b863a94ef 0x2ca53dc24b058d))) (q (q (w 0xd141644a7d8656 0x2a06170830694ff 0xee2541c28b0165 0x10441db4a85850e) (w 0xb2410782ca950f 0x107c21080b29513 0x2a363af84f09517 0x109c1db4a8f8eba)) (q (w 0xfbc0ec8a7c884f 0x2a460ea8a7d87d6 0x2a4e4688a8711a9 0x293254ac5e30f15) (w 0x100c4a24a4d8826 0x2a663688940952f 0xfa254dc25b072d 0x207426e4a9d8846)))))) (q (q (q (q (q (w 0x2a8630d863c953f 0x27ea551c4990b35 0x1d2c1db49fb8f4e 0x2a9e23e863a954b) (w 0x2a72554c32f0591 0x100c1d24a9d85be 0x2ab6390878a9557 0x12aa557c75507c1)) (q (w 0x1622558c4ad0182 0x17042fa4ab38a7a 0x1aa431541e183c2 0x1ce43384ab58d4a) (w 0x2a3255bc49914ca 0x1dec3bb86c70daa 0x68e0ef81a2951b 0x2ae624f86970935))) (q (q (w 0x18b255dc84d0f61 0x206c26e4abd8c12 0xc9c05947af8f5e 0x14dc059432781a2) (w 0xd6c1a380b29037 0x299e3ad8a66957f 0x132a560c41d0f2d 0x15e2561c07508fe)) (q (w 0x186431d4ac58246 0xd140594ac78d8a 0x2b2e2a585749593 0x2ca566c2230709) (w 0x18743354acf8292 0x1b1c3884ad18dde 0x974242863e95a7 0x11f4347863e95ab)))) (q (q (q (w 0x152c2bd4ad78c2e 0x2b6e06880b295b3 0x9741634add83b6 0x1f54421880695bf) (w 0x2b861b98392900f 0xf442254ae3879a 0x692572c1fb06aa 0x2ba60748ae78b7a)) (q (w 0x2bae28886b309e1 0x9a6134801104e1 0x9c61bc841107d5 0x2b62576c10f0719) (w 0x142c5474ad98bae 0xaba577ca8d0eea 0x692578c27d0d06 0xf9c3b58af383ba))) (q (q (w 0x9f41564af587d2 0x13c1d34af78cfa 0x4dc4c94af9809a 0x2bf613e83a295f7) (w 0x1d1c24c868f0ce1 0x5341dc4aff8c2e 0x143401c84889603 0x974163863d0c7e)) (q (w 0xd844ef4b0395aa 0xc36171830c960b 0x18fa583c3f31609 0x1a40b44b098902) (w 0x1a1c31e89969617 0x85c1774b0d8cee 0x16742ba42ef8652 0x195a587c73508ee))))) (q (q (q (q (w 0x123c24c899904fa 0x180439185dd0b36 0x26342e88b118abe 0x2a3c39a872b161e) (w 0x2632589c963130a 0x2c4c2e385d91622 0xefc48d81371326 0x4bc39a872b128a)) (q (w 0x5b4034897102ce 0x26145478733161a 0xffc1d14b0d92c6 0x1f440508b1184f2) (w 0x4d400587b10f66 0x2082589c3670262 0xaca3ddc4dd0f76 0x1a7c38d48218466))) (q (q (w 0x2c5e1ab871a962b 0xe1a58cc5d10abd 0x2c761fa8b1b822a 0x1d844988b1f86c2) (w 0x1582590c75b1206 0x1a4431e4b23821e 0x5341e483b6964b 0x2ca6034816c964f)) (q (w 0x5341db4b2b83e6 0x2cbe2338564965b 0x1582598c4671461 0x2cba599c62f0e46) (w 0x2cde08a8b358ba2 0x137259cc14d0b2d 0x17343db881f903e 0x1834005855d0f6a)))) (q (q (q (w 0x44c08087230c16 0xe4a3dacb330c5e 0x54c1dc47b78e6e 0x260c11187b49677) (w 0x2a3c2798961111a 0x119c3ad8963130a 0xe6407b8a28967b 0x119c59e8b210e6e)) (q (w 0x1cdc5164b3d8d0a 0x3dc59588ae945b 0x258c39b8395145a 0x4245954a2d911e) (w 0x22bc1e68944967f 0x96c4668a2d167e 0x1ccc3bd850b0c82 0x2cf44cb86d91642))) (q (q (w 0x1d6c4b18985151e 0x2cf6346863c945b 0xe4a5a0c2610731 0x1cdc5a1c25b0796) (w 0x2d1e3d58944968b 0xe52516ca2d0eb6 0x246c1df83b901ce 0x1cdc395827304fa)) (q (w 0x11e434c863a9693 0x2a3c3998b4b8db2 0x28b44b88963130a 0x2d240954b4d8eb6) (w 0x155c3498b499332 0x1043ad8a2d12e2 0x2d3e5908737072a 0x266457b8b011235))))))) (q (q (q (q (q (q (w 0x265c39b872b0d26 0x14f42af4b518eb6 0x2d445aac99316a7 0x28b44b88b4f0ba2) (w 0x88c5a682ad04e6 0x1cdc1ca80f70eb6 0x14143bd4b4f9642 0x12645a44b518a0e)) (q (w 0x133c5a989930b42 0x1dec2e3850b0992 0x2d4451689710aae 0x258c4c28a8f1642) (w 0x2d3c36a80f70eb6 0x16c39b83950082 0x2c8411182ad0566 0x1d6c4b18985151e))) (q (q (w 0x1ca430584dc9693 0x3f42a080e50332 0x1ecc3d8881d0016 0xe9420080a10fa2) (w 0x9d4031805d1626 0x246c457836704f2 0x22344c183bf079a 0x1eac5a4419992c2)) (q (w 0x1d3c15982ad0332 0x2a3c27987611262 0x265c5908963130a 0x1ece111875b169a) (w 0x144c0fe80a713a1 0x6413586df0ef6 0x2d525a4c0410256 0x5ec2fa85950ba2)))) (q (q (q (w 0x11340ec8b4902de 0x1d7439a872b088a 0x261454787610ebe 0xcd414f855712c6) (w 0x1ecc39b839501ee 0x2c845a689970d0e 0x6e25a4c7ab0eb6 0xe8c10683dd07be)) (q (w 0xa9405f8b130e46 0x17440b681670abe 0xa96084836703e6 0x246c45787b508de) (w 0x1ecc5a483bf079a 0x258444689830446 0x2a3c27987611262 0x265c3438963130a))) (q (q (w 0xf76590875b169a 0x5b423782a70549 0x22344c181f31452 0x3dc3b0893112c2) (w 0x22bc1df891b0732 0x1cdc1ee8393079a 0x2c843ad8b4d132e 0xacc0cc82ac854b)) (q (w 0x59c0318b128333 0x8a40f983df82da 0x22bc15281990476 0x3dc1df83cd1236) (w 0x1cdc1ee83990726 0x258444689830e9e 0x2a3c27987611262 0x265c3438963130a))))) (q (q (q (q (w 0x666590875b169a 0x27241dc832f076d 0x1cdc395801901ce 0x14cc3d58718854b) (w 0xad420d86fd0166 0xee41db828f0572 0x2a3c3ae872b1486 0x39c5168971130a)) (q (w 0x258c44783931356 0x66446683cb072a 0xf7659087370eb6 0x273c0ec832f0869) (w 0x14ce15a83cb089a 0x1f43d9c1d903f9 0x14cc164844d139e 0x28b44b889a50f56))) (q (q (w 0xe4c1ee8963111e 0x66446687370796 0xd5c3ad87611642 0x1a7c3ad8199119a) (w 0x28b44b88199119a 0xa3c1da41998eb6 0x1ed60a380f487bb 0x25124d2c14d0315)) (q (w 0x18ea0ccc75b0332 0x41c1c349ab8daa 0x28b623084ac9393 0x194a521c1250729) (w 0xd844ee4b138c12 0xd841c24b2187ea 0x2d361fa83869693 0x1d844988b4f86c2)))) (q (q (q (w 0x27d25abc0f70eb6 0x2a325acc7370796 0x258c0cc898d136a 0x2a363ad89850eba) (w 0x27b23e8c7d10141 0x3dc5a649ed823e 0x15ec4f6890306c2 0x1cd439984830c82)) (q (w 0x2a3c3b08931111e 0x258c0cc898d136a 0x1db43ad89850eba 0x2d5c48149ed951a) (w 0x3dc5954b578eb6 0x223c39b89f5119a 0x2d5c09288af12c6 0x27d63ad8199131a))) (q (q (w 0x2d6e0f9813702cd 0x2c3c4c989ff1236 0x2a3c39589f512e2 0x3dc4c2875d136a) (w 0xe4c1078125115e 0x2d5c093811f003e 0x223c0cc898d0e6e 0x25124dac75b12c6)) (q (w 0x7cc58688cd16b2 0x1db43d08963111e 0xe440cc898d151a 0x49445780f7136a) (w 0x1db60cc898d16ae 0x2ca4dac1f30c09 0x195a1a7c34f067e 0x4dc1d249f58922)))))) (q (q (q (q (q (w 0x2c36393855e951f 0x8e452b4b578712 0x4d409889be96b3 0x2d7e38f855e96bb) (w 0x2d8630786111361 0xe625b1c10f02d9 0x1c525b2c5790e7a 0xcbc5224b678d6a)) (q (w 0x12ba522c3b9076e 0x175c2e24b698a5a 0x2db61af83a696d7 0xe625b7c6bd0ef1) (w 0x209426e4b7186e6 0x2dce1e5839a904b 0x15ec2be85490b51 0x2c36586838696eb))) (q (q (w 0x144c0494b77822a 0xd40bc808296f3 0xd242224083819a 0x16642a785f496f7) (w 0x1b543b94b7d8b2e 0x1dd42dc8aea96ff 0x2bae39a845d0eee 0x2e063a0861f0e7d)) (q (w 0x2e0e3a086f30cd5 0xb223e3c8490f8d 0x21244074b8580fe 0x212c3d6800a901f) (w 0x150c2ef85868f5b 0x2e2603e82c8970f 0x1ad41754b8b86b2 0x2e3e3a5873e971b)))) (q (q (q (w 0x2e4609785dd0b29 0x24863b389211359 0x2e0a4d6c8650165 0x4bc2ca4b938c2e) (w 0x2b7e03b8ade972b 0x2e5e292851f0e31 0x1e6e3ce872b0f35 0x2ca3cec14d0319)) (q (w 0xb025ccc42d085e 0xd5451f4b9b8762 0x21543458874947f 0x2e7e39a8794973b) (w 0x23225d0c35f13bd 0x2bf25d1c23f0462 0x230c4c0879b07fa 0x2e9629285231222))) (q (q (w 0x2e9e20d84190165 0x2ea628585050989 0x2eae2dc85b70b21 0xedc1da81491505) (w 0x2eb60a385949507 0x156639185590c5d 0x13325d7c53d0ab9 0xd7c4e94bb180b6)) (q (w 0x1a4c37987189767 0x123622c848c976b 0x2ede2dd85bd07d5 0xc3a5dcc35f15f9) (w 0x8e44724bbb8446 0xfb439b83e6977b 0xfb62c2865687cf 0x2822c2c8430fa9))))) (q (q (q (q (w 0x201e20787d5900e 0x16625dfc7af1015 0x157a5e0c7470932 0x1cbc2cc4bc38e46) (w 0x29421a45938b26 0x1b843894599814e 0x1b4c12b8642978b 0x2f263708674978f)) (q (w 0x2f2e44185dd0b25 0x2f362fe84a30b0d 0x2f3e3d486f30e25 0x28025e8c5590ab9) (w 0x1e6a2f4c5eb0bd2 0x6941f545eb882e 0x2f5639883e897a7 0x1e5a5ebc2190e7d))) (q (q (w 0x1da435786b317aa 0x2f66369864297ab 0x1c5a5edc10f16ad 0x22aa5eec5050a22) (w 0xfa25efc8910472 0xde45f0c76905c6 0x26b649389ac97c7 0x2f9628885130615)) (q (w 0x2f9e2dd85b70f31 0xeda5f4c7370f31 0x2a4a5f5c74b02aa 0xf1c1ce874b029a) (w 0x2102549c37911aa 0x1374375881d109a 0x2c4dd87e8903b 0x2fb63b483e89377)))) (q (q (q (w 0x2ca5f7c2e107d1 0xe221a0c3530682 0x54c1db43538e4a 0x2fce392862c97e3) (w 0x291a5fac61b0441 0x119c2554a4781a2 0x2fe62ee879e97ef 0xaba5fdc0f714ad)) (q (w 0x1ec40054bfd84fa 0x1f563ea840c8f63 0x2aee0058abb0fbd 0x16140504bff827e) (w 0x14f409b85888b0b 0x1d1c24c866a9803 0x301630486549807 0x301e20e87a90895))) (q (q (w 0x7824f8c05513e1 0x14c04141e18a46 0x1db63ad876c8107 0x12725c6c32d1719) (w 0x149437e449d88b6 0x126e22d849a8dfb 0x17ca24fc45b093d 0x117c31145f38a46)) (q (w 0x270e22f89c28c47 0x121a245c4590915 0x11742aa448788b2 0x17d629185f48aab) (w 0xa5a14ec0570539 0x15c14c429780ae 0xa6e02b829a8533 0x56a4ecc32913b1)))))))) (q (q (q (q (q (q (q (w 0x1540ab415b80aa 0x57602a815c82af 0x14e20acc05502b1 0x14c04045398a3e) (w 0x21602980848103 0x29ca244c4590911 0x148c56e4a7386ea 0xc9e292832695bb)) (q (w 0x50209fc04d027d 0x1442494141809a 0x125602884948927 0x1aa24bc051092d) (w 0x12c036406b8096 0x1be025806e80db 0x11d2238c45108e1 0x146c2f6447588a2))) (q (q (w 0x1bae28e86ea8bdb 0x14ba239c45108e5 0x1474376452f8a2e 0x185622b86148ddb) (w 0xa0a2a3c4550a8d 0x13409e4283809e 0x29061e28a40827b 0x29da555c3671555)) (q (w 0xde454e4a7786ea 0x2ae622d8ab8953b 0xc32604c6791579 0x168c561430d8d9e) (w 0x2dae2a58b6a9587 0x279a5c5c69f1715 0xde453049e787a2 0x2ade3a38ab694c3)))) (q (q (q (w 0x27324f2c04b13c9 0x293c5194c0b8cfa 0x284e22f8a129467 0x2bba527c0af1521) (w 0x115c5b04a9188b2 0x207628e881c95df 0x2d72581c0131605 0x6c1524b5d809a)) (q (w 0x2a0e1e48a82854b 0x2a4e0c3f71381 0x1ee400547bf8f7e 0x2e3de800a8f73) (w 0x2823dec7d30141 0x1f5c05047cf8f9e 0x137641184dc8143 0x151a3e9c8310a8d))) (q (q (w 0x20bc2a347d79066 0x185641e86148a8f 0x1f3a411c84b1069 0x21343e547cf9096) (w 0x1f7642687dc8f97 0x2032400c84d1001 0x21343d8480d909a 0x20be4268a9e8f63)) (q (w 0x204a30ac84d0c29 0x21243f048139092 0x1fae42487ea8fc3 0x1ee22a3c8490a8d) (w 0x20ec40b47b99086 0x20ae41d882a902f 0x282005c83b0015 0x20ec26e40a19076))))) (q (q (q (q (w 0x1f2640487c889bb 0x1fca3f2c8090fc9 0x20243ff47f39012 0x1efe40487be8fff) (w 0x7a22fc45f003d 0x138400f445988b2 0x117622e801e89c3 0x7a227c44f003d)) (q (w 0x13ac00f445b88b6 0x2026436801e89d7 0x7a418c94d003d 0x252400f4833929e) (w 0x20ee46c801e906b 0x7a41ec8bd003d 0x256c00f484392c6 0x212e4af801e9093))) (q (q (w 0x7a426c957003d 0x24d400f486d91e6 0x2366485801e917b 0x13c200fc89f003d) (w 0x4c278401b8036 0x7600e84f08027 0x124a278c87109e1 0x114c24a449388a6)) (q (w 0x125e2298496892b 0x1252249c5190925 0x146424b44958a32 0x20ce43d8832892f) (w 0x126a24ec5210939 0x148424f449b8a42 0x21c602b89d8893f 0x116a227c86f089d)))) (q (q (q (w 0x124404445b80b2 0x20c643c88309013 0x2ae2278c87b09e1 0x1d7c5b5487b8a42) (w 0x20d643a8834913f 0x20f241dc8591075 0x223c421483d90aa 0x212644388489087)) (q (w 0x2132425c88b1095 0x21fc4a9484d9106 0x21b642e886c90ff 0x236245ec8691179) (w 0x214400f48d990c2 0x23ce0548a4e803f 0x22f2152c0150549 0xb84171890b8036))) (q (q (w 0x24ec17180131276 0x252622c857a926b 0x13aa4a6c01b10fd 0x1cb4339494f8342) (w 0xe041f7466f8cde 0x254e3b584eb129e 0xe924abc35f0745 0x1cf42bd495b86be)) (q (w 0x6142cf815c92bf 0x1cd42bc4963831e 0x254c1bf83ee93b3 0x3d24a9c5bd0ed6) (w 0xe042a68143033a 0x67630687288287 0x20943dd87d30f7e 0x297a527c5e10bc6)))))) (q (q (q (q (q (w 0x253c1f54a5f8e62 0x14342bd494f8ed6 0x67c1384a9f8a22 0xd944de4ab98ed6) (w 0x4743da4b6186c6 0xe041bf84ea8f6b 0x303630c873e96d7 0x164c2ca87470939)) (q (w 0xe045f0801a981f 0xfa4170829897c3 0xecc1db872b0e92 0x20c44df4c1186f2) (w 0x187435d4c13889e 0x1cd42bb4c158df2 0x774077815c982f 0x306611a82b282bb))) (q (q (w 0x1f6628c87d9092d 0x306e13a8225055d 0x2d7413c83370561 0x307e2348564983b) (w 0x26fa610c27516b9 0x17743004c23859e 0x308613c8c20984b 0x2532613c2d51039)) (q (w 0x6c507494d803a 0x1d7c36f8c29803a 0x30ae3bb877b0eba 0x30b600e801b003d) (w 0xd9c5558c210745 0x1ce42c84c2f8806 0x6c00e883a9863 0x1d7c36f80129867)))) (q (q (q (w 0x30d63bb877b0eba 0xb6e00587f905b5 0x123c2c947f98d56 0x30e60978aaa986f) (w 0x1baa615cc351855 0x30ee35580a1108a 0x1d543c483e50632 0x30ae4938c2a987b)) (q (w 0x24ec61a801d1215 0x1d7c3bd86df0d9e 0x4c45e490b8eee 0x21b261ac01d0036) (w 0x30fe00e801b0026 0x1ddc36386d50ebe 0x157a620c8f90ef6 0x6c4244c438a82))) (q (q (w 0x30ce0098c32988b 0xc02623c8df0daa 0x392624c3390112 0x832072c5410262) (w 0x2d72625c2d30c22 0x31360b6816700c6 0x313e03181f702d9 0x31462f085e71401)) (q (w 0x1dea629c6bd0ef5 0x4c6144c558dae 0x315e2338b329853 0x182432b4c598d12) (w 0x316a62ec27d18b7 0x125262fc27d0cfa 0x3142630c7bd1026 0x2092631c52d0a52))))) (q (q (q (q (w 0x319e2e48c658b9e 0x31a64c7823511c5 0xa62635c7551529 0x42458c4c6d865e) (w 0x31c607388bc98df 0x31ce0aa85f50b21 0x74009801b11b1 0x23e461f4c759222)) (q (w 0x14bc3d78826987f 0x182433e862c98ef 0x31ce639859698f3 0x31ee026804b02d1) (w 0x31ba5dec2311779 0x24ec61a4c7d8a7a 0x31fe09783bc986b 0x31f44c84c8184e6))) (q (q (w 0x111c20d834e9907 0x2efc238434f889a 0x2536009894c977f 0x32163ae86cb0ef1) (w 0x2742643c05b02d9 0x1a3c31d4c898122 0x101c3c54c8b88f2 0x14fc2e4855e991b)) (q (w 0x324620d8abe991f 0x4c00e801b1079 0x325612f839a9927 0x19b25e4c2731791) (w 0x230c6494c978dc2 0x1d542f38c8c9927 0x115422b87289933 0x147428d87869937)))) (q (q (q (w 0x7140e3878a993b 0x158427d8472993f 0x202c3d885410abe 0x3232650c7cf0fa2) (w 0x502646c755039e 0x17842da4abb9576 0x157a651c53f0b92 0x59a2d7c53f0b5e)) (q (w 0x32963aa8c9f191a 0x2512653c6db0ef1 0x32ae3d58ca98f4a 0x32b622a84510ac1) (w 0x65c2e685af0b69 0x6c42af45af8a7e 0xdb41b787b08b6b 0x11b4305882e995f))) (q (q (w 0x150465085610e52 0x32863e88cad000e 0x1ca43c3864b0929 0x50429e85e30b0e) (w 0x16143f18c8f1942 0x32bc64e87bd1026 0x32b43aa8c9d0fa2 0x32be27a86049943)) (q (w 0x1f7c41785cf1452 0x323c65680e10282 0x157c3df8c6481c3 0xf94393836d06de) (w 0x31ac18c86e701c2 0x30bc65084050f12 0x2ca40b3816d00ba 0x1d5464e8c8f03e6))))))) (q (q (q (q (q (q (w 0x313c6568ca518f6 0x260c3d3893881c3 0x145c28d860298cb 0xdb40ce84729943) (w 0x20943d787bf1016 0x32c62e88600833b 0x32ce22e845f0e7d 0x32d627b84f50ac9)) (q (w 0xf5a070c0e11955 0x32de1cc839b06e2 0xe5265cc52f0c09 0x195a65dc371077e) (w 0xd9c4844cbd8c22 0x1a41574cbf9936 0x38608480e09983 0x330e15680270561))) (q (q (w 0x22943ae875f1859 0x3843d5889a985b 0x7bc0e6816681c3 0xdc41df8392998b) (w 0x3326114862c998f 0x332e20584090fa1 0x384666c7ab1239 0x162409783b681c3)) (q (w 0x242e48588d4999f 0x33463ae875f187d 0x1dda669c6d111c9 0x1b4447f4cd58332) (w 0x740098c4499af 0x30f2622c97d0daa 0x6743e88195080a 0x1c94391860b105e)))) (q (q (q (w 0x18b4624846d08de 0xfdc62c8b331812 0x16bc36b8c47046a 0x1d743af86d1188a) (w 0x32743bd87770d7a 0x32b463d8ca50eaa 0x30f659f8936833b 0xaca62cc6d51869)) (q (w 0x4240ce4c7b8672 0x31163688c44833b 0x1dec3bb875d0ebe 0x1d743af8c3499b3) (w 0x6743438cd899b7 0x1b443b9419d99aa 0x336636a877a99ab 0x30a266ec4610c81))) (q (q (w 0x1ddc3ae875f19b2 0x676070819d124e 0x30b266fc1150711 0x1d7c3ae88a50026) (w 0x1dec3bb86d5185b 0x386070819d19c3 0x24f20cec9751299 0x1d7c3bb494d8f56)) (q (w 0x1b54363819d19c7 0x17743c54ce58ef6 0x3844a68ce499cf 0x253620083a481c3) (w 0x339602e823b0565 0x195a674c61b0c81 0x30841d24ceb8926 0x9d41564ced8746))))) (q (q (q (q (w 0x1744104cef844a 0x111a410ccef137a 0x32461df844d1922 0x22e2551c7471545) (w 0x1d7c6494cf18f56 0x1ddc3bd86d50d8e 0x33d62a7873e99e7 0x33c60708cf119e5)) (q (w 0x25ec4ac88851401 0x185c347863c99ef 0x33263068cc899f3 0x157267dcaf910bd) (w 0x236267ec45508a2 0x4d40b54cff86ee 0x1b9c3c44d0183de 0x340e26e883e8dcf))) (q (q (w 0xf92682c7fd0675 0x100c3c443e58806 0x342611387b09a0f 0x8ec5994d0b8fa2) (w 0xa4c3364d0d88de 0x343e34987490c3e 0x26f2688c3a10561 0x195a689c81f0c1a)) (q (w 0x4d44a64d158e46 0xd9c588494d86ce 0x345e305862a9623 0xab268cc3171039) (w 0x1ca268dc31d062e 0x180268ec36f0a82 0x272a68fc1c3039e 0x15042b04d218c16)))) (q (q (q (w 0x349630b89d69a47 0x328a693c0f71975 0xddc39f4d29832e 0xffc3de4d2b8aa6) (w 0x100c6354d2d8802 0x34c635487289a5f 0x34ce0a9855114c9 0x98469ac2651075)) (q (w 0xe541cd837706ea 0x34e630d89d69a6f 0x34ee31587230ab9 0xa5a5ecc26117b1) (w 0x118c5004d3d8662 0x1e1a69fc565191e 0x1ce42bc4d418bc6 0x351623e863f1a87))) (q (q (w 0x351e1b4836b0f61 0x35261bd837d08b1 0x27e2110c2e70441 0x26c26a5c74b029a) (w 0xee26a6c5430a8a 0x34826a7c3710786 0xa545674d218d7e 0xf1c5d383b5076e)) (q (w 0x2d360838b4c959f 0x354602e810502d9 0x354e4ec850b182d 0x19d434b8219052d) (w 0x3556398873b0cd6 0x15dc6abc0430915 0x356e0eb81569ab3 0x35760b38b910c01)))))) (q (q (q (q (q (w 0x357e2498813103d 0x2a1a685c2371a15 0x1040954a8786f2 0x358e1298ae09ac3) (w 0xbaa564c3591591 0xdfc5f74d65842e 0x359e121838897df 0x124a6b2c3291ac9)) (q (w 0x195c6b4c7b11022 0x1e5a6b5c53d0a82 0x4fa6b6c32f0662 0xe8c3dc81cd0fc6) (w 0x326c57c8d6f874e 0x35ce2d185789ae3 0x2dca538c69b14e1 0x17646144d7584b6))) (q (q (w 0x35e65468cd49aef 0x303a6bdc73d0aed 0x19c26bec12f0bba 0x98c2764d7f8c2e) (w 0x9245074d81849e 0x1ccc31d4d8384b2 0x361636887751522 0x35da6c3c1f302cd)) (q (w 0x1d746bbc9270bae 0x35da6c4c7750ef6 0x362e6c48c2b0d9e 0x363608f8127141d) (w 0x30a26c7c7350ee9 0x1b1c36a8d7719c6 0x17f26c8c9271b12 0x30ac4694d938bc6)))) (q (q (q (w 0x1d7c2eb87769b2b 0x366602284889b2f 0x16326cdc72719d9 0x1c7c54a4d9d891e) (w 0x8e463c4d9f8b12 0x36860838b2a98f3 0x1bfc3788d770ee5 0x2a3c39385889aef)) (q (w 0x11fc5624da3826e 0x369e3a987869b4b 0x62a6d4c5d70aed 0x36ae09185790072) (w 0x194a6d6c61d0e7d 0x4bc2c94daf8e46 0x36ce3a98a009b63 0x161a6dac5490ae9))) (q (q (w 0x1d446d94db78a7a 0x36666cc863a9b67 0x2faa6dcc2530725 0x165c5be873d03ce) (w 0x39c0ab4b7d8b26 0x36ee2cb859103ca 0x36f63bb87090ef1 0x4f25f4cbe9076d)) (q (w 0x1041634dbf81b6 0x171c2af4dc1806a 0x75c0ed8be89b87 0x37165f9838497d3) (w 0x15e26e3c4910b15 0x8fc4694dc98e5e 0x19c413989569b97 0x373e27a8a009b9b))))) (q (q (q (q (w 0x26f26e8cd47074d 0x34440b54dd381f2 0x3f408687b09a23 0x30a26ebc1691bab) (w 0x1c9c2c54dd98bde 0x37766a387d09bb7 0x377e1ba8377141d 0x12442c58727074d)) (q (w 0x7940ab4de1826e 0x9e413a89be9bc7 0x37961af8384937f 0x2dcc1c98dc11bbd) (w 0x37a60f4816c9bcf 0x2bf413e87250ca9 0x37b61af89c89bd7 0xf2c1e888ed1132))) (q (q (w 0x37c668a85869bdf 0x37ce06080bd0c05 0x1d043ca81e70f2d 0x12646a54df58de6) (w 0x2e4e3468b929a97 0xc9a23ac02908e9 0x1d14223844517d2 0x1a7c5e24df7883a)) (q (w 0x1efc41289230d5a 0x14fc233846d0c52 0xb3438f87230a82 0x171c183855f0aca) (w 0x88c1178c550dae 0x247c4928d6714ae 0x362c494810910c6 0x22dc48e834906be)))) (q (q (q (w 0x37e63af8774978b 0x1e8449385311852 0x37f636387749bf7 0x1e843d189310eb6) (w 0x38063d189ec9bff 0x37ee3d08dfb0e35 0x206e5da8df51035 0x249c3428d851259)) (q (w 0x2a2c3cb4e038cee 0x24863a087a91242 0x380c49184c3156d 0x4dc49587ab14da) (w 0xf1448282c5025e 0xd2416183d11132 0x41c0b444c38cee 0xf4402d88990986))) (q (q (w 0xd2433b82c3058a 0x24c4e844c3923a 0x14dc38986ef0dea 0x1eac36b8a6d0a62) (w 0x95449686851246 0x19dc1a484c304ae 0xfe446944c3923a 0x37a2261c4c314db)) (q (w 0x2264164844d00b6 0xe5407b811b06ae 0xf2c33b8d8306ee 0x379e1e58de69bd3) (w 0x23b46f387ab1bd1 0x130e48e86770986 0x1eac299875b1035 0xad449686851246))))))))) (q (q (q (q (q (q (q (q (w 0xa34493886504b6 0xd5c1654533851e 0x2dcc1c98ddf006a 0x14ce33b83cb0a66) (w 0x43c52b86271451 0x379e6c889288c4f 0x11141e888990c4e 0x189e48e87ab06ae)) (q (w 0x29b26f4c61714e1 0x189c4968de904ae 0x14cc476895707fa 0x130c139828f120a) (w 0x1eac6c244c3923a 0x249c3438533925a 0x19e429946278cee 0x189c45b84c3125e))) (q (q (w 0x130e33b8927123a 0x14ce377861d0cd9 0x189e1ab83cb0585 0x29b6377861d1805) (w 0x2cc2692c68d1a49 0x1a3453c4de9822a 0xe14392862e9c07 0x381e07f83869c0b)) (q (w 0x8bc1218b610f62 0x274e39289d29c13 0x382e3d2874114cd 0x454706c4670ac1) (w 0x383e29d85491252 0xa3c3a483c90769 0x38461ae835f120a 0x5141bd8073141d)))) (q (q (q (w 0xf241dd83b50582 0x7443de4e13851e 0xc543028601018e 0x63c0eb818a9c2b) (w 0x38661e489a89c2f 0x386e1e481490319 0x1e5a70ec5d116ed 0x11c237dc6fb083e)) (q (w 0x38863d68e1f9016 0x234a711c11516ad 0x3882712c3f91b16 0x4441b18e2789fa) (w 0xe14316862f01fe 0x333471289d3071a 0x218c48f8e231252 0x333634382390942))) (q (q (w 0x118407b83530c5d 0xe221a9c5750aee 0x8e439289d30366 0x38a45b7862c9c53) (w 0x24a42d183530e6a 0x1a1c66685c70ba2 0x107c40d4ccd8472 0x37d43a08a67157e)) (q (w 0x45462b4a678eb6 0x2b3a62bc2390d0e 0x177c5e64acf8e92 0x18b435e8d88979b) (w 0x315c49482390d0e 0x36264e98ccd1246 0x38a62e585e10bf9 0x362648e87ab1b11))))) (q (q (q (q (w 0x3624715c7ab1c49 0x248c62b8929123a 0x389a62bc8b7199a 0xd94316862f18de) (w 0x3544392872706c6 0x247c0f983891656 0x22dc11c868710c6 0x315e62b8899020e)) (q (w 0x38943938c6f1251 0x3336083838d0712 0x1af46c4c5c70ef5 0x1c9c494862d0abe) (w 0xe341c48e250e4a 0x1bee3a086fa9c4f 0x1bcc28385371241 0x141e3d48bcf176a))) (q (q (w 0x26a41118de51209 0xd5c1e8807f0596 0x26ee4dd819a9243 0x112c1dd81d703f9) (w 0x26a45c5807f174e 0xd5c1e2828f0e92 0x27244908898976b 0x1eac5da890506be)) (q (w 0x1a1433c8923125e 0x247449388650cee 0x1eac6c5492198ae 0x4544698929176b) (w 0xd7c1c28387047e 0x167c4fc4d8b923a 0x24ac716c14d0e96 0x128440f849d179a)))) (q (q (q (w 0xd940888e21137a 0x13f435f872706c6 0x302452a8385071a 0x218c48f8925047e) (w 0x24145bb892910ca 0x234a5e6c6451b16 0x2ddc4948bcd176a 0x5241dd4bb5923a)) (q (w 0xd541a18ba70166 0xf444d443bb87a2 0x24bc14787490776 0x315c6c58905176a) (w 0x2f364328927123a 0x2e9c7088acd1c25 0x1d241dd8bcd00f2 0x24145da892f051e))) (q (q (w 0x247449388651b16 0x16cc4dd43bb98ae 0xd8c1b282431a3e 0xe340b381b90c02) (w 0x226408381f31392 0xeee431891f0776 0x8fc46987ab1855 0x2474083838d0b67)) (q (w 0x24724ddc3bb0b8e 0x32aa5dac5c70b66 0x1a9449587731a82 0x15ec40f859f0e6a) (w 0x1af42308b610afa 0x18b431780f70222 0x1c843928bb5071a 0x171c431891f124a)))))) (q (q (q (q (q (w 0x174449485d30b96 0x24844dd88990776 0x218c2d9838490c7 0xeee1dd85c7123a) (w 0x344a2d9c7350af5 0x38ac48e48638c16 0x9cc6b849218776 0x1fc38f85410582)) (q (w 0x88c11789230abe 0x2d4c52b846708de 0xd2408a85d11452 0x57c1dd83f911a6) (w 0xd7c62b891d07a2 0x26ec49089289377 0x2cdc4944921920a 0x24741dd89231c56))) (q (q (w 0x14dc5d384449377 0x1eac36b869f0e36 0x24844dd8bb58692 0x234c493886507a2) (w 0x315c48e83bb07f2 0x249c4328bb49243 0xfe44698c57078a 0xe224ddc91d0776)) (q (w 0xb041dc822306ba 0x33325dac28f0e92 0x247449088990f56 0x31542e38604979b) (w 0x9cc32b87ab094e 0x18245e682230582 0x26ec4918bb5125e 0xfe44698349078a)))) (q (q (q (w 0x59c0978c57123a 0xeec261816d00b6 0x248444c81f3020e 0x172c2f086009377) (w 0x24143d58bc4976b 0x234c49088991376 0xa7c48e83bb07f2 0x376424d43bb98ae)) (q (w 0x2e0c3ca86d50d8e 0x1d0428386f3179e 0x181c304892f0d2a 0x141e1ab892710ca) (w 0xd7c490c3f913b9 0x1b5c48288d31377 0x1d043798bcf1582 0x24c43d08a8d0d2a))) (q (q (w 0x315c1dd83570f46 0x3344d64bc5923a 0x107460382c917d2 0x1c6a5e6c357078a) (w 0x26b461485350daa 0x2fa649385f10bde 0x1e6409783fd12b5 0x2f344828be90b36)) (q (w 0x9cc248892b1c1e 0x1bdc37886550ca6 0x24c428383570dc2 0xeec3d087a3151a) (w 0x2f3633c891d18ae 0x1af436b8dcb0c59 0x141c1ab8bcd0e26 0x1e843d18a8d1262))))) (q (q (q (q (w 0x19e448e8c570776 0x219424e8923125e 0x37bc1644865978a 0x389436a8539019e) (w 0x9cc49487130e32 0x194c32b8de90dc2 0x1d0c482892b0922 0x141c1ab88650e8a)) (q (w 0x1e843d18a8d1262 0x19e448e8c570776 0x33e4918bc5125e 0x1d0c4958de91bcd) (w 0xeec3d189310f42 0x24146bb8ac08a0f 0x2cdc4948e251b16 0x247449180cf0a0e))) (q (q (w 0x1e8c49887a1151a 0x1e846c840cf8776 0x1b5c6fd45078776 0x389c11f8dff11a6) (w 0x1a7c2838929022a 0x2f144978679019e 0x315c1dd87a106ae 0x1c8c31540cf923a)) (q (w 0x3ec1c443bb8ac2 0x2d4a283c23906ca 0x3a42e24865822a 0x1d0c4dc4ac18aa6) (w 0x13ac426845b00aa 0x2f361fb83e2978b 0x288e1bb83cd1445 0x166a51cc2511471)))) (q (q (q (w 0x148c2928743173e 0x1d0c67a4b9f8a42 0x1b6c4fd4be98eca 0x2bc05884349857) (w 0x1a5c24c867298af 0x75456d46738e8e 0xa5c3a4829895b7 0x28263d58a08999b)) (q (w 0x178c329871d0f0d 0x292c1d94cf58922 0x12f625e849a8767 0x974125845b0ce1) (w 0xdf459d4a4b8c2e 0x45408388a69677 0x3c00c826c9a27 0x35de1bd845a9ae3))) (q (q (w 0x63201cc0390919 0x6326c5c189006a 0xa4c1dc4dcb810a 0x12ec33a4dd986f6) (w 0x7740ac4de78cda 0x1dd4399864083bb 0xb2a6f4c6d11522 0x11442b14def80fa)) (q (w 0x1fc1654dfb88aa 0x383e35786fc9bff 0x384629285230f29 0x1e2a709c3771179) (w 0x332c3e88e258bce 0x107c37b87969c4f 0x38be20884449c57 0x38c602980570591))))))) (q (q (q (q (q (q (w 0x1162719c32b05d5 0x38d62bb8575023e 0x1dda71bc50d0919 0xdcc1f54e398b8e) (w 0x13bc2ed4e3b8ec2 0x28ee1ba8a3a9c7b 0x38fe12482591085 0x1dc720c25d0595)) (q (w 0xb2403e8ba69c87 0x772718ce31076a 0xa3c1dc40ef81de 0xb0c01b82c883bb) (w 0x15402b83b89c8b 0x15dc285848a9c8f 0x96422e4e498af2 0x79c2f94e4b8492))) (q (q (w 0x562726c7970f2a 0x139471e4e4f86fa 0x1c6c70787189c7b 0x394e357871a9ca3) (w 0x39561dc81e30769 0x395e232846b1361 0x27d272cc52d0961 0x180a4fac67b0c12)) (q (w 0x54c2cd4e5b8a5a 0xb543564e5d8aa2 0x316e33d8c5a9cbf 0xb2a730c1091669) (w 0x1642038c35500e2 0x108c1da4e638e7a 0x2ca211c3790516 0x126a732cba717d6)))) (q (q (q (w 0x391c4ff449b80b2 0x399639d8e6493ff 0x1dd2733c3fd18d5 0x1a446bf4e698d96) (w 0xa3c34b8e309aff 0x2b7a718c73b0e5a 0x17846af4adf8d3a 0x38c45154d5f8bc6)) (q (w 0x1652515c28f0d2e 0x399225dc59b0976 0x28ac33883550686 0x1a5c3a4828f0932) (w 0x3be3a580ee9457 0x38c620883790769 0x35fa1aac3551bdd 0x162a732c28f0e92))) (q (q (w 0x38cc1f74daf9b5e 0x6400784ef129e 0xbaa0d0c1a10702 0x253e20983ef0422) (w 0x18b2719c5bf0be9 0x210a735c6090cf6 0x39b64c2801d0036 0xe1c1c281111a11)) (q (w 0x39be36787749a13 0xfba738c47d0af1 0x9641cb4e7385c6 0x18ba73bc1211ceb) (w 0x19ee304867b08ce 0x377273cc5c70ab9 0xa626eec06300ba 0x4c7364e7b842e))))) (q (q (q (q (w 0x16424e4e6d930a 0x127e02c849e893b 0x377a43dc05910f5 0x16425e4ddf86e6) (w 0x50e08e8142897b 0x30ca614c9271851 0x1eac62a4c3391be 0x30563b18c149cfb)) (q (w 0x380a669c6d719a5 0x1a4c5364e038da2 0x39763a58e5c94db 0x23ca59dc74b1675) (w 0x1b5c62348f3814a 0x1ed62a887b4988f 0x322a3ecc0510fb1 0x1d4c6514c8b8c2e))) (q (q (w 0x8861bf82209947 0x2ce259ec6171679 0x1ea47154b398e96 0x390e34e8e429c57) (w 0xa920d0c76b0341 0xdac07242a5801e 0x312e1b68c4a81cb 0x34a2679c7ab19e5)) (q (w 0xd845a64d298eb2 0x292e3488a4a9cff 0x291256fcadf1605 0x1d2c6394a459c8e) (w 0x31ce22a8d4c9607 0x3882533c7a514cd 0x146c6af4d4d88a2 0x28ae1e28a2a9abf)))) (q (q (q (w 0x304a628c51b18a1 0x1d642d74c139012 0x17a628d85e88b5f 0x26fa6cdc4551b35) (w 0x146c63149bf809e 0x38862288e5698c7 0x38526eec04b1bb9 0x1c8c6b54e159942)) (q (w 0x34fe6fd8d3e9ad7 0x19ba527c51b149d 0x19ba6fdc5210a4a 0x88272bc05700b2) (w 0x540d042218c42 0x39607e80e48343 0x35aa6afc4531abd 0x326c5274d6b88aa))) (q (q (w 0x326e2eb8772949f 0x2a9c23e85a31a85 0x3a0639c863a9a87 0xb8c36486ef0d75) (w 0x3a0e0f385f48d93 0x28ca64bc273192d 0x1a2460c4e858102 0x30665568afc8d13)) (q (w 0x2062743c3c7076d 0xa5a744c06d0f92 0x1ccc30f8a530df6 0x1bee3a0866f0cd6) (w 0x3a2e11b82271379 0x3a362c287e30281 0x31d25d6c5511759 0x1acc5f64e8f8d8e)))))) (q (q (q (q (q (w 0x3a46362863c97db 0x1134223835b1515 0x3a5605088449d27 0x3a5e0fb806302d5) (w 0x3a663c5831f0f0d 0xe6267fc37519fd 0x1b1c3bd4e9b92be 0x3a7e23383ba9d3b)) (q (w 0x15ec5ba86991d01 0x3a86242895e9d03 0x157a751c7371c55 0x16cc3bc4ea58a76) (w 0x3a9e3d08cf08b67 0x343207ec0fd1885 0x43c2af4ea9821a 0x3ab65f983889d57))) (q (q (w 0x31d25b0c11116c1 0xe8a757c5d70bb2 0x1e142c34eb18806 0x2bf432b86590e46) (w 0x3ace341827d0922 0xe625b4c06716d1 0x14443bb4a199432 0xd7c5474eb58eea)) (q (w 0x3ae6111862c9d6f 0xe8a5c8cb910f15 0x1a1c4c44ebb8e4a 0xc8c14d4ebd918a) (w 0x23fc34388b28537 0x395421180b29d7f 0x3b0e1e58a3a9d83 0x3b161b58131074d)))) (q (q (q (w 0x17ae29185250bd5 0x5f60be80350101 0x3b1e34d8357172d 0x24ea6e3c7271b8d) (w 0x3b2628f85251412 0x371a55ec23f1579 0x2e7c4bc8a8f026e 0x22940ab83fd0866)) (q (w 0xf041e783eb1222 0xe4c1cc8ec315d2 0x259c55e88f91b7a 0x3b2433b87090d3e) (w 0x1d8435e80b1015e 0x1a546fd4b9f8032 0x2e7e5cf89811b8f 0x3dc0928b5b1149))) (q (q (w 0xfe44e94ec98732 0x119c4ba8ec911f2 0x24444bc89cb0c62 0x1a4c3a4874712ce) (w 0x8d429085250cea 0x30244c049d38cee 0x8d435e89d31d93 0x37ec76449d39186)) (q (w 0x2e7c461823513a6 0x874108821f0d7a 0x311417682eb1aca 0x2c427486d7188e) (w 0x19e455e40b189ce 0x274e3d5893a85db 0x1ddc1e58ae90729 0xdcc1f7893b0f56))))) (q (q (q (q (w 0x2bc3b082ed11f2 0x3ae41c940af8d7a 0x8fc3164b9f8796 0xdc47088c569d93) (w 0x23e44e78b9f0e62 0x20ca55ec609157a 0x315c12c83b901ce 0xf2c4e78393072a)) (q (w 0x3b2447c48339d86 0x1cdc395875b1066 0xd5c33b8609157a 0x147c29287ab1412) (w 0x20ce6e389810d7a 0x273e3ad87a51c21 0x311405788331275 0x260405884e709d2))) (q (q (w 0x2e5a419c8df1b8e 0x2af215dc2bf0576 0x23e255ec3930e6e 0x26040578abd05da) (w 0x25f433b86950572 0x24ec1ab8ec70e32 0x1af428f85250576 0x274c41988df0162)) (q (w 0x36c1d340af9186 0xaee20e879a8163 0xaba057c6d7015d 0x30244be48338472) (w 0x37ec13982ac957b 0x25f446f82350d0e 0x2e5c55e8980972f 0xcd41a888df046a)))) (q (q (q (w 0x1af428f85250e32 0x1b4449d87ab12fa 0x149415d4abd815e 0xd9c4934b978a46) (w 0x1d0448885eb174a 0x27344c045eb939e 0xe8425282ae939b 0x178c54a85890b0e)) (q (w 0x1c7439187a3139f 0x259c4bc89cb0c62 0x19dc4e686930e8e 0x27364c28911046a) (w 0xe9c2a4812f0b35 0x273c4ba827312f2 0x1c7439184670cea 0x18c44b386070e4a))) (q (q (w 0x30244c086931396 0x148429185250f46 0x18c24e7c2350cee 0x27344e74b9f88ce) (w 0xa7c48885eb130a 0x38b44bc45eb92fa 0x129462888a50b0e 0xabc19b833900d2)) (q (w 0x119433a8273055a 0x272c31886070e46 0x21dc29085251a42 0x2e7c4ba87491296) (w 0x2604349823512ce 0x17ac5cb89851816 0x1af427384e9188e 0x2af43848677015e)))))))) (q (q (q (q (q (q (q (w 0x2be368893b12fa 0x1dec65d81250bb5 0x2bc27384df0f56 0x21de3b087748bd7) (w 0x17ac47c8b071852 0x237c27384e909be 0x2bc292871706a2 0x261226fc7ab0a3e)) (q (w 0x139e3d087a3172e 0x13a66638d611975 0x1a42f5c1f302d5 0x166c2ce812f12ce) (w 0x1484291854913d2 0x1eac38b494b8e96 0x147c2928351139b 0x2f6a4e7c93b015e))) (q (q (w 0x8c43d58abd9b12 0x24ec05789cf11be 0x23e24bac94b12ea 0x39744a5897509d2) (w 0x137c45285210a46 0x1eac3bd494b9276 0x2bc30085c712eb 0x1ea415d49cf83e6)) (q (w 0x273a15dc5230a4a 0xaec4c285e309ce 0x20ba15dc8a512f2 0x252c15d44e78dc6) (w 0x229215dc93b09be 0x1a64571896700d2 0x8d4118897d11f2 0x19dc15682b10446)))) (q (q (q (w 0x137e1a888df066a 0x3ac2291c5830cad 0x137c49388a586ce 0x237e05789fa89bf) (w 0x1494399872b0ce9 0x9f44c087750a42 0x237c4c284df04e6 0x147c29287ab0e2e)) (q (w 0xaec488893b015e 0x230c1ab89cc8577 0x147c292893b0576 0x9f41d442bb815e) (w 0x1486618867489bf 0x1ef2461c26116e1 0x2cb246fc06d0f8e 0xf0c1ca48f98e96))) (q (q (w 0x274c388491186e2 0x149428f80af0576 0xaee118838c815f 0xe5a28fc1450771) (w 0x29c2292c3710786 0x4bc2c6492784b6 0x252e10b82969277 0x11724b3c1210735)) (q (w 0x94413289798a9a 0x16d60d585b492fb 0x3ab24c0cb610719 0x3bc1d949858472) (w 0x7d430140ef876a 0x6cc0d58600939b 0x6ce1e68a428357 0x9124a7c94f07d5))))) (q (q (q (q (w 0x259a005c00b0fda 0x1efc40c47ed84b2 0x274e08a855e939f 0x122a596c3f9136d) (w 0xde45934b61808a 0xdc45a14b278e96 0x2e961bc83b8972f 0x13dc3014c31825e)) (q (w 0x11f42be44f78c02 0x266e2ce899a8afb 0x315e21f843d076d 0x371e30e87690d91) (w 0x1ffe19d87ff1031 0x15d42bb8a6b1aad 0x15d402185769aaf 0x4c2788cb29bf7))) (q (q (w 0x38460578bb70036 0x2a9a758c1e10b29 0x2c0a763c6170da6 0x2bc0594b03893a) (w 0x29360578a4c8167 0x2a4253ec0af14f9 0x2bc55f4a91815e 0x2bae0578aea957f)) (q (w 0xd02522c0af1489 0x2bc5414341815e 0x2a2e0578a8a9507 0x291a5ccc0af1731) (w 0x2bc5d34a47815e 0x76057801c974f 0x6a5f0c0af17c1 0x2bc009401b815e)))) (q (q (q (w 0xd3e057834e8027 0x2b22648c0af1921 0x2bc5674ac9815e 0x36160578d84959f) (w 0x2df2533c0af14cd 0x2bc40d4b7d815e 0x37a60578de89037 0x3a4a56dc0af15b5)) (q (w 0x2bc51f4e93815e 0x28ae0578a2a947f 0x266a057c0af1d81 0x305c4c6499b8a92) (w 0x3b060cc876d0ede 0x19026f1cde30b21 0x22c2764c7390ad2 0x30d2765cba3177a))) (q (q (w 0x1bcc3364ecd8bb2 0x3b4610782969d9f 0xeca4dcc5ef1371 0x3b561398ed387fa) (w 0x1e5276bc1cd02d5 0x1abc2784ed98b6e 0x15402b83b29db7 0x294e6fb8a529dbb)) (q (w 0x165a6fbc49d0b21 0x1c4276fc05500b2 0x3352770c6d50a62 0x1b1c62c4ee38f4a) (w 0x3b9600e883498b3 0x3b9e37986930e21 0x109a4ffc29313fd 0x1a4c37d442786f2)))))) (q (q (q (q (q (w 0x1bee3d484990de6 0x212a774c47d1c05 0x3bae00d801d0026 0x3bb600d801d08b1) (w 0x3bbe242848309e2 0x25b2778c01304cd 0x2132779c68b0d0e 0x3bd6009801b003a)) (q (w 0x1cfa6bbc37d1aed 0x175c7364ef78aa2 0x2ca77dc5d91df3 0x35dc6bf4efd8516) (w 0x1e943bb4d7f851e 0x2b546bf873e9dff 0x35da780c6910c2e 0x1cec14786711c8a))) (q (q (w 0x3c0e36586409c8b 0x22f2782c3f51239 0x3c1e00a800d002e 0x294a784ce031281) (w 0x379a785c7a70eb6 0x19ba37cc6f90c3a 0x21ec3364f0d8de6 0x104160487b8cea)) (q (w 0x1cc6c5818b148e 0x2b7e3488ade9e1f 0x39146e08a470309 0xf2414783b30772) (w 0x1ec0594f1180e6 0x1b842ee879a9e27 0x30347774f1587fa 0x3c6605381fe9e2f)))) (q (q (q (w 0x2a0a53dc28714f5 0x19c2541ce471732 0x12cc7734f1b8526 0x2e4c3688e030936) (w 0x2e4e06a87128967 0x1652773cac91351 0x1cdc39a83b70f26 0x6c00e88488f27)) (q (w 0x1e40594f1d8026 0x3c7e0c4818f0296 0x29d2790c01b003d 0x35429c4a7584ae) (w 0x300c388871314d6 0x35630b868d1c06 0x3c8e3b285ef0f29 0x3c960fd81f90165))) (q (q (w 0x3c9e2cd875f0be9 0x3ca624282630c81 0x2ca795c35b0e35 0x121456245f18be2) (w 0xf2414783b2958b 0x35636880d49e5b 0x3c82259c7a50965 0x1764790c013003a)) (q (w 0xa3c56f8d7e9e5f 0x17c43cc4adf8e76 0x35dc542884a8be3 0x1fc50e818b0246) (w 0x5342cf8e2d093a 0x49c6594a858792 0x644ff4d7f823e 0xdc02284c893ff))))) (q (q (q (q (w 0x3c6e30f8f1a9e63 0x3d2799c75d1b59 0xdf42a881531d62 0x3d40f08e5c9d63) (w 0x1e1a79ac55102a6 0x367a79bce99103a 0xdc0424d9f87fa 0x3ce605281d9030a)) (q (w 0x1b4424480451679 0x39e43bc44899c06 0x1eb63d687da9cf3 0x1f6e2338bd1165d) (w 0x166a5e8c7491bb1 0x1b5c3bc4dd98bea 0x7400d845e9e77 0x3ccc39f84f10026))) (q (q (w 0x3cf62eb85d90ace 0x3cfe701850b0911 0x40408982291379 0x3d062e88b350fb6) (w 0x3cea7a1cf3f194d 0x26041c24f3d9e7a 0x318628c8c609303 0x20ba7a2c5e31b6d)) (q (w 0x3d1e30084f70b92 0x381a40bc8170fe1 0x3a2c4c04e0786ca 0x118411c8f089e93) (w 0x174408a8a2916ae 0x235479e893d1e13 0x3c143b0837907f2 0x3cf645c88ef0e92)))) (q (q (q (w 0x34242c487df1b7d 0x381c390871f070e 0x396e0fa8e5a9a13 0x3d246848e990f79) (w 0x185c4a04f4b9c0e 0x14ec251873f156a 0x2a540e685890b1a 0xde43b087511a82)) (q (w 0x13dc301891d103e 0x3d2c0f68c99176a 0x24dc2f1868b1cb6 0x24f42cf85a3127e) (w 0x3cf47038f491c3a 0x219c4a288b90f46 0x57c47789391266 0x21ea79ec749073a))) (q (q (w 0xff437083b50e76 0xa3c3a48a950f0e 0x33c496487b8bc6 0x45459789409e9b) (w 0x24f449b8adf0ba2 0x5342cf85a10772 0x2b7e1e4828f0e92 0x1d542c48c311239)) (q (w 0xa3c3a4887b0e3e 0x219243dc93f0bc6 0x2b7c43d4c318ba2 0xf2447789450f46) (w 0x4846594adf9e7a 0x1d844888f3d8236 0x3d3e1e183711c8e 0x10c47a8cf39072d))))))) (q (q (q (q (q (q (w 0xf0c1b883b71e9e 0x3d562f18ab29ea7 0x3d5e08d81211179 0x353c5e882951ea6) (w 0xf0c3a4814d0b42 0x3d3c635891c852b 0x1d241db8bd107fa 0x24427a9c3c306e2)) (q (w 0xa5449f8f5302e6 0xa564a287a315be 0x3d6612882651179 0x353c72a81771dcd) (w 0xf0c7238295051e 0x5de3a48adf06e2 0xef41f483290531 0xef410b83e8852b))) (q (q (w 0x2b7e36d8ce8842f 0x3d6e36886990c79 0x3c4a7aec6d5187d 0x1cac79d4f1380a6) (w 0x134028858c9ebf 0x3d8e27b88249ec3 0x238a10bc2170529 0x1b443bc4f659eaa)) (q (w 0x16dc74182949ecf 0x88c6538adf0b36 0x1d8446a84610a76 0x157c5ab894106f2) (w 0x2cdc78283f91452 0x24dc70e85d1022a 0x167c2d0893d093a 0xa560bb874b029a)))) (q (q (q (w 0x2b7e2c287e30279 0x1c7c2a28a95039a 0x396c2c685870dd2 0x168c49b849119ea) (w 0x24fc2f18c31127a 0x250c3d18681052a 0x24e443389451172 0x5dc1ce815f11de)) (q (w 0x25542f18586852b 0xaca741c45308aa 0xca473d4f699be6 0xde41f483b51cf7) (w 0x3db629485fc9ed7 0xde45d28c6d076d 0x353c1078f4e9edf 0xdc41ca839302e6))) (q (q (w 0x31b46a74f4f8786 0x3dc752859a98db 0xcbc2188f5103ce 0x3d3c6a783b7093a) (w 0xdc43a5814d0b42 0x1d4474c4f4f8786 0x1f8c651882f0b0a 0x7d40d484f50fbe)) (q (w 0x157c2ae8d1f1b7e 0x14f455986010bfa 0x17447a7893f0bc6 0x24cc49c839d02be) (w 0x5dc14a87a310ce 0x2da42a28ade9b7f 0x57c64c85870b1a 0x12444338939073a))))) (q (q (q (q (w 0x1e8c67a86e90bc6 0x290c49e4adf8d02 0xa541e183711b7e 0x1dfc32a4295928a) (w 0x339c2cd477f8e3a 0xeca67ac53b0e3e 0x3cd26dfcedd1dfa 0x11744a44efd86fa)) (q (w 0x3cd6248858c9293 0x274a7a7c25d14e1 0x1d2c67a89d38ba2 0x3d460bb85a1093a) (w 0x174408a8e5b1a7d 0x326420287870dc6 0xff4593891d0eaa 0xa542d089371ea2))) (q (q (w 0x5dc4a188671272 0x34fe2cf893d0f46 0x195a7a8cc31127d 0x1c7c391878b1daa) (w 0x19fc2488ed58b0e 0x3d4449e85a3126e 0xa541e48d3f127e 0x1e8c47781771286)) (q (w 0x3d46559893e9a7f 0x24f42d18f35126d 0x4bc0a6893f1ea2 0x34fe0bb89431a7e) (w 0x12742cd853b13a5 0x5342cf85a1127a 0x17742f1893f0e96 0x274e0bb88ef1a7e)))) (q (q (q (w 0x34fe12482591099 0x3d46124825910fd 0x3dc2338a9b1281 0x174467a855f0aba) (w 0x24f424e893707fa 0x1d2c2cf85a1076e 0x5dc1b882950792 0x3b4c3c54a9b8f46)) (q (w 0x161c62d871f04e6 0x4941cb825b1282 0xf2449b85a50922 0x32c22d2c93f06e2) (w 0xf240c28c5b83d2 0x24f403f85e30f46 0x3dc58c4ed38b46 0x168c49e853d1da6))) (q (q (w 0x2a6c49f85e30b4a 0x5dc4a189d3052a 0x96445e41778f46 0x5cc1cb85a58492) (w 0x274c1b88177028a 0x10c20b9c2950792 0x195a0bbc1d91e32 0x5cc4a242958406)) (q (w 0x1cf46bb8b3882e7 0x2a6e293860493a7 0x85e3b08379042d 0x14ec38f8ce70b29) (w 0x1744618855f127e 0x5cc1fe83ad022a 0xeb63d183c311de 0x30c449f874b042d)))))) (q (q (q (q (q (w 0xf0c4778645075a 0xeb47828e1c875b 0x24fa1d6c3c311de 0xeb4097814d1eaa) (w 0x339e5a7891c875b 0x180a769c4f7103d 0x76c0c34f19818e 0x15e42db84b50bea)) (q (w 0x152424e85950aee 0x353225ac74b13f2 0x1a646a14f7189fa 0x12d60a684b49a87) (w 0x2efa7b9c6db1a85 0x29541c4802f09fa 0x3dcc4a0823918f2 0x1d4c2c38491126e))) (q (q (w 0x24e4390871f0ea2 0x3b325dfc93d1266 0xfac5f18f5f0b7a 0x2efc54a83fd042e) (w 0x1d841bc83f911aa 0x191425a893f0bc6 0xeb449e87a302e6 0x85e1e188ef1172)) (q (w 0x162440f85d31a3d 0x1c7c3a887531a12 0x3b4a684c5e30f46 0x103437181ed176a) (w 0x342474c8a951a82 0x1e8c7038f49100a 0x2b9c2bb4ed38bc6 0xeac2c483eb0a76)))) (q (q (q (w 0x85c09781450292 0x12d449f85e31da6 0x5cc1ce815f0ec2 0x219c49989390c8a) (w 0xf0c47783ad127a 0x85e1bc83db1172 0x7d43df8bb51ec5 0xe147a58111044e)) (q (w 0x1b8c7828b4f1c0e 0x12d449f85e31a82 0x19140b9839d02be 0x1d5443389331272) (w 0x1e8c48e8c9906c2 0xeb449e82170757 0x85e45c83c311de 0x27cc0f0821f07dd))) (q (q (w 0xdec3a585490b2a 0x2ba479d44b58ec2 0xb845f783ef084a 0x24fc76983f911aa) (w 0xe741ed8761096a 0xdec43389331272 0x47445e8ce7096b 0x85c07b81710246)) (q (w 0xeb447788b9127a 0x5c60b9815f0786 0x62c0c480cd1489 0x35da10bc74b029a) (w 0x86c4f943ad80ea 0x15245d28e471966 0x1d841bc874b029a 0x4bc62d81888437))))) (q (q (q (q (w 0xde410b893f1566 0x5140a48ae698b7 0x3dac60883eb1ebe 0x2efc54e878b07fa) (w 0x1d8476983f911aa 0x24e4322839d02be 0x316c1ed88671266 0x85c49f88ef0bc6)) (q (w 0x1e8c0b9817106f2 0x5c41bc83951172 0x62c1d6849c953b 0x1d2c0a68b7d042e) (w 0x7a47a387de875b 0x1b8c68e8189027a 0x2acc6a0864b025e 0x1e8c0af8c991e8a))) (q (q (w 0x23ba09ec5e30eaa 0xce47b443ab8756 0x13dc4ce8a00977f 0x11f453188bc933b) (w 0x333a531c26504a2 0x11842bc853b0e5e 0x25046358a5507fa 0x2b7c111893714c6)) (q (w 0x24f41d58371072e 0xeb449f85e3027a 0x5cc1ce8a9d123a 0x24cc49c81710c8a) (w 0x4b209ec7a31172 0x2f0c32b43ab8436 0xeac1c18a0d0ba2 0x4414884251e26)))) (q (q (q (w 0x3dbc1db82730032 0x1a043228379174a 0x5343a580f71172 0x3dc67388ee8523) (w 0x79c75285948757 0x24f419785d10862 0xdc40928d4f076e 0x123c24e82910756)) (q (w 0x5cc3a5814d16fa 0x4f407b81710c8a 0x4bc6cf8bee82e3 0xfe43b084b511aa) (w 0x48c08e88bd1da6 0x57c4778c31127a 0x24cc49c8173073a 0xf6c2f187a310ce))) (q (q (w 0xeae2e88b528523 0x12d607b8125127a 0x12d4477829119cd 0x4f407b8171127e) (w 0x381c7a4413d9172 0x152433189f282e3 0xde40a683bd13f2 0x170c2aa42918e92)) (q (w 0x4f478489428cc7 0xac2506c8ef1172 0x283449e4a9d9be6 0x175c11c8352941b) (w 0x185c34585f51282 0x27cc2ca8937084a 0x5342a48d4b0522 0x1622148c3790e92)))))))))) (q (q (q (q (q (w 0x2ab474c840d039a 0xd4e68488050e4e 0x178c1fc817113be 0x15a44f9440d8f46) (w 0x1d8430b8f671c06 0x2fbc2ec8e1095bf 0x1af41fe877917c6 0xde41c48ead155a)) (q (w 0xd4c1c24bc38ec2 0x1a1c5e181ab02e2 0x235456f89410472 0xa4449f85e3081a) (w 0x24e40b9839d02be 0x1e8c3a488671266 0xa464a1837907b6 0x8e44a086db1679))) (q (q (w 0xd8478283850446 0xa4448e8b0711aa 0x250c45c88ef141a 0x48422d4291827a) (w 0x2df45e8811b06a7 0xdc43a4814d042e 0x4bc7a9440d8786 0x1e8c506c5e30b12)) (q (w 0x175c7664adf8a7a 0x2f8e79985771787 0x1d245f1853b1419 0x24f41b881250f46) (w 0xa44206893f15be 0x4f609e81731286 0x1332148c14d16f9 0x24ec76a4a0d8a6e)))) (q (q (q (w 0x3b745d284309277 0x15402b80a90156 0x18d4076873e8863 0x390c16584cf025a) (w 0x2c9c5228a4701a6 0x5340c683790ec2 0x2b7e34e83c900fe 0xa2c2ca8add1c85)) (q (w 0xedc1d9873d13a6 0xf2403f814d031a 0x390c50e821a93a7 0x274c0bb8a4715be) (w 0x1fc0a6818d0862 0x34c522421b8792 0x29446a48145031a 0x29ec26684cb0902))) (q (q (w 0x10c603f83c90d3a 0x120624885e31275 0x5de5d281770765 0x274e30486790cad) (w 0x283253dca8914a1 0x12444b44adf8d3e 0x19fc2404b7d8b1a 0x2f8e029818a8903)) (q (w 0x304623e869d0995 0x2b0c53d4c5b80fe 0x29ee03f869f1592 0x3cb452c8f0f08b5) (w 0xf240a682911676 0x2502667c28f0e92 0x123c10d89d393a6 0x6340bb82730522))))) (w 0x1d2c0a6817300fe 0xeb4148849d0792 0x250c1e481730e96 0x2ef)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(5,1338767792904755849467804898082820),(9,128657491853445),(13,128657491853459),(14,128657491853475),(15,729666712316706840),(28,1026937276964839561),(53,9740061028098951421956),(54,9740205143287027277828),(55,9740205152083120300036),(56,70124818809616195195641989),(64,756688309946753156),(65,109961968525449),(66,900812294115631236),(80,14942214005766452543494),(87,4989935807690343668851409366941830),(88,247725469846380563),(89,95668115996806),(103,102261359853621),(106,9445858996503520780503),(112,8117522257817988235305),(114,382836206641291283),(119,57430765657770610398552216),(126,50583239335955),(158,9371810781189496840319),(159,10256777031044749778962),(160,10256777044239291965458),(161,959369535638675603),(171,819742003801809042),(172,963857191877664914),(173,963870386419859607),(174,117659959255191),(184,14647012065089696374790),(185,1144033615250120857),(187,628943061124565764267257962649),(190,977373488116531337),(204,16845357141),(206,1053962173800874068),(208,120409074008211),(209,105015843971218),(213,70375052910613),(217,959372835650158745),(238,74357461130824696754151574),(240,17047478427),(267,65289927187904619238072468),(272,1058448727910678691),(308,1026919682631073957),(312,1126006022265561242),(321,10847144907794660253730),(322,55617081744409742328225928),(328,628947896864841301969411170457),(330,3837386691973973581859),(331,819750800968704162),(332,1035923583082487970),(333,1035927981732987047),(334,1035927981531652258),(338,75868581511854835132178579),(349,270245117720600596),(365,2150098839976533167854894152990724),(374,486445391383273517),(375,128655344099495),(390,1058448728380440716),(403,1076457628526428294),(416,97318390186118),(423,77378373727311667429376134),(425,7342619381939666329746),(426,70125113998062017867710609),(469,5839167508),(470,628943061161562835756063596692),(473,855785096552431766),(477,3984965149813551693844),(494,74357461157846844609806505),(495,106179065807096378569038454545980328034308),(498,38387896044061079367925786),(499,104466155389082),(502,31435871780664538833403927),(518,76775312914186735701106841),(529,9076640358562769789097),(531,9408947465916891193494),(536,4990039804325714370577877165088902),(551,89070240825411),(556,887298196832829572),(557,109412279795844),(558,950348591616016516),(559,1022406185653944452),(568,11953868503918762827780),(569,11953940561512800755716),(570,11953940565911115702281),(576,55617339787134497937088585),(579,1026937276964864197),(580,1040457422232715464),(581,1026932878649892996),(582,1026937276964839556),(585,179226167279687),(586,179227241021511),(587,179227241136199),(589,14362935495),(590,15436677319),(591,15436792007),(601,140203236565206),(602,864790644526325847),(605,74357535088955371766227094),(606,119311374540937),(609,102261628313658),(622,14942340130748496445506),(623,463904850170945558),(624,923326993851793540),(627,973059258368722765155406544962),(628,7822288782598394282130),(629,986377388634980484),(630,1058434982672908420),(632,128657491853447),(635,70375053041696),(643,454892702174224403),(655,74355727132375418844422291),(656,609138438938069845619039060134),(657,31435871780660140518457367),(658,824258248618221716),(663,1513254010118275088),(665,1108014716520554662),(668,114912656949392),(675,14647120165776485146642),(682,981902380739747986),(684,3837377677628765667349),(702,8449599696438547783828),(706,14794640053176776130566),(713,999917878962077846),(716,1144019321196298385),(722,864790645600198802),(727,50033483800596),(729,1062970472634286228),(730,46734747607073),(756,2576128491667288936085706539925510),(757,1677901832),(758,12913288357382577635358),(760,5192928283521803664847668568522886),(761,122610177982622),(762,139652943790238),(778,14499618279578013556770),(785,1053968771944571042),(787,8560158544446459527332),(817,963886882651070610),(823,1071984270166769830),(825,8781690628810659405990),(829,463926292661215268),(836,3726571092053426774024),(868,9224430509775969018029),(883,4722938507099711717423),(885,1648378493627318318),(886,1648386740300103726),(892,77078097856989795576258726),(893,9408879927316784357544),(894,1144045712696983726),(950,16845545598),(959,4686026994657910317094),(969,631425289207495738173727105174),(973,1153061708313116862),(974,65289927187904618030112904),(982,10219793473103403728900),(983,14352044320389790793794),(984,14499438098204019703812),(985,105014166225040),(986,7933059316282608001171),(987,138001058799780),(988,14794586003383372529668),(989,14794766178158820032578),(990,14610172612439680614406),(991,15089733908562725355524),(992,15089787958356128956422),(995,3252489),(996,3350793),(997,3219725),(999,14351918195407746891782),(1000,14462598659850004201478),(1001,14757800630218742456338),(1002,193137688850243785514731831302),(1003,15052948535398095282194),(1004,3763523139640452431888),(1005,3837377681477190885412),(1006,3219733),(1008,3252503),(1010,3350807),(1011,3219739),(1013,3252517),(1014,828761848581136517),(1017,3350823),(1018,3219755),(1020,2251510887994791519974630409420804),(1023,1472704019272400912),(1024,3219773),(1027,311984466277949301900057903110),(1028,89070240825351),(1030,3219781),(1031,3252549),(1033,3252551),(1034,3285319),(1035,2679079),(1037,633902378359527612239668691078),(1038,33551602663466231138893870),(1039,14610298737421724516418),(1040,65965048824849939653355528919397318662),(1041,3187039),(1042,15053020595190753755202),(1045,3318097),(1047,14499618272979467206722),(1048,89070240825423),(1049,3837377660033761067016),(1050,900808995714924616),(1053,774708206148550700),(1054,756693807639068712),(1057,1144003375592931454),(1060,1026909785281298532),(1061,1035916984536039526),(1062,963859390498111574),(1073,2048768509300306193827614299308036),(1074,50583374045237),(1078,810737003167514676),(1080,126456052408487),(1083,17181802683),(1085,571992982765573556916802551935),(1087,954852191243370580),(1103,122060489269402),(1106,69822948237350),(1118,105563989098628),(1121,1031427131153162388),(1132,819744202422255670),(1135,1582206226354241226135316910358532),(1145,1126002723126517919),(1148,7932955736791659724953),(1157,140752253878316),(1160,100617461899412),(1168,55528894382125),(1171,125909249466537),(1178,8043699256027015127211),(1181,3732416491816597976280755537109062),(1188,66498779121444518171295876),(1189,819750801170038951),(1190,32439284260889),(1191,619040748924423076706566578330),(1193,8154447271713762754692),(1195,34088551882790),(1197,34088551882774),(1199,990909029164671124),(1201,4320608862524291282464005604655240),(1203,828761848245592197),(1210,15839494337),(1212,959382729979379844),(1214,8449568168490229342342),(1216,14647012065089696333830),(1218,3984965149811403989012),(1229,1031445275377049801),(1230,174242186041226571315145110353663733399558),(1231,70374113517600),(1232,423386197889835030),(1233,391858252256043033),(1234,65289927187904617560309896),(1235,52594619603403980974112900),(1236,8523224525002375504008),(1237,1044961022799618244),(1238,837765198806908986),(1239,17181917413),(1240,2150158270771006118228631549427716),(1241,83017289097266),(1242,70374918848537),(1243,32989040254996),(1244,9408947483511157735574),(1245,55529028624429),(1246,14647012050793696116740),(1247,1582191373794258791636246970105860),(1248,125236872338649382154235876181535344427014),(1249,1053968771944571045),(1250,1026915284316102803),(1251,77379960349964539169898641),(1252,32988906012697),(1253,3984965149814423920681),(1254,70375053066257),(1255,12064467880474358890500),(1256,71335257271255916770336908),(1257,1026926275069526054),(1258,8560118005452541993105),(1259,1044961022799421613),(1260,1130522268021588116),(1261,63475173286815285688565907),(1262,454896551270432813),(1263,270245118056177705),(1264,959366237774971033),(1265,4058752127205888016406),(1266,193140408490553001469529890820),(1267,9445602264932320272537),(1268,9076798002144061595846),(1269,4058752127208773836841),(1270,16846200958),(1271,576530577466515488),(1272,100065961246871),(1273,1108009767241474226),(1274,463926292795432998),(1275,117110337872019),(1276,9076770979996407218326),(1277,17114693825),(1278,972894631594459205),(1279,609136322690525066581593317528),(1280,2150158270771006118235229424582662),(1281,4722938507098839277623),(1282,1112506218298384537),(1283,1108014715043725475),(1284,1071984268623225001),(1285,101716973527080),(1286,8560262138234951311496),(1287,837758600931737658),(1288,7859114700806403817619),(1289,567045152502920110435027959940),(1290,954858789118541908),(1291,101716168220724),(1292,1062970470486540436),(1293,58337054131054968682258568),(1294,64382716314343088936083592),(1295,11879653420),(1296,7121258459103539544200),(1297,106115020038291),(1298,101167217713299),(1299,7859128224799693914259),(1300,5704810516),(1301,69823399088026170202333318),(1302,887266306096152584),(1303,8412490010766983078020),(1304,47834460618772),(1305,574473094970082794893887996036),(1306,990912329042010260),(1307,17181917357),(1308,125906430894243),(1309,101167217844387),(1310,4706083584322330994628697533776004),(1311,869292046204256390),(1312,8560158545546373832840),(1313,959367887847833753),(1314,74355727132375418508853392),(1315,105015240040582),(1316,7010591510957722460310),(1317,74357461333478982599090322),(1318,869299743993495686),(1319,172883715272957969996556406539832568889348),(1320,574469467638996418572978274436),(1321,77380661420819881116754054),(1322,56631627382820),(1323,30240126828564),(1324,9076626847213192241302),(1325,8560320698775009566884),(1326,1153027619828400287),(1327,135802438246554),(1328,7010605022307299836054),(1329,567041827846181660369867808916),(1330,8523368657784919367830),(1331,1148544912062947462),(1332,140754603049180),(1333,140754267250885),(1334,129208120172745),(1335,140754266464349),(1336,125909249368228),(1337,101167217877155),(1338,1044961022799356073),(1339,99517413482644),(1340,1062977070912282820),(1341,35893476537150050784159900379517173894),(1342,75564763609927145485369478),(1343,8560118008751278309512),(1344,8707705472689861066915),(1345,631423775762676315617599103120),(1346,609136020496094255460308426854),(1347,9076667381809868628118),(1348,8560118009301034098824),(1349,1148524020670529670),(1350,17181925502),(1351,391847256133091353),(1352,17181802693),(1353,7932942225442283397164),(1354,576530579479781438),(1355,1144019862696714295),(1356,15906373732),(1357,114907555790880),(1358,38689463573800221181001745),(1359,1067470223769706644),(1360,1062977070777532579),(1361,8523395679382683590806),(1362,7932955736791659724950),(1363,8707908163813708046537),(1364,70124745022643749386526856),(1365,69822948237334),(1366,576530577600528435),(1367,4685752250888431747114),(1368,468414498119122961),(1369,51682885672982),(1370,499958389490360388),(1371,70126220906306276448059542),(1372,986394433817075871),(1373,1744450650320982405170890815881220),(1374,9445795861984151109657),(1375,106114751643782),(1376,9224371956933029175443),(1377,8560248627436069265541),(1378,8449581680390569140357),(1379,129208187396292),(1380,97318121750662),(1381,990912329042010308),(1382,90713736257586),(1383,69822587350213885338714246),(1384,1108014716520554694),(1385,1153052362263036112),(1386,8560320698775009304709),(1387,1040457422299799716),(1388,120410819035284),(1389,797232802361991302),(1390,1004400035360940166),(1391,7969898772230621503624),(1392,102816686710948),(1393,869297544567750809),(1394,9445602264932320223377),(1395,121506639339666),(1396,121506639339669),(1397,17181597867),(1398,382838957232390169),(1399,255045572327589054522597621764),(1400,3800358072196287201288),(1401,119857170538642),(1402,7010605019007892512914),(1403,3800484172986323378212),(1404,3691397127),(1405,9371909829037633249303),(1406,463904850171019305),(1407,1040457422434017446),(1408,74356870835014338048475289),(1409,628943061235354332694771728567),(1410,270248416792387625),(1411,32439150157865),(1412,8560320698774203957381),(1413,328785314464317460),(1414,414377898989232148),(1415,9261256435132012273865),(1416,32439284391977),(1417,495453140528439366),(1418,9445795929614049476777),(1419,9445795942808658911401),(1420,5704925204),(1421,46733271146546),(1422,46733204037682),(1423,5704736821),(1424,55529297059885),(1425,382851052867067929),(1426,8707903660214080315556),(1427,7932955738440927092889),(1428,328785314934104084),(1429,40134926082068),(1430,30240126902292),(1431,454914145604149268),(1432,454911396825079828),(1433,3837377677627759034388),(1434,55531042054164),(1435,55531042054197),(1436,7969961829224420925593),(1437,968375087236694163),(1438,129757876101284),(1439,46734143463449),(1440,1031423832416952468),(1441,1031430429688086697),(1442,1130529413504868521),(1443,17249058942),(1444,32989308690468),(1445,125909249663177),(1446,32439150198809),(1447,3959857172),(1448,17181581517),(1449,50583374045204),(1450,9371909829040116768788),(1451,414377898519330836),(1452,454893802491289620),(1453,47832447000596),(1454,1582191373794443236556237485244420),(1455,67626139820052),(1456,1026932878649893029),(1457,382835107532316680),(1458,7969952814327443783828),(1459,8707921676260649337003),(1460,468414498118901777),(1461,986391134744920196),(1462,30240126844950),(1463,16779018349),(1464,102816485245076),(1465,869294245227561108),(1466,8117526769117149986964),(1467,50583239622709),(1468,121505699700868),(1469,9445602264933327020201),(1470,64080447601127274584899606),(1471,140754267373773),(1472,9408965504506401276067),(1473,1148545463832297670),(1474,70125113957525223174881433),(1475,6107619398),(1476,70125113957525223174881425),(1477,905324691513983121),(1478,131403183644834),(1479,9224389968582155886770),(1480,4990007617582793221897635869736983),(1481,9445804952208547651729),(1482,9076798002144061571095),(1483,1031430429822329001),(1484,1148522920622030982),(1485,472948712347018595385354674312),(1486,109962438172777),(1487,3984965149813551734820),(1488,270246217769132073),(1489,1026913077574344741),(1490,9076640358562769715350),(1491,869299743725060230),(1492,8560284664479895593158),(1493,9076793500193768792262),(1494,9076798002144061104275),(1495,50583374045252),(1496,8560262142083443769353),(1497,454896551404675113),(1498,70377267748896),(1499,995415926924337330),(1500,463904850171043881),(1501,1062946280693661733),(1502,1026915276597567525),(1503,38689463573798571913543697),(1504,8523395679932774949014),(1505,128657693253824),(1506,77077212341178725563400278),(1507,1044961020786090153),(1508,9076838540037124382759),(1509,7969885235041178214486),(1510,4501284809600976396314),(1511,9408902454662783312048),(1512,1040432681274597526),(1513,75565907362117206267904146),(1514,9445881513952169935035),(1515,9224480046622017118371),(1516,1044961020786155693),(1517,414377898519330841),(1518,1153052361323290800),(1519,8412471985915394564120),(1520,8043699254927503499411),(1521,7969822186296669536391),(1522,995408229403304106),(1523,9445881518899032973502),(1524,1148542164492017842),(1525,7932955736791659724959),(1526,1067482317055287474),(1527,1126004372998037667),(1528,74356870862036485904154771),(1529,486445941139071012),(1530,8449410519962276364451),(1531,3837377677628564643910),(1532,9408965512754617630815),(1533,81917307691044),(1534,3837386668332527419400),(1535,1744450644276205706123557501714436),(1536,423386199433338905),(1537,8781695141208057897161),(1538,495453140528439334),(1539,9408708773487305949344),(1540,59380540940324),(1541,486445391383207977),(1542,9224480051571094864050),(1543,67103352950441143751065734),(1544,69218973125754597615673480),(1545,3286111874179291240596150509764612),(1546,1148547663124029610),(1547,1130524467246309524),(1548,38690312164585298643574825),(1549,3837170490052855488520),(1550,1159744929389318345341210996211433194479747076),(1551,414377899861377029),(1552,1582191373794258791633498526580740),(1553,106179065807071620372715647736749119029252),(1554,122604137185312),(1555,2251600032976984778332598683672619),(1556,1053962173263855674),(1557,140203102052525),(1558,138002400739352),(1559,2576059158259343650326785458044932),(1560,5839167541),(1561,1053962173263740972),(1562,128657491853504),(1563,999917878961684551),(1564,83021651206199),(1565,274853519207653858794623074310),(1566,900825484294955033),(1567,1053962173263806516),(1568,140752253780020),(1569,50583239294995),(1570,130307833151588),(1571,130307833151532),(1572,3984766960640668762129),(1573,3800295016303744548899),(1574,12961311734124079252163651856108781572),(1575,22541666254865),(1576,314468810017930061360973086726),(1577,17181671533),(1578,17181671597),(1579,77682560577619534917410966),(1580,15906586816),(1581,69218973125754597615673497),(1582,3837386693623241170985),(1583,463926291654434857),(1584,30830265051100522454581254),(1585,314468810017952583208743059462),(1586,17248010319),(1587,15053020596840490975298),(1588,8412679162495584509989),(1589,576530577130766395),(1590,4990042272649342409390900605296790),(1591,5704925209),(1592,864780199031644292),(1593,262469585527588075253608267780),(1594,1053962173263822902),(1595,262470492148165809933201719312),(1596,486445391383273513),(1597,3837125451857222836232),(1598,5839167513),(1599,9076653868811560468503),(1600,9076653868811559428119),(1601,1035945568885186585),(1602,15772459228),(1603,75318694191124),(1604,584378428267149782079415623825),(1605,1062976521022054601),(1606,576530575251464215),(1607,6107602964),(1608,9445602261084834889862),(1609,1053962173263708200),(1610,828761848849531013),(1611,9076843046387409870887),(1612,70377267486751),(1613,1153058959399805141),(1614,70377268002895),(1615,576530579479339039),(1616,8590581792),(1617,69825095966746),(1618,4722938472459994865684),(1619,137454323204269),(1620,17248551038),(1621,2105470),(1622,5704802324),(1623,576511335006248992),(1624,70375053107232),(1625,75566940325728392431321220),(1626,46734680629268),(1627,7084364968207005712532),(1628,101554491628484672312573968),(1629,106115154485396),(1630,468430990793293859),(1631,100063745957947),(1632,3837251552646923583513),(1633,468400752277372933),(1634,34636696854548),(1635,106115154485412),(1636,486445941138989091),(1637,118479416146543790589607942),(1638,1112484776747786402),(1639,628943363393017738862661935238),(1640,138002400968756),(1641,15905620012),(1642,140754267447516),(1643,130304208306228),(1644,17181671629),(1645,16845996224),(1646,1062975421308764229),(1647,46732801359908),(1648,140752253550616),(1649,17181671643),(1650,3837377657284981891077),(1652,1062975419295498403),(1653,98531291685284252786163750),(1654,1582191375910395534341555578077188),(1655,3837170491702391414819),(1656,8117522257819062173824),(1657,120959232442408),(1658,609131486396797645078865272894),(1659,564532698138107373520033136656),(1660,1062976521022021796),(1661,12214222855),(1662,6174711875),(1663,819754649997312054),(1664,30238650343432),(1665,13466600604851732316226),(1666,1819481190579929104),(1667,4722938507099913019447),(1669,12961311729172319095035640455412973574),(1670,3837377677625946963973),(1671,1071983718397567139),(1672,257510570782376071020819980296),(1673,116558433525781),(1674,468430991665971238),(1675,486447590608248900),(1676,33551602663466231138893873),(1677,499956736397221924),(1679,70374918447127),(1680,481942341511651369),(1681,46733807747091),(1682,127008962420909),(1683,106115154485269),(1684,69825095966779),(1685,9224480046622621212819),(1686,119686534117683002794442758),(1687,576530577130741815),(1688,549500184615862322),(1689,8523368657784315240595),(1690,69217681669002059599462444),(1691,1031425481885515820),(1692,1044961019779457187),(1693,3984965149814021595204),(1694,1076460377775333538),(1695,7896021708000048857174),(1696,576530579479969879),(1697,8707894644217054699668),(1698,70126147119328882098208916),(1699,14499438109751106387972),(1700,887309743919513732),(1702,207996898847158477818741964804),(1703,9076622342513851834518),(1704,22542136057861),(1705,1130522268021661844),(1706,71939609568164878675763374),(1707,633900866390546823362899493064),(1708,564567156804165031984178462917),(1709,819743653069250706),(1710,4990007617582793221878388376150036),(1711,4685950428514630565959),(1712,954853840913604754),(1713,842274297536159913),(1714,128654404575399),(1715,454892702778163205),(1716,212947450041573385342862540804),(1717,2109625640120602663034315274764292),(1718,9445881521099733590183),(1719,14290539729910203940206604704790134788),(1720,1026919682362613907),(1721,7859258841836089974932),(1722,1031430429688012948),(1724,140752858087550),(1725,990910679572963476),(1726,65289927305007552445276183),(1727,619044376439724661944037318790),(1728,8671001134076987064454),(1729,6863004039872313966650),(1730,17181769957),(1731,1677901844),(1732,17181802589),(1733,7969822190145161576581),(1734,7859150744447635071034),(1735,17181802707),(1736,140751784067130),(1737,576530577466515536),(1738,1153042463368626220),(1739,17181663445),(1740,584377824689863854081204355237),(1741,205521622862499596563317391364),(1742,109407715909654),(1744,40135731519513),(1745,423386197889835033),(1746,7969952822025367265413),(1747,576530578674532443),(1748,986407079945846932),(1749,65289853518022462789566597),(1750,9224480051571229081778),(1751,4058752127208035762198),(1752,999917878962077719),(1753,2576170576490284032236265043787782),(1754,990910679707459780),(1755,51682885673030),(1756,828761849185280169),(1757,609131789255712101706524459157),(1758,16779124956),(1759,57430765657765662059315344),(1760,8560118005452541960325),(1761,121501739794452),(1762,3984965149811873849380),(1763,129208119943341),(1764,1112507869512106132),(1765,4381495706021261492624337459609732),(1766,609136625549358428167913005109),(1767,17614096561584326929975633642000613382),(1768,118779396995073917778444292),(1769,119988322720105807885680644),(1770,118780098020886115820675078),(1771,973046562987099060803037364230),(1772,628947896938628284862258462870),(1773,47833453846550),(1774,1582191373794627758048966672064521),(1775,99517815881786),(1776,3800421132487614578713),(1777,4990007617582793537179848369430674),(1778,32989040255012),(1779,74357719596934553291792550),(1780,17181745316),(1781,4058752127206357917737),(1782,32989040255001),(1783,70125113957525223174865041),(1784,3837386689776091447334),(1785,70375052550153),(1786,1153061709118496927),(1787,74357424408491479600349384),(1788,17181802715),(1789,990910679573217413),(1790,17181917419),(1791,70125113957525223174865049),(1792,16846200961),(1793,15504023748),(1794,3837377668281373466660),(1795,4026966035),(1796,983043171880908649039961300998),(1797,17114652862),(1798,454910297112125460),(1799,1144045712898310318),(1800,5071211538142560840257239671783586),(1801,864790646271262852),(1802,119688378922696961564082182),(1803,7969822189595405746312),(1804,8523220017553987543176),(1805,65288746528717261757423752),(1806,5704745013),(1807,14315051745353585434628),(1808,2150185509078721673959301611405318),(1809,50583239565348),(1810,576530579479576607),(1811,7951021515669407993167168699236358),(1812,70377267748944),(1813,1148555360443310255),(1814,968391031162069145),(1815,9445602263284059660464),(1816,9076667381809868628134),(1817,139652943732894),(1818,544758907139085341769740632196),(1819,1067478470241067140),(1820,17181917277),(1821,104466155479194),(1822,15772393684),(1823,9371761233896812986494),(1824,70126146975193350909526149),(1826,609136625549169268745078964393),(1827,1107986675685277831),(1828,68916741670855888258367620),(1829,7785341243557791547526),(1830,77380661420849021799055574),(1831,7896030720696392024215),(1832,77380624446287282980651182),(1833,9445809455258419200176),(1834,9076626847213796245663),(1835,130857454854279),(1836,468414497984487432),(1837,70375053008913),(1838,999917328065290387),(1839,36876296268389996135145517),(1840,55531042054169),(1841,9076798002144061472947),(1842,1040457421293019305),(1843,860257906095480891),(1844,140754267496677),(1845,486445391383437348),(1846,1144042962843959422),(1847,140754267496621),(1848,8449581680390569533588),(1849,9224430485583491866778),(1850,6789217068525546537093),(1851,6789217068525546578053),(1852,1126029654919626820),(1853,126455314186407),(1854,14765531309),(1855,3959857177),(1856,71335072956957909446754452),(1857,14362337347),(1858,38552236802006370351273841550741864580),(1859,74356059205296692592320662),(1860,12064494896574430781444),(1861,119988322805682997972582406),(1862,1744480360882367976155257424183302),(1863,1067472972145934390),(1864,1058473471150669988),(1865,9445881489759491326086),(1866,13540261456164526620678),(1867,22541666271249),(1868,576530579479838767),(1869,8117526766917120196756),(1870,17181794524),(1871,3984965149813551734804),(1872,8449599694786998206597),(1873,1148553157863170223),(1874,116004651442196),(1875,9482617362365447209112),(1876,3837377677625947004933),(1877,414377900465627161),(1878,3984965149811403948052),(1879,1053963823135244342),(1880,76775866316508946987384979),(1881,38387195193896963911598121),(1882,17181917389),(1883,391847256133115929),(1884,743153319124181090),(1885,54429986775078),(1886,1026937274548166740),(1887,1026919682362122292),(1888,1157564759057039486),(1889,106115020169379),(1890,30239120105491),(1891,8560329707623531749549),(1892,8707894648615906992292),(1893,1026915284315185189),(1895,9408947490659057287334),(1896,819750800968704165),(1899,283744370790965256),(1900,77380661420849021799080155),(1901,1076490617700843655),(1902,104465954168967),(1903,1108004270019068039),(1904,1153052362061488329),(1905,140204511633628),(1906,70730204146716229030150216),(1907,69822255308815611099938950),(1908,127008962683081),(1909,1053968771273293926),(1910,8634058123378244501636),(1911,1053968221517553861),(1912,579421832369809290518511001762),(1913,125357748199465),(1914,1053962173935091798),(1915,9224480046622352752787),(1916,9371999953267587645566),(1917,1144042963045359742),(1918,9371914372228270162067),(1919,17114808540),(1920,619044377104023640624369950889),(1921,1058471821681655972),(1922,105565599014965),(1923,1572999),(1925,1148524020201087110),(1926,1148545463832068262),(1927,4381473423100591276289134458617989),(1928,4990047236498757693006849277739141),(1929,905319193217540233),(1930,1153061699789250623),(1931,619044377030187124733630783666),(1932,576512432638525457),(1933,9076843046385531412643),(1934,1053967671761666148),(1935,4381532844222661455497714086346886),(1936,1053962173263577112),(1937,9445881518900173824215),(1938,869290396399902854),(1939,628949409128920471276461736086),(1940,8707894651364685750405),(1941,9445795942808658911377),(1942,8523251546599669833878),(1943,8634071641874781896728),(1944,8560226109437932511365),(1945,1108014716453273778),(1946,463922444504735766),(1947,2596462902913540968263733874360386),(1948,4056954869442127651517530127909012),(1949,16779018413),(1950,619044375259119521631046901894),(1951,1040457422836760776),(1952,982955826990527067622706847750),(1953,9224412494277008490669),(1954,69824827531334),(1958,125356808290357),(1959,125909249368197),(1960,7822234731705210650708),(1962,69824827531286),(1963,864790645130338453),(1964,1031429879932166290),(1965,125909249630372),(1966,1067481769178464308),(1968,6308945927),(1970,7895981152508288794646),(1971,16779092188),(1972,38689463573800221180985361),(1974,576512435524575305),(1975,609136019462945982943312756886),(1976,269896318663066720822047588356)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2481343,get4 s2481343 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2481343 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x86e33f84911275 0x62c50e81231179 0x24ee03f83c914b2 0x339e0a2814914f5) (w 0x21a4618893d1276 0x1e8c2f1821b126e 0x76453d493b8792 0x63450e88bd1492)) (q (w 0x339c03f88690792 0x1cbc618893d1b4a 0x178c10d89371276 0x250c0bb849f127e) (w 0x21a409e83c902e6 0x21ea0bbc8ef0f46 0x21a43d18177199e 0x5de09e83c902e6))) (q (q (w 0x24ee50e812308b5 0x386a50ecab316f9 0x2b241ac8149148a 0x5140c54a498792) (w 0x29641a94a7b8236 0xf240a683ad0522 0x28cc12c82ca86a7 0xdc41e4869f1492)) (q (w 0x11642bc43ad8862 0x39dc02a82491c96 0x10c6092818b072e 0x92412d89791c91) (w 0x1cc0298125072e 0xeb449b497980fe 0x127c49f85e30436 0x250c3d1886906a6)))) (q (q (q (w 0x4f41e4817714f6 0x12d41cb421b82e6 0x39dc49f88bd0492 0x5cc53d821b0e96) (w 0x5dc1b8813d0792 0xd4e3d184808437 0xd4c49f874b0521 0x86c03f8937093a)) (q (w 0x4f41e481731286 0x86c206887a8437 0x4f41e4817702e6 0x29ec218421b8f46) (w 0x86c1b883c912f2 0x4f60b9813d02ee 0xe320b9c0f71d49 0x26f470a4177847e))) (q (q (w 0x392402285788437 0x4f609e89448523 0x23621d6cf590731 0x94441e440d84ca) (w 0x1e0432a448184ca 0x9e440e44b58e52 0x239423388da90f7 0x29ee237862e9493)) (q (w 0xe8c1d28139137d 0x333e63184aa96fb 0x27ca061c0c31e31 0x18dc3ba4ce786e6) (w 0x181c111862e9a13 0x34761b98ce70732 0x306426f8ebb07d9 0x34f21f6c27d0d02))))) (q (q (q (q (w 0x34f6338866b041e 0x12526a5cd1f027d 0xdcc1ca49cf939e 0x1d7c777857a9aef) (w 0x32167b38c850e6a 0xea2206c2510819 0x26da6cfc04d009e 0x3d0c46a4e15822a)) (q (w 0xfe44a089430ec2 0x387459b8bb91e0a 0x389a70dc937127a 0x37ac3bf8d470dd2) (w 0xe8a3bfc27d15fa 0x364721c727137e 0x99412884e10aba 0x380c59e848908c2))) (q (q (w 0x24cc49c877f1286 0x179c49e886910ce 0x11a451444898da2 0x404721477f8226) (w 0x25042338b350aba 0x18142f3852d0912 0x174449989390c02 0x24f449b868b0efe)) (q (w 0xe8c294887a9c87 0x1e342fe87510ea6 0x21ee3c58c19155a 0x1e8c49b868b0912) (w 0x1226499813d120e 0x12c439382a10745 0x250423387db0aba 0x7d443d85f90912)))) (q (q (q (w 0x386c477877f1c86 0x241c49989370d16 0x1e8c09e893d0ba2 0x7d40f68b7c8543) (w 0x1804556855f005e 0x24fc2f1853d175e 0x24cc49c82a10b42 0x4f449e85d1120e)) (q (w 0x150474544898f46 0x4542da8b570bf3 0x250a2dac5d11c3a 0x142c5008e030dc6) (w 0x2edc0c885db1946 0x23bc1b9877907d6 0x1e1c4a08a990b6a 0x14a43de8db31e82))) (q (q (w 0x24e430085fd1cb6 0x24f42e888671266 0x157a3bfc68b0ec2 0x17e608a8b570bf2) (w 0x250c13e860f0ca9 0x176c2858b7d9c06 0x23bc1b98779176e 0x3d044a08a990bf2)) (q (w 0x18142968c630f7a 0x174443389331272 0x1dfc3458761127a 0x142c5be8c509833) (w 0x3d9c5db85db09e6 0x16d44a088ef06e6 0x30640fa87bd1e82 0x24e4345877f0f0a)))))) (q (q (q (q (q (w 0x1e8c49e88671266 0x1d84204840b07fa 0x241c2448403123a 0x139c3c345b5827a) (w 0x36cc6658c611946 0x157c27a81f50352 0x2ebc7a286010bfa 0x168449f85e30a7a)) (q (w 0x102c20485b5126e 0x219c49989390912 0x4f449e85d1120e 0xe520d4c8b90f46) (w 0x12261b987611e7a 0xe8c18e85d31b65 0x2ab43c6887b0276 0x178c72d89a1152a))) (q (q (w 0x25042b68e0289cf 0x6ac46a8b591e76 0x5c44a1876107f2 0x219c499835f1d66) (w 0x30320b8c7a30bc6 0x176461a8e030e9a 0x3d9c2b685670bae 0x15b613e89f48acf)) (q (w 0x1a8c6d986eb1a81 0x17642fe8c350a52 0x178c49985c70bae 0x219c49c87c1108e) (w 0x1c046b2866e8b6b 0x1de479d87090d8e 0x15b44a185b50eee 0x1d841f485671282)))) (q (q (q (w 0xdcc3d1893f120e 0x24743de817111de 0xff4201840b0812 0x24dc2f18e5b09ce) (w 0x219c48388b9127e 0x4f43d189391266 0x6a42cf85a30936 0x6a63988e6282e3)) (q (w 0x14822b3cd030d85 0x2ab43c485dd0dc2 0xea41d282730e42 0x2f241d145218e8e) (w 0x944132884a8e13 0x2df612f884a90f7 0x2f04290c12f0a41 0x330c0364bc98932))) (q (q (w 0x8ec53d4d038562 0x28cc02284ca8477 0x2a061268a8094f7 0x301270dc27d1149) (w 0x9e46e74e4384fa 0xe8c0fa81ed0aba 0x17f438f87510ea6 0x17443c58aad0c02)) (q (w 0x4bc61b865683db 0x9f434084df1d76 0x250c5e482a0986f 0x17742f1893f186e) (w 0x219c499893903da 0x24f43d1813d120e 0x176c279852e83db 0x1d841f58f670b7a))))) (q (q (q (q (w 0x1f3c41387a30efe 0x17f41b9893910ce 0x7d43de85f911de 0x24cc2e889390c02) (w 0xa8649e87a310ce 0x52c2c8854f0349 0x2f0424c8bad0eff 0x124c62e89430e8e)) (q (w 0x14ba5e4c937127e 0x2f2261bcbaf08da 0x38ec09e890703c2 0x25043438f41186e) (w 0x20642fc88ef0542 0x1f3c3e087bd104e 0x24e430085fd03ea 0x17443d188671266))) (q (q (w 0x102420583fd127a 0x241c0f68403123a 0x2ec0db42a1827a 0x15040fa819b0c0a) (w 0x17e42af87e90f7a 0x36c20dbc5d1022a 0x1a0432c89e3091e 0x5cc1d645f984fa)) (q (w 0x174430b837319ce 0x3d040fa87bc82e7 0x219c49989391832 0x2f020fac687127a) (w 0x7d449b84990efe 0x2eb40b989411c76 0x24f42fc89430e8e 0x1e1449f81b711de)))) (q (q (q (w 0xa842ee85e10bc6 0x100c2058409123a 0x22e449e81ed07fa 0x24e44998867120e) (w 0x5ce0b8813d0f46 0x32520f6c6c70339 0x77c0d241f58242 0xfa41f7854f0543)) (q (w 0xe4c10a82110e7e 0x1dfe3b083730912 0x1fa65398b7d0725 0x4fa5bec1031885) (w 0x12225d6c53d0a82 0x159a244c77f0032 0x175c77744f989f2 0x299424c85208acf))) (q (q (w 0x1dfe61c85948a43 0x2074423852b0f81 0xdfc4f94bc98dd6 0xdd422c4c198c3e) (w 0xfa415083ee986f 0x1b245dc89428543 0x181c3644c398c32 0x8e45dc862f1286)) (q (w 0x235461c89410d0e 0x1d7423083f91e0a 0x256c3ef8d4a8d93 0x379401682270f62) (w 0x30e61af8e07070e 0x30e262ecbb31281 0x175c2ec8c350d92 0x24cc2bb85790b8e))))))) (q (q (q (q (q (q (w 0x1b262a4857f10ce 0x3cec17085d70541 0x3c1446a876106fe 0x22f41c38c3987f2) (w 0x325607b811d0246 0x241c1af815f0d92 0x2bcc6d546c9827a 0x2f8449a88bd07ce)) (q (w 0x2bce1fc88d517de 0x23545f78be11179 0x1d845628de50462 0x175c2ec8af318ba) (w 0x26da579c7610aee 0x47409188bd1872 0x2bce5798bef81ee 0x1b241fe8403123a))) (q (q (w 0x241c0b8838307a6 0x152409e88b90f46 0x17d460746c982e6 0x298c1d68143028e) (w 0xdcc092854910d2 0x30e652a894294c7 0x298c4a08e490a42 0xdcc1cc8223008a)) (q (w 0x15e4230813d120e 0x15dc2eb8549024a 0x303a290c549024a 0x4bc2ee89431782) (w 0xd9c555878b15fa 0x241c290891d0eaa 0x152409e87a310d2 0x2f066be878a8a43)))) (q (q (q (w 0x11453182e3145d 0x24741b9839907d2 0x1d7429083fd0806 0x15e42eb85d9186a) (w 0x1b2447781250aee 0x4f448381710a92 0x3182290c1731172 0x9e42c38bc9139a)) (q (w 0x1c7c3a887530276 0xfb44ab878d09ce 0x139e2f18a951342 0x6242b58c590ef1) (w 0x4bc1f581a503aa 0x14ec2a5854d0b12 0x247457987610e7a 0xf4c27383fd0806))) (q (q (w 0x24e40b981710706 0x1e8c48388671266 0x24fc2f1813d1172 0x123c38443d38a42) (w 0x161c556878d1286 0x1cbc29d873907da 0x9e45e485fc89cf 0x1d443a983a30b8e)) (q (w 0x2ab43c685770276 0xfb427389a1152a 0x178c43389331272 0xdc0ea818687db) (w 0x152c2a6845d034a 0x1d3424d866e89cf 0x252c673847d0c72 0x1ad417286b704d6))))) (q (q (q (q (w 0x17640228c35126a 0x139c2bb85790bae 0xe641f4815d0422 0x24743b083731c76) (w 0x4941f683fd0806 0x148449f83d311de 0x21a4483817302e2 0x57609e88b90f46)) (q (w 0x37c20b8cb9112b5 0x303a0b9c6830922 0x15440a3818b00fe 0x241a172c3cf0236) (w 0xfe470e43d3827a 0x147428d878c87db 0x118434d864289cf 0x148636d81151452))) (q (q (w 0x347c713875118cd 0x1f8c09f809b012e 0x25e3df87b90f62 0xe4a04dc1031a45) (w 0x22f231cc3cf04b6 0x1b2651d8a250fda 0x259a384ca1711de 0x28ec512887f1ea2)) (q (w 0x78460747b9879e 0xd7c1018cde945f 0x28a4018809694c7 0x174408a8b7d14ae) (w 0x24cc49c815f14c6 0x1e8c4ad895710ce 0x1a143ed4a639862 0x2c4e33c8b1295e7)))) (q (q (q (w 0xa0c5c8c6e30d59 0x20943fb87ef05b2 0x1efc4de87b1074e 0x8bc2368629012e) (w 0x1c7c39185211282 0x323c2af82230062 0x4545be8a571452 0x57c1f688d50ba2)) (q (w 0x24cc49c815d053e 0x10243d1835f10ce 0x30c41e98a630806 0x25e49e815d0e12) (w 0x63c70b80d103fd 0x1ef4704898085b3 0x186c52d43d38fa2 0x2942198be08a43))) (q (q (w 0x35646da4629814e 0x25e40a38c368fdf 0x63c0c4805300e6 0x17d23fbc3cf024a) (w 0x541724a6383b6 0xf3c4bc843085cb 0x127432e82ca8863 0x9646d282d90582)) (q (w 0x165476f845902ea 0x10c439883750352 0x175c3fb8a6305ca 0x4942a485790aee) (w 0x18a445e4175879e 0xc2c12382550126 0x24d4367834d060e 0x30d41fc8f0511aa)))))) (q (q (q (q (q (w 0x80c68f8bfe8353 0x235216cc95712b6 0xfc4a0830d047e 0x175c61a8579158a) (w 0x15242cf85770bb2 0x28bc3da42e58446 0x15242cf8381028e 0x22f415f82208863)) (q (w 0x1b2c30c84310c7a 0x100c48e82e51c92 0x4441c2822305b2 0x24cc0af83871c0e) (w 0x15fc1af886910ce 0x30d42e389070f46 0x15dc2eb85d90352 0x57404b859f0a92))) (q (q (w 0xd2c0494221827a 0x1b3c171830d060e 0x16c43df87d6857f 0x1ca44ad878b01c6) (w 0x37321a5c35f0c12 0x250c3a384990c3a 0x24743aa869f0696 0x8bc11f88d5057e)) (q (w 0x24cc6f282230486 0x2352121c57f10ce 0x247456682bf13ba 0x11f44a082430806) (w 0x30d40d482211b4a 0x15e42bb85d70bb2 0x15241af855702ba 0x241c3d180970b3e)))) (q (q (q (w 0x25c1af8c95027a 0x29c2110c13d120e 0x24741728e490c32 0xe1416c82230806) (w 0x57c1c38e070222 0x15fc1af88671266 0x6a42e389070f46 0x175c61a813d02ba)) (q (w 0x15242cf85770bb2 0xdfc1f842bf812e 0xff4201891d05ce 0x51c0d28243117a) (w 0x11f40c58e171282 0x1d7415f807f1b4a 0x175c2ec8c350352 0x155c0ae85790aee))) (q (q (w 0x167c2a4813d120e 0x325411087a3012e 0x25c09e890706be 0x1de436a81a88443) (w 0x2f240d885fc8487 0x161c2488e5b133a 0x1c7c3a88753063a 0x256c54a878d0276)) (q (w 0x219c499893912ae 0x6a215fc7a30bc6 0x3cec2eb81a98bb2 0x24743b083f911aa) (w 0xafe48382bf0806 0xc743d88e5b0fa1 0x1e3410181390276 0xb42f1895712b6))))) (q (q (q (q (w 0x161c1d08d1485b3 0xb9633f84910b1a 0xf4c2da8c851281 0x102c20482e51cb6) (w 0xafc1c3838505b2 0x24cc49c809702ba 0x24fc2f1835f10ce 0x1e8c09e89070442)) (q (w 0xb663428ab4857f 0x168c172c2bf126d 0x2fbc48342e7812e 0x1a5c172434b827a) (w 0x123c32889430cde 0x9cc38f86e10b0e 0x5744ab8a950f1a 0xd2c09e89070bc6))) (q (q (w 0x25c3d18221127e 0x25c1a582be85cb 0x6a60d48242857f 0x3cea121c54b1b51) (w 0x8fc30088d50b8e 0x30440c3894103d2 0x161c2c4848f025e 0x90c0d4838500fe)) (q (w 0x241c1af87610696 0x3141e943f1827a 0x171c4a085fd0c02 0x14ec2bc857708fa) (w 0x24dc12181a907e2 0x102448e8761057e 0xb9c17284030816 0x24e40ae87a30696)))) (q (q (q (w 0x4f448388671266 0x88449f85e3012e 0x31ac49f41a991de 0xafe2cf82218f46) (w 0x882172c7a318d5 0x247420182bf02ea 0x49409e89071aee 0x57404b81a9079e)) (q (w 0x4f630c8f02812f 0x5761bb811b072d 0x26fa0bac73b072d 0x48c509406780ce) (w 0x8864be85788353 0x2b5a15fc47d16ca 0x210a110c47d0442 0x28ec5128e3f12ce))) (q (q (w 0x9941cd42e7879e 0xd2e51c88430242 0xdd41488da51085 0x28941cd83950e7a) (w 0x25c4a24291824a 0x2544591889c812f 0x1e2a1e9c45508a2 0x1ba1f8c7530bc2)) (q (w 0x31fa218c7b10f8a 0xb8c18345b19aca 0x2240da42e38d9e 0x18a679f8cd48b6b) (w 0xb123dac05d02d9 0x37cc0b547d780b6 0x59c0148aba8fef 0x2c8c2f385f716c6)))))))) (q (q (q (q (q (q (q (w 0xd8c1b28aad152a 0xe2452b87210e4e 0x219c49987a317b6 0x24f404b889b021e) (w 0x380c37489428bef 0x313c74589410f7a 0x219c49989390472 0x1bc3e4882c92af)) (q (w 0x30465a84a90a5e 0x1f262b2860502da 0x179c4ab882d83e6 0x118401887890f16) (w 0x157c2b280fd0e3e 0x25c44d810f0f46 0x259e2e8893c92b7 0x17dc49e85d112b5))) (q (q (w 0x256e2e88b568bef 0x24f444d8979821e 0xc6c32a497d812e 0x118474589570f7a) (w 0x159407e8cc50e46 0x250c4b386810abe 0x313c4a08a99167a 0x219c49989390472)) (q (w 0x43c4be82230bee 0x17de04b889b127a 0x43c2b280311059 0x25f444d85f70ba2) (w 0x17de49e80970f46 0x7a416c74b1d61 0x3824abc24904b2 0x1b1c5b340e18ede)))) (q (q (q (w 0x5b401487c88edf 0x321c16249679452 0xf046dc497d81ee 0x1d846ca4a2f86e2) (w 0xf041ca4a638eee 0xddc41d4acd86e2 0x2d9613c8ddc9647 0x144c5ee832d13a1)) (q (w 0x1a2c159432d97ca 0x54c2ca49d180d2 0x4343da4b678aa2 0x2df60268e8c8f6b) (w 0x1e22550c2511541 0xe4a5f0c8a5192e 0x93441e4bef86e2 0x20ea608c8b104be))) (q (q (w 0x3044129824904b2 0xf763a483dc9823 0x2f4a240c25b0901 0x2f4e6b284ef0ed2) (w 0x30de22984570ca5 0x31762ea846d0ab9 0x1202633c6bd1811 0xfba63fcae1144a)) (q (w 0x1d8467382a10b86 0x63e03c818e8b87 0x2ca642c2870585 0x321e34f8ac91bde) (w 0x2b24643828b0585 0x17c0194c958d3e 0x123264bc08b0482 0x1a41584cb594d6))))) (q (q (q (q (w 0xf8410582829a2b 0x34266848ae09a47 0x352e00d80131dc9 0x188a684c7611a11) (w 0x1b5c43b46b18d62 0x2c063a58b009ab3 0xe92640cc8102d5 0xd941c34d7d9a8e)) (q (w 0x158e39185629b2b 0x33fa53ac61714e9 0xca44a54cff86e2 0x252e3128cd28653) (w 0x109a6d4c7491e35 0x3b0454644278e8a 0x36c63a18f229b57 0x3b1a5b3c74b16cd))) (q (q (w 0x1d0437c4dcd8d1a 0x373e3ad8efe8df3 0x2b7a6f7c3cf1ced 0x168c6d24adf80fa) (w 0x31860288c609b4b 0x2a126f8c7a91d25 0x1d143c94a858e96 0x38263988e448f27)) (q (w 0x2a0a4ffc37b13fd 0x19f47214a838792 0x1b261e786c88cfb 0x2ba5f7c3c317dd) (w 0x3478840af9c8e 0x390e3a48f009c2f 0x3ce2722c00d1e1d 0x115c4314e6383c6)))) (q (q (q (w 0x13e628b84f890c7 0x170a73bc29f1d4d 0x14745e445c386e6 0x325e2358c969793) (w 0x36aa4cecca11339 0x1eac6c24dab8eb6 0x27fe3a489fe9d1b 0x2ba541c7451505)) (q (w 0x1d2470b40af86f2 0x2e7e3428b9e9c2f 0x29d264bc105192d 0x2ab41d24a758d22) (w 0x22920e4c1cb0392 0x348e1b387551a46 0x70c64f87210749 0x1af41118a188387))) (q (q (w 0x4c00e8cb29d27 0x198e07986629d4f 0x188a552c3c11549 0x772311c6b7043e) (w 0x32fa0eec3c10e92 0x211a35bc91f0eaa 0x1aac69186eb0fe6 0x22945578789063a)) (q (w 0x1cbc52247f386ce 0x13c32b4cbf81ea 0x19e44b6405180a2 0x9941cb4d238cfe) (w 0x47c00f4eb18242 0x1840334eb3824e 0x3b06777857480cf 0x36a4763c04508b1)))))) (q (q (q (q (q (w 0x185c3468b3d0c76 0x1a7c5648a889b53 0x3b4e3b08ca69d9b 0x351276ac7610ef1) (w 0x1a740d4ca5b0352 0x18647484d4588fa 0x3b7e23584ac9d23 0x2a3a6fdcdfb1c69)) (q (w 0x2f045554ddb9bb6 0x4dc6ed4bc18eaa 0x30363b48c0c9bb7 0x38d62cd89f10b89) (w 0x3b02772c1070719 0x3b0639a875d0ebe 0x2f32359c6b307dd 0x1d540c985e7155a))) (q (q (w 0x1ce430f8dfa9dff 0x368e2f18da29e03 0x38e63b08e390c01 0xe94140827f16b9) (w 0x3400f4f038746 0x126447e4f09802a 0x366431e4f0f9202 0x39ce3b48e729b33)) (q (w 0x2aba359c7690d65 0x18ba788c36d05a6 0x1ad46b24f1990c6 0x25544408a008d6b) (w 0x3c6e13283989103 0x312a440c9771101 0x3a9a791c22504ee 0x2f9c2ed4f398036)))) (q (q (q (w 0x3ce279ec7431d6a 0x3a3c3ba4f3989e2 0x1abc79c4e8f9d6a 0x2f9c79cceb50eea) (w 0x1dda79fc7970eee 0x1b6453c4f3d9e7a 0x17c7814a6b94d6 0x1f42644f4180ca)) (q (w 0x1954355820c9e87 0x29bc2b24f4795de 0x29be34284671d3e 0x38d27a4c6c71889) (w 0x241271ac54f0bde 0x30527a5c35f06c2 0x3341644c158d8e 0x14dc58a4f53948e))) (q (q (w 0x37de2d58df69eb3 0x311a7afc7a5146d 0x156c78c4c478d8e 0x3b8a2adc5cf0b92) (w 0x1cbc2bd45c98eb6 0x26ae77789aa9dc7 0x2fc27b1c59d0939 0x1cec3384bf186fa)) (q (w 0x324a7b5c28f07ba 0x3a543764f738bae 0x71476b46ed8a3a 0xdc41df83b49d2b) (w 0x124433f86569daf 0x3dde79280969eeb 0x3de610782130769 0x36b231ac6350e7d))))) (q (q (q (q (w 0x30e44a04dad8ec6 0x3dee0eb81589873 0x2b5c128826508b5 0x3dfe2db857a9efb) (w 0x3e0642586791091 0x39d61b883c11ce9 0x11727c1c6810901 0x22e27c2c26504a2)) (q (w 0x3e1e4a088d5046a 0x1f6a5f1c05517c5 0x2ccc08181170ab6 0xe6208bc4670d0a) (w 0x30646bf857b1d8e 0x36ca3edc3730e8e 0x3e263c3878d062a 0x16242c3813b18c1))) (q (q (w 0x161c09c89ce9f17 0x16927c6c53d1566 0x1d7c62c4f8f823e 0xa827c8c77b0eee) (w 0x2ca46af4f938ed2 0x302436086530f0e 0x1d544a186870c12 0x1e8465586e10dde)) (q (w 0x1b1c3ae87750d76 0x226c0f988b90d46 0x1d841504f959786 0x21a47ca891d12a6) (w 0x33b4483495381ee 0x250c3a48c4f1aa2 0xff43438c0917e6 0x3b543b086bd07d2)))) (q (q (q (w 0x22e449c89330b86 0x24fa2e1c89b03e6 0xee43a583b31cce 0x313c6a88c2f120e) (w 0x25143d08167025e 0x24e44998dcf1f22 0x247444d81f31172 0x49407b89530b86)) (q (w 0x1dda2e1c941023e 0x170c46a49538ec2 0x83c1268211042a 0x3e3c1c888bd04a2) (w 0x104111838f023e 0x175c2ec89348b87 0x1d841f783050ef2 0x22f407480eb1e0a))) (q (q (w 0x170c4778041048e 0x175c3658c34860b 0x399e3bb87751d6a 0x1e9404b8b2b1135) (w 0x24743b08e671f1f 0x22e449b838906c2 0x3dc111869b0d32 0x3612733c5c311de)) (q (w 0x24dc73380f71f1e 0x284c3688aa69f1f 0x399c02088690b46 0x31c47b74f9188fa) (w 0x2474553872d0c36 0x241c1b086d11c06 0x3e441ec8a570712 0x3dc1118f8f08fa))))))) (q (q (q (q (q (q (w 0x399c2e188ef0082 0xfe41c643d99172 0xf6412b8c7191aa 0x170c47780f70446) (w 0x399e3a08ece87b3 0x47445e824718e1 0x23bc02080f70446 0x640944c718b86)) (q (w 0xf64020826f1d9f 0xe32638cc710b86 0x3dc1118c71060a 0x3d7a182c5c311de) (w 0xc1413489450eda 0x4a2638c5c307b2 0x1e227b7c77d012e 0xc6620283e10632))) (q (q (w 0xc146b88f6f18e1 0xc162e183d90082 0xf664a18ee9126d 0x37a2202c10916b5) (w 0x175c79745c38f56 0xf8c0e5878a98e3 0x31c43bb41cb880e 0x3cbe2f1858c9ae3)) (q (w 0x152439f83751bf5 0x1da439f4dfb8e8e 0x3e3e29b87189edf 0x24745b8c22316e1) (w 0x3e561ba88bc9f23 0x16322fbc5f71289 0x4dc6ed8daf1e2a 0xe9c18f8ddc9e2b)))) (q (q (q (w 0x377613e84df0cfa 0x307a68ac6831a29 0x14bc2ff4c1f821a 0x1a646c248299052) (w 0x18c6eb88109f2f 0x9e40e88c61092a 0xe9c547827504fa 0x4dc29e858b1802)) (q (w 0x148634c85209baf 0xb2a7cccf710c5d 0x3e6e111823f143e 0x1b7636e86cd1869) (w 0x2f02683c7551a0d 0x92c22d4bc18806 0x351434e8c5b15aa 0x11fc23b8eec98b7))) (q (q (w 0x35167a5838488ef 0x356e0b780e71ab5 0x1e2406d82030ff1 0x100c55588a5155e) (w 0xb6a3fcc319005a 0x1e24355820501ba 0xc640168aaf07c6 0xe8c0e6813e81bb)) (q (w 0x7ec226413f874e 0x362e6c58dca840b 0x2abc0c981951845 0x29320c9c75507c6) (w 0x308e226844503f6 0x121413281750c81 0x1ec403084ae82eb 0x2da450087d10a52))))) (q (q (q (q (w 0x3bb63d489ae9b97 0x3e762a881470b2d 0xf7634a8e0907b9 0x38261b087550e51) (w 0xfe01f850f0919 0x153c2c885ef012d 0x296449d818a8a1f 0xf243a5814d1c5a)) (q (w 0x2c9249dc07f0b3e 0x1a5c1634b258c2e 0x3ec6ca4f9f80fe 0x36563a08dac81f7) (w 0xe9c18f81391b95 0x1c94308860f1d76 0x3dd45c386590bca 0x1a2c13e849102e6))) (q (q (w 0x2e1e107826a82e7 0x18c30280c70565 0x7bc65c40c783ee 0x1fec3fe87cf1056) (w 0x19fc2488f149057 0x161c09989ce9973 0x1eac3ba49cf8b12 0x307660d8c1c9b5b)) (q (w 0x212a6e5c0111d9d 0x212a767c25f049a 0x212a78ac39b0242 0x3bfa7d0cdef0492) (w 0x31b41db4eff880e 0xf0c1b88019028a 0x3bf47b1882c98db 0x1af42308630905b)))) (q (q (q (w 0x3e8443d8b869dfb 0x28941c981210fd2 0x1d2c0a683b91222 0x1fa64a18371077e) (w 0x2c0a5c3ccbb1285 0x1d7477585d9161e 0x85420e873f0ebe 0xefc1b883931ef2)) (q (w 0x212c4a185490e96 0x2c0e5c38127023e 0x2c2a5c3c1271095 0x83c46583b9025e) (w 0x3dc093884b1476 0x25bc4fb83950726 0xefc1b88b030b3a 0x1fa4456874b1286))) (q (q (w 0x64008812a9607 0x39427b1c7e91606 0x1c5262bcc5701a6 0x25428a84e50dfa) (w 0x2d9c72e84b701ae 0x1d2c3c585dd1bee 0x1e8c62b89990aa2 0x28fc15c82b7145e)) (q (w 0x10644cc82990eaa 0xff420d841d174e 0x212c5f881531676 0xefc1b8888b0082) (w 0x1fa4581874b1286 0x2564a18cc71ec6 0x2fc40208f791095 0x254497841115c2)))))) (q (q (q (q (q (w 0x32ec3a58943077e 0xeac4c540959286 0x3dc04a8991024a 0x320a15bc9431976) (w 0x262c15b88ad012a 0x111c20d8a3e8a2b 0x3a644ce47e9889a 0x34842f181f31932)) (q (w 0x9244658687189e 0x3b3c425899511ce 0x22b428a89f710f6 0x26444ae8889056e) (w 0x32ec02080f7012a 0x26643aa83710726 0x250c1df888b1e16 0x222c78589990f46))) (q (q (w 0x212a04ac943077e 0x32ec07382110082 0xefc73d83b315c2 0x24bc4a1841107d2) (w 0x2fba15bc371012a 0xecc07781451f42 0x9c420883bf06e2 0xadc4a18095125e)) (q (w 0x96407489a681df 0xefc5708cbb145e 0xfa415b80ef0516 0x10441b8888b04e2) (w 0x3be4a18095125e 0x3de402080e71095 0x1cac5708cbb076e 0x254497841101de)))) (q (q (q (w 0x2561b88943077e 0x3be181832105d5 0x3c9215bc7ab0889 0x3362181c88b068e) (w 0xc86020812b0bb2 0x22943da8c4f137d 0xc8406c89f71316 0x25fc4ae81fd0382)) (q (w 0x246406881e901ee 0xe5446588ad012a 0x110454687370726 0xc0c3ae875f1dd6) (w 0xd5c15b8761125e 0x1e840704303856e 0xc863d5844681c3 0x17444da43038606))) (q (q (w 0x21ec51c8f148883 0x1ed6093839a8a2b 0x27dc51d884b04b2 0x175c3638eea933b) (w 0x1eac3bb87751d6a 0xb4c10649a78606 0xada4dac60d04ea 0x1d0c3cb42b7868e)) (q (w 0x222c15b8f249607 0x11bc62642b78642 0xab4514827904ea 0x111419a86870212) (w 0xc840f4897f12ba 0x269c4c580951232 0xadc45682350f56 0xbcc67742799196))))) (q (q (q (q (w 0x18341b4820d1992 0x313c0b38c4d1842 0x8d43438b3308de 0x2b8449742b78212) (w 0x2224111822907be 0x3aa40f4897f12ba 0x42434380951232 0xc54415833a85e7)) (q (w 0x1e842e88c6f1b36 0xab42368335088a 0x2ca461082f31666 0x22240848c4f02ce) (w 0xc840f4897f12ba 0x24643438ea904f2 0x269c4c588cb012a 0x29cc7678f1485e7))) (q (q (w 0xbcc45683df9446 0x212a13cc27911ce 0x48408d8179050a 0x289442541798736) (w 0xd0c0bc82590492 0x9e4190888b1e4a 0xa1605381fc82f3 0x17442b2846f0f91)) (q (w 0x7a422287a10212 0xa7c4d3898b0642 0xd5c0bc88ad04f2 0x1024373417984f2) (w 0x208c3e787af0bda 0xa427a84731016 0x110425480c1026a 0x28a46478b5f0c02)))) (q (q (q (w 0x1744084816d02ce 0x1e8c776899884f3 0x2224641857f04f2 0x25448c897f12ba) (w 0x262c19081e90606 0xbce0bc8995134e 0x22b4181ca230a29 0x5e60bc899505e6)) (q (w 0x2f22179c3031329 0x2abc3c4860505aa 0x1d543c585e70bc2 0x257444485d10607) (w 0xfdc04a891906ce 0x14b430243218f46 0x26d40c9896f0b8e 0x3b1c0108da50af6))) (q (q (w 0x8d439e83751096 0x494465839b072a 0x1e8c190898b133a 0x24bc4cc836707ee) (w 0x3c946118a8b0622 0x7a421e8a4703f6 0x25fc4ae888b1112 0x239c511817907fa)) (q (w 0xbcc04a891907be 0x369473189628643 0x1cf41ba884b006e 0x2674092839b072a) (w 0x26cc0c2443d812a 0xe6c1ca803706ba 0x310c4d844418242 0x2ccc686846d0ba2))))))))) (q (q (q (q (q (q (q (q (w 0xdd41ca80f7191e 0x3484220884b0402 0x25744448687046a 0x110604a891912fe) (w 0x11ce51d87ed1095 0xc8421e84411315 0x239c179817907fa 0x288c23988cb07be)) (q (w 0x2e1c1cd42f3915a 0x27dc7678a730643 0x2ba4359894e87bf 0xdcc6bb8ae1082a) (w 0x1e8c14f87f2887b 0x4ac4cc89c50eaa 0xe544e1804117d2 0x262c641815f0726))) (q (q (w 0x1fca220c0951232 0x1d543d183031622 0xd9c676447386ce 0x12a45c588ca8953) (w 0x107c545829d016a 0x13ac01084731332 0x25bc220837706ea 0x7cc1fb810914de)) (q (w 0x222477585d71316 0xff44bf895d1116 0xbcc04a89190c4a 0x10f44978eb50b8e) (w 0x1b1c0bc82f10eea 0xc6418144418eea 0x1e8c1b381f307ee 0x1d3c3b08a8d125e)))) (q (q (q (w 0xff44ae88890882 0xbcc04a891902f2 0x3baa181c7ab0b8e 0x1dec3af875d0daa) (w 0xc0e3d583030eee 0x33b41398a211195 0xa439380c10746 0x15942af860500b6)) (q (w 0x24644bf895d02da 0x6647af4441812a 0x174422087a31332 0x3baa220c10903e6) (w 0x262a254c75f0eba 0xc0c47383df0882 0xc0e179817907fa 0xc82189c3130fb1))) (q (q (w 0xc8651c89f710f6 0x24bc54683f708e5 0x984684877511ce 0x170c74686d10f56) (w 0x257444481f30ba2 0x5e41fe80951232 0x2654190898b05e6 0x7ac0b341798606)) (q (w 0x71c4d041eb826a 0x71e09a8167198a 0xada072c19501c9 0x9e422088e71622) (w 0x1dec2ec898b03e6 0x100c3d18da30daa 0x1d8454684a9125e 0x22b44bf895d1112))))) (q (q (q (q (w 0x5e41e588cb079a 0x265204ac0951232 0x31bc4c542b78da2 0x3bac4e585d70e46) (w 0x1a1c36b86c711ce 0x1af475a8777056e 0xf2c46580950eea 0x2560bc83cd115a)) (q (w 0x2520bcc7551405 0xddc51340958f56 0xbce34c8aa6856f 0x1312181c7a514d1) (w 0xe62190c4c90306 0x2544a143df8242 0x24bc3688876812b 0x110604a890106c2))) (q (q (w 0x11041c282230b85 0x11064a180951202 0x1104239c7ab1285 0x11f42d181a88883) (w 0x110622089948353 0x12a62a4859f0aed 0x1eac43b83f5125d 0x250c04a89010da2)) (q (w 0x1ace0398e408a2b 0x11064ca85150881 0x8fc35282d505f5 0x1ff447386eb067a) (w 0x2843d58b7b108e 0x326418c8d410f82 0x22241b083f50eaa 0x2404220894312fe)))) (q (q (q (w 0x38ba19ec29f012a 0x396c19e892f0f56 0x262c54289910bc6 0x25448087a3166e) (w 0x25bc4a183c506ae 0x3a8c541433d8882 0x301c3a28ae51e4a 0x14561e283570f52)) (q (w 0x290479287ab0895 0xf141ab807f0d3e 0x266419e888b1286 0xcf64a1888b0a2a) (w 0xc640e58c3b0f11 0x25fc44487a307c2 0x222c5d380b507fa 0x25448083f506c2))) (q (q (w 0x2664208892f0eaa 0x72e4a1833d083a 0x1a7c38c8e0f1eb1 0x24ba19ec537014e) (w 0x2544808e7f1c5e 0x22b44a183c506ae 0x1a146e241cb8396 0x250c3d581ca8a2b)) (q (w 0x1b9e20187f28397 0x1ebe04a89c91201 0x2a2c4cc87550dcd 0x1114226892f03f6) (w 0xf4414f888b1846 0x250c1ab87af115a 0x254480847306be 0x2a2a373c1cb1232)))))) (q (q (q (q (q (w 0xf44222844d03f6 0x11cc4a183571116 0x1b9e37387a31332 0x246404a8ded1201) (w 0x72e37388ad0396 0x17c63a18a8b0be1 0xfe4373c5d7188d 0x24043b087770eea)) (q (w 0xf4461147af812a 0x2541fa89008fdb 0x356447347f38396 0x72c3f9892f07f2) (w 0x72e04a890108e6 0x3bac2de827107a9 0x1ddc75a87750d8e 0x72c4a1815f0ec2))) (q (q (w 0x1ebc5d94473812a 0x246452b81151316 0x232c11c8943078e 0x25448084410396) (w 0x1ebc23988ac8f5f 0xd7c083838888e7 0x308c48c88ad0f5f 0x250c44584731c5e)) (q (w 0x11040e588cb0472 0x24623f9c0951202 0x22b4530810716b2 0x111c56d8f2503ae) (w 0xd1c22081cb1196 0x250c4458abf082a 0x1fcc23980951202 0x11341ad8a4c88e7)))) (q (q (q (w 0xfd41c247f3888e 0x11cc49787fd86c2 0x11040e588cb0472 0x250c3d580951202) (w 0x72e2d0879c812b 0x1106208837907d1 0x372239c41717a9 0x1d543fc40dd8eaa)) (q (w 0x1fe63d387988f3b 0x1eac1388ae70eed 0x26b439580a9002a 0x218405480a30156) (w 0x208e5f684f09017 0x3400a880b1179 0x2edc411480b802e 0x20ae20888bc9047))) (q (q (w 0x221c42c8c0b0129 0x1c0436886d71cae 0x3b544a98dbd0d7a 0x20ac1de47018ec2) (w 0x544d683791016 0x15c00b800d00aa 0x218405580a90146 0x33fc1df8e469017)) (q (w 0x3c22415c861001a 0x3b741e388479cfe 0x210c415841d10ba 0x3400a87a310d2) (w 0x212e4058861002e 0x220a43dc54b09e1 0x176427848898a7a 0x3458d887e915b))))) (q (q (q (q (w 0x202c1b08017002a 0x232e783882b10ba 0x21447168a951105 0xff442e80591392) (w 0x239e02a80570766 0x239c1e389c91e11 0x212c43080171196 0x3c1c415885d06c2)) (q (w 0x13c2425c80b0eaa 0xfd442548cb8dbe 0x202c783882b10ba 0xf1c5a68f089097) (w 0x212c421841d1dba 0x3c1c415885d06c2 0x218400b800d002a 0x211c42e482b9016))) (q (q (w 0x202c00b83bf078e 0x1a9c4d8484790c2 0x39ac08884650416 0x21d41c58a5513ea) (w 0x1a6c34f8223110e 0x1241ab82c90582 0x220c029886f10f2 0x2abc3a480950e96)) (q (w 0xd841f18197032a 0x20ac3a2888f0eaa 0x15c42383b307fa 0x1a9e405886100aa) (w 0x8e4425c5c3110d 0x1a9c42a83850446 0x2182353c80b06c2 0x1eac51b48e7998e)))) (q (q (q (w 0x239c13589018e56 0x5c353885d1056 0x26ba473c29f001a 0x20ac39588e70f56) (w 0x2466633877491cf 0x1d2404a872b0f56 0x221c11188611056 0x20ac3988b970726)) (q (w 0x2174473885510c2 0x20ea353c8470d4e 0x1a9c1fb88479202 0x202c00b800d002a) (w 0x3400a88bd1056 0x4946ba46a7802e 0x190c7c180949017 0x190e33b86d11c06))) (q (q (w 0xd7c1c383f9108d 0x12a407b812510ba 0x1d0c04b85f50b6e 0x16402a89f90b26) (w 0x3400a86a70152 0x1e9c531482b802e 0x211e1fa83f910d2 0x277c4438c2b1075)) (q (w 0x7fc1e888551766 0x3400a80a90146 0x1a9c42e835f002e 0x15407b818717c6) (w 0x39bc278486180a6 0x10fc497c5d711cf 0x7fc3ad883b0bb2 0x3400a83f9108e))))))) (q (q (q (q (q (q (w 0x218405480a3002e 0x15407b8be3030e 0x239a0ffc85d00a6 0x20ec2ec85d70f4e) (w 0xfe442388690eb6 0x3400a81ff070e 0x1a9c42e835f002e 0x2de418684f083ff)) (q (w 0xc36051800d0bb2 0xc3476a86cf1195 0x2d6450d8854861b 0xc342eb8ed3110e) (w 0x295c1fc82231076 0x5c0068015070e 0x1a9c1af805700a6 0x7a421f8e38908f))) (q (q (w 0x211c07b8be3030e 0x5e44d6805300aa 0x2a405180ab0d4e 0x7fc44780970bc6) (w 0x7fe415888310ba 0x4945f183cd1179 0x5c006801503fe 0x2d4c5e5860083ff)) (q (w 0x174421fc05900aa 0x6345f181e901ee 0x14c02a8f07079a 0x5400681ff10fe) (w 0x174443f418d802e 0x5400681ff1057 0x45421f4861802e 0x63442e81e910c2)))) (q (q (q (w 0x5400681ff10fe 0x4b40c3443f802e 0x1540ff818d087e 0x4b6006801500a6) (w 0x297a0c3cb5b0d4d 0x18ac443418d87fa 0x3b5432386bd0da2 0x1e2c3c683a30e3a)) (q (w 0x5e44d6818d155a 0x118404a888f03c2 0x27e46da87470e86 0x1a9c05580a90146) (w 0x16402a85930bba 0x5c00680151056 0x1fe4421418d8b8e 0x283c555886903ff))) (q (q (w 0x1a9c00b800d002a 0x38ec42e443f87fa 0x2a400a81a5020e 0x4dc05485f3087e) (w 0x1a9c0c68883030e 0xff400b812d1e12 0x1fe63d38842887f 0x28d4415c40510fd)) (q (w 0x61c07b85c7087e 0x3c24353818d1106 0x5c0068015025a 0x30042f18198887f) (w 0x3400a8c1710fe 0x21862e386a7002e 0x220c465c4050d4d 0x38ec20b886891cf))))) (q (q (q (q (w 0x239c50a8a35034a 0xd9c421885d135a 0x28c5478da31d6e 0x1a9c2e380ab0152) (w 0x3400a888301ee 0x15dc41548e7802e 0x2184473843f0e5e 0x634441818701ee)) (q (w 0x3c2400680150b8e 0x6363538017025a 0x3c2221fc7a70eed 0x15de00b812d1196) (w 0x10fc2ec86c709e1 0x15dc50a824313f6 0x15de05180ab0152 0x223c415c1f313dd))) (q (q (w 0x4b4784818d0aee 0x42c6b34577802e 0x5ac01289bc90c3 0x103c0fb880502ce) (w 0x21bc43c8049100e 0x15de2bb8868900b 0x164c2ee81f30c01 0x1542bb88cb9106)) (q (w 0x5c0968f0900b2 0x3dc0c34577831a 0x3c2402c80551196 0x61e0c68017025a) (w 0x1da44478d2f141d 0x5c00680150ec6 0x354c278418d8d4e 0x30044d68a150ed6)))) (q (q (q (w 0x2a405185e31a5e 0x220c0c686a70156 0x1cd402a872b0b2e 0x61c2bb8dab00b2) (w 0x4b600b812d1e12 0x1c9c04a8651074d 0x3cbc37085891bce 0x1d6c4478d410bc6)) (q (w 0x15c399872b0e9e 0x21520c3c6a7026e 0x318472b8e970d2e 0x350432886e11116) (w 0x102c393871f074e 0x368c79785890812 0x128435381370bc6 0x17cc25f8f7e831b))) (q (q (w 0x1d04054879f1cae 0x4b444584bf8de6 0xc4315457787fa 0x7dc3fb48cb9812) (w 0x3a5401284308fef 0x10c64378049198a 0x21744438d7510d1 0xa452b88e78c5e)) (q (w 0x250e3538025004e 0x42c016802f11cd 0x10c4609894302d2 0x9f413f88550fee) (w 0x15fc2c685770c92 0x61c0c688430942 0x5c0068015025a 0xc6c2a287230a76)))))) (q (q (q (q (q (w 0x1c9c5478137074e 0x26fc037410b8d4e 0x7cc0b3816b004a 0x21e402487cf0f86) (w 0x10c618d86a710de 0x31ca25fc4bf0259 0x221c55a862b09fe 0x36bc2bd846108fa)) (q (w 0x1c8c29d88790092 0x11f42bd45778b8e 0x25413f85771f02 0x30430285c7097e) (w 0x7dc0b3816b004a 0x42c2f285810862 0x151454783a707fa 0x4dc2bf853b0e4e))) (q (q (w 0x61c0c688430942 0x5c0068015025a 0x190c42e410b8d4e 0x192423e83a706be) (w 0x5c00680151f02 0x2012218c6450d4e 0xda41b58367063e 0x1a9c25fc3a713c6)) (q (w 0x1b14298887a8aef 0x18142e38e810af6 0x279426481f70182 0x9f442a89430d3a) (w 0x11f42bb831b0c9e 0x128402c805310f2 0x268c21885890bca 0x16a42d3818d0216)))) (q (q (q (w 0x1a9c09b812d0afe 0x1e7a2bbc0171e12 0x132477187990e0e 0xc0a2c0c05900a6) (w 0x1604230862b0d7a 0x30430285c70d3e 0x21e418d89e503ee 0x215430483fd0942)) (q (w 0x182442a8943097e 0x10c42bb88871bba 0x634421886f10f2 0x17942ee89a3030e) (w 0x16a42d3810b0b12 0x3c2409b812d0afe 0x5c00680150d4e 0x1d04379879e897f))) (q (q (w 0x210c1fe84bf1116 0x16242ee8187031a 0x15fc2d485a70216 0x1a9c7848137025a) (w 0x12fe00b800d002a 0x1a9c437887916c9 0x222c34b8f0c8aef 0x1a9c02c80570502)) (q (w 0x125440b82828b03 0x21a42e3843e8c87 0x304c0fb80c10c0a 0x160432184311286) (w 0xda41b5857710aa 0x12fc54783a90e4a 0x61c0c688430942 0x42c2c485e51346))))) (q (q (q (q (w 0x4b42bf85a90b4e 0x543538f09026e 0x3182085c017001a 0x2a3c1d3831b04fa) (w 0x42c2f54187826e 0x5c3538f09026e 0x42c07b8b5a8217 0x42e35380171e12)) (q (w 0x63600b81f31e11 0x20ec36983511775 0x14b44df8c1d055e 0x3e40b58d010962) (w 0x2e7459580691aa2 0x11842458d7510aa 0x3c24437887916ea 0x5400b88750d4e))) (q (q (w 0xc6e051800d0126 0x252218c3570581 0xb241fe86951e82 0x21541e583570886) (w 0xc6c07b8b2902da 0x15c029886f10f2 0x4b42ce8875031a 0x3c24271810b1106)) (q (w 0xaba18dc0170d4e 0x1a44e88af10626 0x28c0fe831a8627 0x1204443431b8152) (w 0x543458685097f 0x5418d88bc8aef 0xc6e2eb8017001a 0x21542c0c06917f9)))) (q (q (q (w 0x25411185770796 0x1cc43a38399072a 0x15bc30085dd0b36 0x152402c80550b8e) (w 0x220c096859d10ea 0x5c3538f090216 0x221c5b78c088bcb 0x1d1c04a85810902)) (q (w 0x88c35380150e56 0x295425f45eb8aee 0x88c35380150b02 0x373c2fa44bf8aee) (w 0x1542f585778b36 0x21d42a480a900b2 0x42c441812d0b3a 0x17ae2f280171e12))) (q (q (w 0x2a402c80550aed 0x2ca442a45778a92 0xe641c980f70796 0x17942f585770e62) (w 0x21d40c680171e12 0x42c441812d0b3a 0x3400a88bd0636 0x1d0c2cd431b802e)) (q (w 0x1de43958f268aef 0x2a402c80550606 0x297c3d584328607 0x166c4d687750e86) (w 0x13c42ee8e7f0eba 0x175c2ec8601034a 0x16402a83030b8e 0xe7405580a90146)))))))) (q (q (q (q (q (q (w 0x1a9c00b8f09002a 0x69608588830a92 0x122c11f8bfb15b1 0x1b4442c84f1110e) (w 0x69436b86c70daa 0x16740c686a7001a 0x21740858883025a 0x153c2ed41a58636)) (q (w 0x1d8475a87770607 0x28841e5843c8637 0x14c1fe8afd10aa 0x208c3b086a700ae) (w 0x3ad418d8aa3012a 0xdcc02a877710ee 0x18042ee87ab0ec2 0x16ac0c6810b1106))) (q (q (w 0xc6e0d28869025a 0x171c219c7ab0eed 0xc6e43487610636 0x210c2f2c199087d) (w 0x17ae00b800d002a 0x9f442a869f1411 0x1e5439e8f388c87 0x1d0c3d38bc50b36)) (q (w 0x15400a88430332 0x220c02c8017001a 0x43427a8aee8c93 0x157c2ae8729012a) (w 0x1ce429d872f1bce 0x3f402b88790092 0x2a8c3218094821b 0x1d5468386e1021a)))) (q (q (q (w 0x149c32485e1114a 0x15430086050bba 0x43643488830d4e 0x1542cd872b0865) (w 0x193404a464380b2 0x14ec3978de70e52 0x1b842ee86430e72 0x22943aa8d0702f2)) (q (w 0x283c08685c70bd6 0x42c44180570636 0x21a409685ab031a 0x3c2435381a510fe) (w 0x43600b800d002a 0x177430085c70bc9 0x3400a88430c92 0x195218dc869002e))) (q (q (w 0x19dc78187850742 0x118455184c9012a 0x149c060853b0e46 0x1543028eab0aca) (w 0x164029886f10f2 0x17442ee810f0d4e 0x295c013831b1962 0x21740878b6302ce)) (q (w 0x69443f85ab021a 0x4b40068015031a 0x220c35380171e12 0x31bc784410d8216) (w 0x63600b810d0e4e 0x332c4d886e50f11 0x181429685291826 0x3400a8d4703e6))))) (q (q (q (q (w 0x21bc43c8049002e 0x1a9c1b583690e42 0x118425f8398834b 0x4140d285c716ea) (w 0x21741ae8f0901ee 0x1784353810d06be 0x1d1c04a80170bce 0x177402a85490b36)) (q (w 0x28542ce887500b2 0x28c05580a9031a 0x6960858883025a 0x1943c486e91825) (w 0x59c0b6839f00be 0x1c8400b800d002a 0x7cc353836b06d2 0x21d43a38095034a))) (q (q (w 0x28542a4859d0b36 0x1542ee85e7031a 0x5c784812d00b2 0x2ac086810b1106) (w 0x28520c6c0a90146 0xa443a85610b3a 0x2a4051816900be 0x1fdc60981050156)) (q (w 0x3a643c5840b073e 0x4b40068015031a 0x42c44180171e12 0xdac1b487270e42) (w 0x373a0c6c6a7021a 0x17740f986010b8e 0x1542d585490b36 0x1d0c784812d00b2)))) (q (q (q (w 0x634421810b1106 0x63600b800d002a 0x6342ce8c6f10fd 0x220c3938f09025a) (w 0x5c00680150216 0x3b6c726410b821a 0x10fc3d389fb0bb2 0x34bc421843f0bae)) (q (w 0x28141ca87371bbe 0x4b42cf88830d4e 0x5c0858125079a 0x5445e800d002a) (w 0x3562086c017001a 0x211c0d585e31956 0xfe41fa883b135a 0x5405580a90146))) (q (q (w 0x167c4418017001a 0x43442e812d0216 0x3b4c24540a39e0e 0xc3427185d715b2) (w 0x3ad449740ab801a 0x210c3ad87a70eee 0x540558a0f1a5e 0x2ae3538017001a)) (q (w 0x277c42a83d10861 0x15c02980ab10b2 0x42c2cf88830b46 0x88c07b8f07025a) (w 0xd7c0518387070a 0x28e353810d10ba 0xab415780bf00d9 0x1243e389bd04ea)))))) (q (q (w 0xaba055c6a710de 0x166a086c2ad017e 0x61439881e9184a 0x14ec42e83cd072a) (w 0x28a42ae80f7022a 0x14c02a8baf1106 0x21fc2e8810b00b2 0x5c00a800d0146)) (w 0x5c00a800d117a 0x31b 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(5,1338767792904755849467804898082820),(9,128657491853445),(13,128657491853459),(14,128657491853475),(15,729666712316706840),(28,1026937276964839561),(31,125358554259597),(40,57181517660167),(51,1582208708279871308746537518120969),(53,9740061028098951421956),(54,9740205143287027277828),(55,9740205152083120300036),(56,70124818809616195195641989),(64,756688309946753156),(65,109961968525449),(66,900812294115631236),(74,1884262),(75,17047224473),(77,46733808017427),(80,14942214005766452543494),(81,14295294080),(85,8052450887895048036775631784132612),(87,74355837817346209709605008),(88,247725469846380563),(89,95668115996806),(97,70375052812305),(99,38689463564789173299912721),(103,102261359853621),(106,9445858996503520780503),(110,174245674696746135374676017301061806235654),(112,9482756973953895563305),(114,382838407610703891),(119,1053939631060721826),(125,32988905807891),(126,50583239335955),(133,10201653376),(134,468396903785332753),(139,30528513243082823951482886),(150,14496620672),(158,129207985799332),(159,84023517550922875531362322),(160,10256777044239291965458),(161,959369535638675603),(171,819742003801809042),(172,963857191877664914),(173,963870386419859607),(174,828761848245592211),(184,40878142403238242073785433044885626933),(185,255041945107385829372832587782),(186,71335072925416768129892485),(187,454896551270391828),(188,576530577600503863),(190,977373488116531337),(195,1764747920343815086853295607848976),(198,9060745284),(199,65288783422205408773832849),(201,1416203499172562525479739253175419459384426500),(204,16845357141),(206,1053962173800874068),(208,120409074008211),(209,105015843971218),(212,70126147105811483663212678),(213,70375052910613),(217,959372835650158745),(219,174239527402671028502754556862897561255942),(225,4722938474110872985631),(227,391843406231576596),(228,4722938474110872969243),(229,64987179224166896868991112),(238,8523220020303370723478),(240,17047478427),(245,30238650343444),(246,1067472972682985556),(250,828761848849571973),(255,5071211534514750300679433714958462),(258,9445602261634255102097),(267,65289927187904619238072468),(269,21269514077669317495403102012050554884),(272,571997517122971441599870042246),(285,3837377684775725506565),(289,120411020501140),(308,1026919682631073957),(312,1126006022265561242),(316,21269676386470398442244869155039944710),(321,10847144907794660253730),(322,96218073251992),(328,628942456698644021242087284862),(330,3837386691973973581859),(331,819750800968704162),(332,1035923583082487970),(333,1035927981732987047),(334,1035927981531652258),(336,9224353924389826543762),(338,75868581511854835132178579),(347,959366236768223379),(349,270245117720600596),(351,69218973125754596474650758),(364,499958389288804420),(365,2150098839976533167854894152990724),(369,1058448728581841060),(370,69824827342907),(371,1144013822497071230),(374,486445391383273517),(375,128655344099495),(377,1062975421309165769),(385,995413729377673420),(386,117110874611861),(393,17281708413190526589696146536373886992),(396,38690312250134999664574511),(400,70125372288515545213903001),(403,1076457628526428294),(404,100067035119783),(406,633896635371543598595803840685),(414,77380624437264138659766417),(416,97318390186118),(421,76775238983076559075819646),(423,77378373727311667429376134),(425,6789226047682825085001),(426,70125113998062017867710609),(469,5839167508),(470,8449473576405178679442),(473,855785096552431766),(477,3984965149813551693844),(489,116558433640501),(492,1031441425541939272),(494,8523251547150365360297),(495,815249400096039045),(498,38387896044061079367925786),(499,104466155389082),(502,5704687661),(504,70377267748926),(514,47834460512281),(518,8449428540408032542774),(529,9076640358562769789097),(531,1148520721666203798),(537,16779018433),(542,5071189251291811713448174310301868),(543,140204511559873),(544,1126006022265561258),(551,89070240825411),(556,887298196832829572),(557,109412279795844),(558,950348591616016516),(559,1022406185653944452),(568,11953868503918762827780),(569,9445881513952169959611),(570,11953940565911115702281),(571,8634058128326315778182),(576,1031423831544315944),(579,1026937276964864197),(580,74356870848525686887620742),(581,1026932878649892996),(582,1026937276964839556),(585,179226167279687),(586,179227241021511),(587,179227241136199),(589,14362935495),(590,15436677319),(591,15436792007),(596,990910129816936596),(601,140203236565206),(602,314468205850267247214774861862),(605,74357535088955371766227094),(606,119311374540937),(609,102261628313658),(622,14942340130748496445506),(623,463904850170945558),(624,923326993851793540),(627,70377267650622),(628,7822288782598394282130),(629,986377388634980484),(630,1058434982672908420),(632,128657491853447),(635,70375053041696),(636,4021867639112643133484),(643,454892702174224403),(647,74357018553099709329178777),(650,3984951623619828949028),(655,74355727132375418844422291),(656,1031441426146427043),(657,31435871780660140518457367),(658,824258248618221716),(663,1513254010118275088),(665,1108014716520554662),(668,114912656949392),(675,14647120165776485146642),(682,981902380739747986),(684,3837377677628765667349),(685,17282012698856415025064069088579469316),(689,445906946349367316),(691,1053968221718880453),(694,3800484190580187258921),(699,9408839394920742043798),(702,8449599696438547783828),(704,31435871668052554829561881),(706,14794640053176776130566),(713,999917878962077846),(716,1144019321196298385),(722,864790645600198802),(727,50033483800596),(728,609137228499441555666606841879),(729,1062970472634286228),(730,2213811968422308904977),(737,15369511076),(740,17114636508),(756,2576128491667288936085706539925510),(757,990898029954318421),(758,12913288357382577635358),(760,633902378359455550247449788550),(761,122610177982622),(762,139652943790238),(763,139652205379637),(764,67103352950386161659338793),(778,14499618279578013556770),(785,126459139874987),(787,8560158544446459527332),(788,9445858992655095726280),(794,75566940555438365129195685),(796,1031423832416919705),(817,117661972979867),(823,1071984270166769830),(825,8781690628810659405990),(829,463926292661215268),(830,495452590638030889),(836,3726571092053426774024),(851,1105974),(856,1067479570826682530),(857,70126146975193350909665413),(858,131403183644839),(859,102266796236867),(868,105565264355481),(878,1067479020399493293),(883,130306960695340),(885,1648378493627318318),(886,38085258972452033805811718),(892,9408897950512460669094),(893,9408879927316784357544),(894,1144045712696983726),(896,120958829518889),(900,105564458917940),(950,16845545598),(951,1058473469740974251),(959,609133602681357536389220491319),(969,77078282238853341443973270),(973,1153061708313116862),(974,174245674696741183312139846923715239649286),(982,10219793473103403728900),(983,30240126828569),(984,14499438098204019703812),(985,105014166225040),(986,959367887847719045),(987,138001058799780),(988,954862638147510356),(989,14794766178158820032578),(990,14610172612439680614406),(991,15089733908562725355524),(992,15089787958356128956422),(995,3252489),(996,316940458487035140954776567812),(997,3219725),(999,14351918195407746891782),(1000,14462598659850004201478),(1001,14757800630218742456338),(1002,193137688850243785514731831302),(1003,8560081976655523119113),(1004,3763523139640452431888),(1005,41543060649655669471742343861064843398),(1006,3219733),(1008,3252503),(1010,3350807),(1011,3219739),(1012,77378373727311667160940678),(1013,3252517),(1014,77378373740818617752297606),(1015,564567156804174040833103331528),(1017,9445602263284059472006),(1018,3219755),(1019,576512431027830801),(1020,9482495737685032861822),(1022,3959857188),(1023,1472704019272400912),(1024,3219773),(1027,311984466277949301900057903110),(1028,89070240825351),(1029,8449568158594624725145),(1030,3219781),(1031,3252549),(1033,3252551),(1034,3285319),(1037,633902378359527612239668691078),(1038,33551602663466231138893870),(1039,14610298737421724516418),(1040,65965048824849939653355528919397318662),(1042,15053020595190753755202),(1044,118478198724492468508950544),(1045,576530577466515481),(1046,76775276016193889142734995),(1047,14499618272979467206722),(1048,89070240825423),(1049,3837377660033761067016),(1050,900808995714924616),(1053,774708206148550700),(1054,756693807639068712),(1057,1144003375592931454),(1060,1026909785281298532),(1061,106113879040100),(1062,963859390498111574),(1072,454892702778204165),(1073,250093812170447533423001124868),(1074,50583374045237),(1078,810737003167514676),(1080,126456052408487),(1083,17181802683),(1087,954852191243370580),(1088,529870376669163829950157144080),(1092,117656804565075),(1103,122060489269402),(1106,69822948237350),(1110,1053963823471042695),(1118,105563989098628),(1121,1031427131153162388),(1125,3984965150914137309189),(1132,819744202422255670),(1135,1582206226354241226135316910358532),(1145,1126002723126517919),(1148,7932955736791659724953),(1152,16577470637),(1157,140752253878316),(1160,100617461899412),(1164,1153058950473359396),(1168,55528894382125),(1171,125909249466537),(1178,8043699256027015127211),(1181,7933059328928938008729),(1188,66498779121444518171295876),(1189,15906676780),(1190,32439284260889),(1191,619040748924423076706566578330),(1193,17181671611),(1195,6678482553739794333720),(1197,46732801245204),(1199,990909029164671124),(1203,38689020811405656854831124),(1210,15839494337),(1212,46732801245209),(1214,574457377200226675858805620761),(1216,14647012065089696333830),(1218,3984965149811403989012),(1229,1031445275377049801),(1231,70374113517600),(1232,423386197889835030),(1233,391858252256043033),(1234,65289927187904617560309896),(1236,8523224525002375504008),(1237,70730720768154582065520845),(1239,17181917413),(1240,2150158270771006118228631549427716),(1242,250081721620853184141132595235),(1243,32989040254996),(1244,9408947483511157735574),(1245,55529028624429),(1246,14647012050793696116740),(1247,1582191373794258791636246970105860),(1248,125236872338649382154235876181535344427014),(1249,1053968771944571045),(1250,1026915284316102803),(1251,77379960349964539169898641),(1253,3984965149814423920681),(1254,70375053066257),(1255,16949563708186773108130061673681698820),(1256,328789163828871193),(1257,1026926275069526054),(1258,8560118005452541993105),(1259,1044961022799421613),(1260,1130522268021588116),(1261,63475173286815285688565907),(1262,454896551270432813),(1264,959366237774971033),(1265,4058752127205888016406),(1266,193140408490553001469529890820),(1267,9445602264932320272537),(1268,9076798002144061595846),(1269,4058752127208773836841),(1270,16846200958),(1271,576530577466515488),(1272,100065961246871),(1273,1108009767241474226),(1275,117110337872019),(1276,9076770979996407218326),(1277,17114693825),(1278,972894631594459205),(1279,8523359633541422145688),(1280,2150158270771006118235229424582662),(1283,1108014715043725475),(1284,1071984268623225001),(1285,101716973527080),(1286,8560262138234951311496),(1287,837758600931737658),(1288,7859114700806403817619),(1289,567045152502920110435027959940),(1291,101716168220724),(1292,1062970470486540436),(1294,7822320263809481760790),(1295,11879653420),(1297,106115020038291),(1298,101167217713299),(1300,5704810516),(1301,69823399088026170202333318),(1302,887266306096152584),(1303,100617462063273),(1304,47834460618772),(1305,574473094970082794893887996036),(1306,990912329042010260),(1307,17181917357),(1308,125906430894243),(1309,101167217844387),(1310,4706083584322330994628697533776004),(1311,869292046204256390),(1313,959367887847833753),(1314,74355727132375418508853392),(1315,105015240040582),(1316,8412616112100734443564),(1317,74357461333478982599090322),(1318,869299743993495686),(1319,172883715272957969996556406539832568889348),(1320,574469467638996418572978274436),(1321,77380661420819881116754054),(1322,56631627382820),(1323,30240126828564),(1324,9076626847213192241302),(1325,8560320698775009566884),(1326,1153027619828400287),(1327,135802438246554),(1328,7010605022307299836054),(1329,140752252780588),(1330,8523368657784919367830),(1331,1148544912062947462),(1333,9445858993204985897165),(1334,129208120172745),(1336,125909249368228),(1337,101167217877155),(1338,127008962355369),(1339,99517413482644),(1340,1062977070912282820),(1341,574473094970082794893888233608),(1342,75564763609927145485369478),(1343,8560118008751278309512),(1344,8707705475438841536675),(1347,9076667381809868628118),(1348,8560118009301034098824),(1349,1148524020670529670),(1350,17181925502),(1351,391847256133091353),(1352,17181802693),(1353,7932942225442283397164),(1354,576530579479781438),(1355,1144019862696714295),(1356,15906373732),(1357,114907555790880),(1358,38689463573800221181001745),(1359,1067470223769706644),(1360,1062977070777671843),(1361,8523395679382683590806),(1362,64986773391292577327947926),(1363,8707908163813708046537),(1364,70124745022643749386526856),(1365,69822948237334),(1366,576530577600528435),(1367,4685752250888431747114),(1368,468414498119122961),(1369,51682885672982),(1371,70126220906306276448059542),(1372,986394433817075871),(1373,1744450650320982405170890815881220),(1374,9445795861984151109657),(1375,106114751643782),(1376,9224371956933029175443),(1377,8560248627436069265541),(1378,8449581680390569140357),(1379,129208187396292),(1380,97318121750662),(1381,990912329042010308),(1382,100617462030484),(1383,69822587350213885338714246),(1384,1108014716520554694),(1385,1153052362263036112),(1386,8560320698775009304709),(1387,1040457422299799716),(1388,120410819035284),(1389,797232802361991302),(1390,1004400035360940166),(1391,972888033719558289),(1392,102816686710948),(1393,869297544567750809),(1395,121506639339666),(1397,17181597867),(1398,382838957232390169),(1400,3800358072196287201288),(1401,454914145604149284),(1402,7010605019007892512914),(1403,3800484172986323378212),(1404,3691397127),(1405,9371909829037633249303),(1406,463904850171019305),(1407,1040457422434017446),(1408,7932928714643804045465),(1409,9445881521099197046974),(1410,270248416792387625),(1411,32439150157865),(1412,8560320698774203957381),(1413,328785314464317460),(1414,414377898989232148),(1415,9261256435132012273865),(1416,32439284391977),(1417,60480052568134),(1418,9445795929614049476777),(1419,9445795942808658911401),(1420,5704925204),(1421,46733271146546),(1422,46733204037682),(1423,5704736821),(1424,55529297059885),(1425,6678527593585029709868),(1426,1062976521021759652),(1427,7932955738440927092889),(1428,328785314934104084),(1429,40134926082068),(1430,30240126902292),(1431,454914145604149268),(1432,454911396825079828),(1433,3837377677627759034388),(1434,55531042054164),(1435,55531042054197),(1436,7969961829224420925593),(1437,968375087236694163),(1438,129757876101284),(1439,46734143463449),(1440,1031423832416952468),(1441,1031430429688086697),(1442,1130529413504868521),(1443,17249058942),(1444,32989308690468),(1445,125909249663177),(1447,3959857172),(1448,17181581517),(1449,50583374045204),(1450,9371909829040116768788),(1451,414377898519330836),(1452,454893802491289620),(1453,47832447000596),(1454,1582191373794443236556237485244420),(1455,67626139820052),(1456,1026932878649893029),(1460,468414498118901777),(1461,986391134744920196),(1462,30240126844950),(1464,102816485113893),(1465,869294245227561108),(1467,50583239622709),(1469,9445602264933327020201),(1470,212949262803023434589264822288),(1471,140754267373773),(1472,9408965504506401276067),(1473,1148545463832297670),(1474,70125113957525223174881433),(1476,70125113957525223174881425),(1477,905324691513983121),(1478,131403183644834),(1479,9224389968582155886770),(1480,38387896264766051968630826),(1481,9445804952208547651729),(1482,9076798002144061571095),(1483,1031430429822329001),(1484,1148522920622030982),(1485,472948712347018595385354674312),(1487,486444290798067748),(1488,270246217769132073),(1489,1026913077574344741),(1490,9076640358562769715350),(1491,869299743725060230),(1492,8560284664479895593158),(1493,9076793500193768792262),(1494,10256772556582583205911),(1495,50583374045252),(1496,8560262142083443769353),(1497,454896551404675113),(1498,70377267748896),(1499,995415926924337330),(1500,463904850171043881),(1502,1026915276597567525),(1503,38689463573798571913543697),(1504,4381532852081638356041055729049655),(1505,128657693253824),(1506,77077212341178725563400278),(1507,1044961020786090153),(1508,2251609940124593096610591969361926),(1510,4501284809600976396314),(1511,9408902454662783312048),(1512,1040432681274597526),(1513,470473738778327091771545469074),(1515,9224480046622017118371),(1516,1044961020786155693),(1517,414377898519330841),(1518,1153052361323290800),(1519,8412471985915394564120),(1520,40878466961410817460922843514377035831),(1522,995408229403304106),(1523,9445881518899032973502),(1524,1148542164492017842),(1525,7932955736791659724959),(1528,9076766462650938220691),(1529,486445941139071012),(1530,8449410519962276364451),(1531,3837377677628564643910),(1532,9408965512754617630815),(1535,1744450644276205706123557501714436),(1536,423386199433338905),(1537,8781695141208057897161),(1538,495453140528439334),(1540,59380540940324),(1541,486445391383207977),(1542,9076856556085707235506),(1543,67103352950441143751065734),(1544,815242252061605928),(1546,140203505017002),(1548,1108012516020543651),(1549,3837170490052855488520),(1551,414377899861417989),(1552,1582191373794258791633498526580740),(1553,77378373740823016268570758),(1555,2251600032976984778332598683672619),(1556,1053962173263855674),(1557,140203102052525),(1558,138002400739352),(1559,2576059158259343650326785458044932),(1560,5839167541),(1561,1053962173263740972),(1562,128657491853504),(1563,60480119693379),(1564,1035953271506239524),(1566,900825484294955033),(1567,1053962173263806516),(1568,140752253780020),(1570,130307833151588),(1571,15906586668),(1572,3984766960640668762129),(1573,3800295016303744548899),(1574,12961311734124079252163651856108781572),(1575,22541666254865),(1576,314468810017930061360973086726),(1577,17181671533),(1578,17181671597),(1580,15906586816),(1581,4645231413423842996449994754637958),(1582,55531042127949),(1583,463926291654434857),(1584,3763460089245669244944),(1585,314468810017952583208743059462),(1586,17248010319),(1587,130299040931876),(1588,8412679162495584509989),(1589,576530577130766395),(1590,74357424232831849524830355),(1591,5704925209),(1592,1053963823134998552),(1593,262469585527588075253608267780),(1594,1053962173263822902),(1595,262470492148165809933201719312),(1596,486445391383273513),(1597,3837125451857222836232),(1598,5839167513),(1599,8449451060056510636072),(1600,609123930057148783290159931400),(1602,70124486763723117422739619),(1603,60755311621173496046141574),(1604,584378428267149782079415623825),(1605,1062976521022054601),(1606,576530575251464215),(1607,6107602964),(1608,9445602261084834889862),(1609,1053962173263708200),(1610,60755311661705892692476038),(1611,454903697558937605),(1612,70377267486751),(1613,1153058959399805141),(1614,70377268002895),(1615,576530579479339039),(1616,8590581792),(1617,69825095966746),(1618,4722938472459994865684),(1619,137454323204269),(1620,17248551038),(1621,2105470),(1622,5704802324),(1623,576511335006248992),(1625,75566940325728392431321220),(1626,9445858991004687310980),(1627,7084364968207005712532),(1628,77380660758732454326886425),(1629,106115154485396),(1630,468430990793293859),(1631,3732416506929425325266455986593936),(1632,3837251552646923583513),(1633,468400752277372933),(1634,34636696854548),(1635,106115154485412),(1636,486445941138989091),(1637,118479416146543790589607942),(1638,1112484776747786402),(1639,21103644626023769412527744235839275014),(1640,138002400968756),(1641,15905620012),(1642,140754267447516),(1643,130304208306228),(1644,17181671629),(1645,16845996224),(1646,1062975421308764229),(1647,46732801359908),(1648,140752253550616),(1649,17181671643),(1650,3837377657284981891077),(1651,1108009767241474229),(1652,1062975419295498403),(1653,98531291685284252786163750),(1655,3837170491702391414819),(1656,8117522257819062173824),(1657,120959232442408),(1658,609131486396797645078865272894),(1659,564532698138107373520033136656),(1660,1062976521022021796),(1661,12214222855),(1662,6174711875),(1663,99517815881782),(1665,653663775470538107444107870224),(1666,1819481190579929104),(1667,576530578674245687),(1669,12961311729172319095035640455412973574),(1670,3837377677625946963973),(1671,1071983718397567139),(1672,257510570782376071020819980296),(1673,116558433525781),(1674,3800358068347996520473),(1675,486447590608248900),(1676,33551602663466231138893873),(1677,499956736397221924),(1678,609129974833834379752808161348),(1679,70374918447127),(1680,481942341511651369),(1681,125357748199527),(1682,127008962420909),(1683,106115154485269),(1684,69825095966779),(1685,9224480046622621212819),(1686,119686534117683002794442758),(1687,576530577130741815),(1688,549500184615862322),(1689,8523368657784315240595),(1690,69217681669002059599462444),(1691,1031425481885515820),(1692,1044961019779457187),(1693,3984965149814021595204),(1694,609136625549358428175966994597),(1695,7896021708000048857174),(1696,576530579479969879),(1697,8707894644217054699668),(1698,837769590276005924),(1699,14499438109751106387972),(1700,887309743919513732),(1701,1053962173263970376),(1702,207996898847158477818741964804),(1703,9076622342513851834518),(1704,22542136057861),(1706,71939609568164878675763374),(1707,633900866390546823362899493064),(1708,17181401261),(1709,100066363891861),(1710,4990007617582793221878388376150036),(1711,4685950428514630565959),(1712,954853840913604754),(1713,842274297536159913),(1714,128654404575399),(1716,212947450041573385342862540804),(1717,2109625640120602663034315274764292),(1718,9445881521099733590183),(1719,14290539729910203940206604704790134788),(1720,9445858994303288934424),(1721,7859258841836089974932),(1723,102816686710932),(1724,140752858087550),(1725,990910679572963476),(1726,118779397026608461018873860),(1727,619044376439724661944037318790),(1728,8671001134076987064454),(1729,6863004039872313966650),(1730,17181769957),(1731,1677901844),(1732,17181802589),(1733,534850550051423522048869318800),(1734,7859150744447635071034),(1735,17181802707),(1736,140751784067130),(1737,576530577466515536),(1738,1148547113099608242),(1739,17181663445),(1740,71335183677961896250147016),(1742,109407715909654),(1743,4161200135),(1744,40135731519513),(1745,572004985593061401),(1746,959382182840967301),(1747,576530578674532443),(1748,71335146784458353721622662),(1749,16846094462),(1750,16779149505),(1751,4058752127208035762198),(1752,1153061708313092311),(1753,2576170576490284032236265043787782),(1754,990910679707459780),(1755,51682885673030),(1756,828761849185280169),(1757,609131789255712101706524459157),(1759,57430765657765662059315344),(1760,8560118005452541960325),(1761,121501739794452),(1762,3984965149811873849380),(1763,129208119943341),(1764,1112507869512106132),(1765,98966986490005),(1766,1040457422299799725),(1767,2089180),(1768,118779396995073917778444292),(1769,119988322720105807885680644),(1770,118780098020886115820675078),(1771,1764780107087473812536668566265862),(1772,628947896938628284862258462870),(1773,391851654649405465),(1774,17115859162239356116218811026260541449),(1775,99517815881786),(1776,3800421132487614578713),(1777,4990007617582793537179848369430674),(1778,32989040255012),(1780,17181745316),(1781,4058752127206357917737),(1783,815249400431583365),(1784,1148524020200898694),(1785,70375052550153),(1786,1153061709118496927),(1788,17181802715),(1789,5071174397523493800188528098189446),(1790,17181917419),(1791,70125113957525223174865049),(1792,16846200961),(1793,15504023748),(1794,3837377668281373466660),(1795,4026966035),(1796,572011034249224245),(1797,17114652862),(1798,454910297112125460),(1800,5071211538142560840257239671783586),(1801,864790646271262852),(1802,46733271162933),(1803,70126220757662196756037765),(1804,8523220017553987543176),(1805,572013781484757033),(1806,5704745013),(1807,14315051745353585434628),(1808,2150185509078721673959301611405318),(1809,50583239565348),(1810,576530579479576607),(1811,7951021515669407993167168699236358),(1812,70377267748944),(1813,1148555360443310255),(1814,968391031162069145),(1815,9445602263284059660464),(1816,9076667381809868628134),(1817,139652943732894),(1818,5172633493307874108342654270357656),(1819,1067478470241067140),(1821,104466155479194),(1822,15772393684),(1823,9371761233896812986494),(1825,75566387153117803982545065),(1826,534847829968333896031388483717),(1828,68916741670855888258367620),(1829,7785341243557791547526),(1831,7896030720696392024215),(1832,77380624446287282980651182),(1833,9445809455258419200176),(1834,9076626847213796245663),(1835,130857454854279),(1836,468414497984487432),(1837,70375053008913),(1838,999917328065290387),(1839,36876296268389996135145517),(1840,55531042054169),(1842,1040457421293019305),(1843,1148545463832297638),(1844,140754267496677),(1845,486445391383437348),(1846,1144042962843959422),(1847,140754267496621),(1848,8449581680390569533588),(1849,1058448728716058778),(1850,824258248953725061),(1851,9482617362365447077929),(1852,1126029654919626820),(1854,14765531309),(1855,3959857177),(1857,14362337347),(1858,38552236802006370351273841550741864580),(1859,74356059205296692592320662),(1860,12064494896574430781444),(1861,119988322805682997972582406),(1862,15571132609),(1863,1153058958191542326),(1864,129208187396260),(1865,990891433756827685),(1866,34636696854536),(1867,22541666271249),(1868,576530579479838767),(1869,8117526766917120196756),(1870,17181794524),(1871,3984965149813551734804),(1872,8449599694786998206597),(1874,116004651442196),(1875,619044377214654560520776073350),(1876,3837377677625947004933),(1878,3984965149811403948052),(1879,1053963823135244342),(1880,8449437547608159756421),(1881,7859128216003466666008),(1882,17181917389),(1884,743153319124181090),(1885,54429986775078),(1886,1026937274548166740),(1887,1026919682362122292),(1888,1130529415317094613),(1889,106115020169379),(1890,30239120105491),(1891,887299847174111366),(1892,8707894648615906992292),(1893,1026915284315185189),(1894,60755311598652198971572358),(1896,819750800968704165),(1898,15839494331),(1899,9076667383459068944550),(1900,77380661420849021799080155),(1903,3837377671030823256069),(1904,1153052362061488329),(1906,32988905898009),(1907,69822255308815611099938950),(1908,127008962683081),(1910,140204511633601),(1911,1053968221517553861),(1912,579421832369809290518511001762),(1913,125357748199465),(1914,1053962173935091798),(1915,9224480046622352752787),(1916,9371999953267587645566),(1917,1144042963045359742),(1918,1067461420562292772),(1919,576530575251578911),(1920,69823841895464978548695174),(1921,2089281327771814240621441486815236),(1922,105565599014965),(1923,1572999),(1925,1148524020201087110),(1927,7416487432919978786868),(1928,4685752250888431706147),(1929,905319193217540233),(1931,619044377030187124733630783666),(1932,17282012691426659095524608977703845892),(1933,1031423832416747653),(1934,1053967671761666148),(1935,4381532844222661455497714086346886),(1936,1053962173263577112),(1937,463903200232415267),(1938,869290396399902854),(1940,8707894651364685750405),(1941,9445795942808658911377),(1942,8523251546599669833878),(1943,69824827408406),(1944,8560226109437932511365),(1945,1108014716453273778),(1946,463922444504735766),(1947,2596462902913540968263733874360386),(1948,9445859000902104072370),(1949,16779018413),(1950,9445881521097653518526),(1951,9445881521099733713074),(1953,70125372288515545213771921),(1954,69824827531334),(1955,9774951978612027426485860510397357251030140633092),(1956,15906586724),(1957,102266795630643),(1958,125356808290357),(1959,125909249368197),(1960,7822234731705210650708),(1961,574461911225466064828697288838),(1962,69824827531286),(1963,864790645130338453),(1964,9445795925764081000593),(1965,125909249630372),(1966,1067481769178464308),(1967,17114808493),(1968,6308945927),(1970,7895981152508288794646),(1971,16779092188),(1972,38689463573800221180985361),(1973,609136625549232322988488450217),(1974,576512435524575305),(1975,9076856554436439793842),(1976,269896318663066720822047588356),(1977,8634071639125398978600),(1978,463924643527991334),(1979,1144009973669503110),(1980,9076653869361651818659),(1981,963858841145106578),(1982,69823915650907828718575762),(1984,8486529183691675041897),(1986,8449559144797226287238),(1987,1026926279700840485),(1988,174245675589251391538657229917014164897798),(1989,252568180981081323446043262992),(1990,16949563708187679802494784191038799876),(1991,9445804950007443751057),(1992,864790644190036005),(1993,8670951602178539995282),(1994,864790646271131780),(1995,17181745353),(1996,148380393990240405582996430886693528190980),(1997,70124486700650727842684965),(1998,9076770979995400216723),(1999,69822882502617717389164697)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2481343 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14ec29e85771105 0x35da0d2c05900aa 0xc36783810b079a 0x26c43f18275027d) (w 0x21bc43c80490f76 0x2b9c380431b8d4e 0xc6c3518761129e 0x221c571848104c2)) (q (w 0x21d459a846308d2 0x220c39385410b42 0x3dc6478b530abe 0x57c09680a9061a) (w 0x28c43f85d10216 0x3400a8f07031a 0x1fe422340a9802e 0xfdc1f083fd0806))) (q (q (w 0x98418d885905aa 0x118c23488870902 0x15042d08875166a 0x2d4c2af8b5f1106) (w 0xe4c07b817b191e 0x2a45078367072a 0x21fc2e8815f025a 0x42c1e6818d0146)) (q (w 0x3400a86a71e0e 0x100c0ff40a9802e 0x18041f085dd07fa 0x34dc0f483f705aa) (w 0x3402a8015030a 0xf343538053002e 0xe3c2e141ff8eae 0x21fc2e8810b03fe)))) (q (q (q (w 0x1cc41ae8f070146 0x3400a8ddf0e6e 0x168444441ff802e 0x119c30588750e52) (w 0x4b43ab81ff110e 0x54051887f0216 0x377c1ae818d002e 0x2ac40f41ff801a)) (q (w 0x14442ed82230b5a 0x210c2f5839b13f6 0x2d4c69780f70202 0x1a1c43a85a11106) (w 0x21e4233846d08de 0x17440af812d10de 0xf340c680a310fe 0x546ef8f070216))) (q (q (w 0x2a40ff8017001a 0x3bb442140ab8d4e 0x5478386a71a5e 0x176a0c6c017001a) (w 0x17ac4fd85ef0a22 0x166c2ee81791086 0x21fc353805900aa 0x16600b8015001a)) (q (w 0x10ec3ca86ff0591 0x2ac5f385b710aa 0x1e9c4fd85110bb6 0x210c2f58887030a) (w 0x2d4c697818d01ee 0x1cf46ef80591106 0xf3405487310e6e 0x42c02b805300aa))))) (q (q (q (q (w 0x34051887f0ba2 0x1a9c7838017002a 0x21d459b884a80a7 0x295c44182230b42) (w 0x14c42e81151862 0x21fc085812d0d4e 0x5c00a800d0146 0x1b1438840539e0e)) (q (w 0x3e043798e5680ab 0x1661fc8bb280af 0x1d6c02987a10eed 0x28c3d1888e8147) (w 0x175c45640a380a6 0x14c3d08eb48153 0x14c3d087a3151a 0x42e3d087748157))) (q (q (w 0x4b605180530b76 0x3ae20c6c86510b9 0xf34236839b10c6 0x42408988510aba) (w 0x1245a980f70202 0x19dc02b404990f2 0x12400b800d002a 0x1af43688887031a)) (q (w 0x210c5e281a5025a 0x13c42d685b70f46 0x21fc2e380530156 0x5400680a30152) (w 0x3792024c869002e 0x1b1c4fd4057847e 0x543d188691086 0x1240298017001a)))) (q (q (q (w 0x56322874c801b 0x25200bc68d0129 0x191424e40499352 0x28e32286fc80a7) (w 0x252054c645093d 0x187404a40ab8c2e 0x63632289c2825b 0x2520d2c6610129)) (q (w 0x1bcc04a41ff8cca 0xc6e3358094861b 0x252218c6710129 0x19bc04a443b8cda) (w 0x127633a809488c7 0xa6214ec6450539 0x191443842998c8a 0x12fe3498094893f))) (q (q (w 0x252278c68f0129 0x191435045618e92 0x16ee34b80948aef 0x2522f2c6910129) (w 0x1d1c04a45eb8d2a 0x18763a080948c2f 0x252321c6690129 0x187c04a428f851e)) (q (w 0x192632f80948c3f 0x252326c6ef0129 0x126404a464f8dea 0xa4e14980948933) (w 0x252144c2890129 0x199c04a465d8cba 0xa3614680948cbf 0x252330ca650129)))))) (q (q (q (q (q (w 0x2adc04a466595fe 0x19a656b80948ccf 0xa92335cb830129 0x2e0404a42a58c8a) (w 0x19be68780948cdb 0x252338cbcf0129 0x322c04a467599f2 0x1a3e69980948d1b)) (q (w 0x252348cacf0129 0x299c04a46939aaa 0x1a5e6fa80948d2b 0x252350ce030129) (w 0x2cf404a46a79c16 0x14ce29980948ddf 0x252379ca6d0129 0x300c04a46f594f2))) (q (q (w 0x1c0640d80948dfb 0x252383cd250129 0x19cc04a47419496 0x1d1e55180948ce7) (w 0x2523a4cdc70129 0x373404a474d9456 0xa6e322829a8f3f 0x2523fcce170129)) (q (w 0x12cc04a46fb8df6 0x201672180948967 0x25237cc6f90129 0x3b9c04a48179e5a) (w 0x208e77480949037 0x25206ac0d50129 0x3ccc04a484793fe 0x21465e880949097)))) (q (q (q (w 0x25242acd3d0129 0x306404a46298c52 0x886110809490b3 0x25242eca750129) (w 0x77404a48659cca 0x1ac632286b083bb 0x3942434cda90129 0x2b4404a486f8c8a)) (q (w 0x21d6780809490e3 0x25243cce190129 0x29ac04a487b97c2 0x221e60a80949107) (w 0x252444cf6b0129 0x1f6c04a488b9cce 0x223e3228c388fb7 0x252456cf7d0129))) (q (q (w 0x3e7c04a43dd87ba 0x24be6ca809491cf 0x2524a1cdfb0129 0x19143114095964a) (w 0x25763228c6c8c47 0xcf2416c6451059 0x107c3cd433d8c8a 0x17743c746458dee)) (q (w 0x1274426859b0dc2 0x2bf45478273025e 0x117c22d88a51556 0x1d54201836708ba) (w 0xf2c2264963801a 0x25fe6f1859692df 0x17ac2b0828f0861 0x1a7c29b8f429317))))) (q (q (q (q (w 0x1d2c0a68dd89323 0x6441fe8e3a932b 0x20f44b1801e9333 0xe4c46c83cb079a) (w 0x1cac39b88bd198e 0x26760838d8691b3 0x18024d3c59d0b21 0x2aea4d4c5e7193e)) (q (w 0xfe415d49ad809a 0x26ce2498cbc8577 0x64a4e1c235173d 0xc8c14b419387ee) (w 0x2ce00680b29393 0x29324efc00d1425 0x3453e49f5801a 0x280e0068adc93ff))) (q (q (w 0xc9a502c00d157d 0x341a04327801a 0x284e0068a8a8683 0x291a50ac00d1731) (w 0x345d34a1b801a 0x289e0068c0e9443 0x1172270c00d09c1 0x34276445d801a)) (q (w 0x28ae0068a5089db 0x117a275c00d09d5 0x3422c445f801a 0x29060068b6a88b3) (w 0x32421a7c00d069d 0x346594a47801a 0x29360068ac89497 0x3602348c00d0d21)))) (q (q (q (w 0x346a44a51801a 0x1a56006869494cb 0x392a380c00d0e01 0x3456d4a67801a) (w 0x29ae0068df094d3 0x1d3251fc00d147d 0x346bf474d801a 0x294e0068a5294db)) (q (w 0x3c7a40dc00d1035 0x347924a6f801a 0x29e60068f0a94eb 0xafa4a4c00d1291) (w 0x3411042bf801a 0x122600684888443 0x21a253ec00d1929 0x346434869801a))) (q (q (w 0x2a160068ecc9507 0x3a9a43ac00d10e9 0x347a94a8b801a 0x2ad60068c229547) (w 0x316a3edc00d0fb5 0x347634ab7801a 0x2afe0068bc09577 0x250a23bc00d08ed)) (q (w 0x347c24943801a 0x2b3e0068f769593 0x17c20d4c00d0351 0x343f645f1801a) (w 0x1fce00687f28fdb 0x1cfa006c00d0fd1 0xef23f4c5490c2e 0xbd41584ad18ac2))))))) (q (q (q (q (q (q (w 0x2fc46f42f5855e 0x73457b8833062a 0x9f41af83a71772 0x75c06880b2817f) (w 0x12a2419c4470646 0xfd41c548df824a 0xf2414788e695af 0x2b6e0a483b291cf)) (q (w 0x39f2516c48f1459 0xd6c5104add8b8e 0x2b961e38447089a 0x5da574c6bd10ed) (w 0x106453a417787f2 0xfaa577cae5088a 0x75c2244aff93ea 0x55e0ab8b2583c6))) (q (q (w 0x12ca59ecd8916ad 0x38b206ac30d01aa 0x1cfa49dc93b00a6 0x2d3630f856106f6) (w 0x5b40b481f116b9 0x2d5e3d58b7e83e3 0x64a55bc5a3156d 0x193438941939e22)) (q (w 0x17ac3d583570d8e 0x4b432686ba96c7 0xd0c5344b658eba 0x38bc2088271088e) (w 0x1982138c3c50ec2 0x17ac2314a698b3a 0x2dae186879496cf 0x2dbe1e183711d61)))) (q (q (q (w 0x3525bac6d10ddd 0x3c6a06ac75b0f4a 0x12647ce4b798242 0xf7e12f83de96ff) (w 0x3a325c0c3cd1ced 0x5bc4284b83802e 0x2e0c4e2826b09d2 0x331c65d8041077e)) (q (w 0x21460fc8a0482df 0x2aec2bc4b8795de 0x2e760a48d8a9733 0x222a5d3c0ab0e7d) (w 0x2e125ddc0170156 0x186c22f4b8587a2 0x2f165f48eee9783 0x18ec2a6824b1575))) (q (q (w 0x1b1430c8c0d1d22 0x28841ee46c58d36 0xa3c1e283571716 0x2f2e5e9844087bb) (w 0x1c025e7c3231da1 0x1c067158697140a 0x284a110c5a30441 0x2f46535844503f6)) (q (w 0x18b20c7c1fb031d 0x17ac3134bd38e3a 0x1ef25eac2490512 0x208641082b100c6) (w 0xbca5f0c2730c4d 0xdf428f42f38156 0xbbe17783088a3f 0xa72184c69f1bfd))))) (q (q (q (q (w 0x12646dd4be38662 0x1cc43cc4be78c2e 0x29825f4c1db11e6 0x17c2530c1d703aa) (w 0x1ea45e84bed9c56 0x1d9e3b38be897a3 0x10c25f4c3cd03e9 0x129462f4bef891e)) (q (w 0x168c4ef4bfb95e2 0x2fec52a49df88fa 0x39cc074882c97fb 0x3892074c3791f26) (w 0x3a643ea482d998a 0x26b42f18a951be6 0x1c841b18027105a 0xe1c0b6838d136e))) (q (q (w 0x267473f810703e6 0x24e407dc0fb0f46 0x226c4a2893310ce 0x1d8478247d5812e) (w 0x2352601c7d5105b 0x1f546018f3b07f2 0x102468588b89807 0x9c1718f03069a)) (q (w 0xd7c52b81310446 0x3043a480e9120e 0x27bc3028935127e 0x7cc68f88d502da) (w 0x41c782899d07f2 0x171c2ec85d71786 0x24cc3d187d51806 0x226c4a285f710ce)))) (q (q (q (w 0x21ea074c0971272 0x1b3c77c42e38806 0x194a2fbceb50eee 0x1a04329c5190a3a) (w 0x21dc73f89248d9f 0x171c0f985fe8e93 0x21ee1ab8b848fab 0x35e249ac69b1272)) (q (w 0x228c49c87a90faa 0x260c28d8517126a 0x1b443d587488fab 0x25a3a4c8a31272) (w 0x1f543be874910f6 0x196c33f827312ca 0x1a6c28e85190ca6 0x194a04bc6cf1182))) (q (q (w 0x25e04b897b0cf2 0x146c28e87a30f0d 0x1aa32dc0970e3a 0x3bb449c46cf8f8a) (w 0x25c304875b12f6 0xe1a04bc65b1306 0x194a0d6c1b1035a 0x2492329c5870e46)) (q (w 0x1a4257465b8ffa 0x1c840d647498d16 0x1e8c64e85fd1942 0x221a0d6c51b0a2e) (w 0x20c4336801d043a 0x17642eb811d0246 0x260c6d58db50af2 0x196a10ec5490b3e)))))) (q (q (q (q (q (w 0x1a9c4bd84170472 0x25c10e89390966 0x6b623081ad1306 0x119c4bd80970d41) (w 0x12ac23081ad12e6 0x145c28c87491146 0x2c8446e41ad8d16 0x105c33889250dae)) (q (w 0x17ac49c86a706ae 0x260c0d688c1012e 0x87406a897a843b 0x112206ac983012e) (w 0x32843d583fd03d2 0x3a41ab87a309ce 0x6b446080d50efa 0x6b612b809481ab))) (q (q (w 0x87630b84990861 0x1eac259c3570fd9 0x1e8c34a898289cf 0x4c418465b9272) (w 0x1a32336c01d0036 0x1e1c4c146718db2 0x146c28e874f0eb6 0x1b2e3658aa68d4f)) (q (w 0x2b4a074c7a501d1 0x1eac07447498c9a 0x1f5634d8bc681d3 0x19123f6c0a7159d) (w 0xf1400646458f52 0x20c62d08b7e801b 0x29820c7c3d1031d 0x10ac3b3488783b2)))) (q (q (q (w 0x1d9e34f887a8857 0x2e1a43dc3c715dd 0x138c4d548a3878e 0x26ae11689b4926b) (w 0x70a2c0c6830b01 0x35408b41c3838a 0x7163aa8318822f 0x64a13cc1f304f1)) (q (w 0x1c7a3419387ee 0xc663ae8dfc800f 0x19b42fe85c719b1 0x146c28b875d0ebe) (w 0x1ddc2e385fc8d07 0x146c28b87ab0d06 0x4a32dc65b0d07 0x140e26684cb0a06))) (q (q (w 0x24e232dc65b1271 0x135c04e8cf71706 0x136404c809f09a2 0x1dd43d58938936b) (w 0x327438e862d0d7a 0x26d434282230d4e 0x29863d1865b12ca 0x185c2a4885914d9)) (q (w 0x161c233888112e6 0x146c28c85170956 0x134404f809d0132 0x35447b84d909ae) (w 0x26d432d89650d0a 0x327438f8755124a 0x298406a88f70732 0x2492440c65b12ca))))) (q (q (q (q (w 0xdc41b9890f1a0e 0x35606a88f70a3a 0x259406a86a71101 0x19b206ac7a30cb6) (w 0x2fda28ec5d70d8e 0x145e28c85170d0a 0x3544c1875b0c51 0x25944b9851719ee)) (q (w 0x134426b809d0cb6 0x1e9426c8099013e 0x319228bc0d51306 0x14743bb465b81aa) (w 0x145c32d8eb50eea 0x35606a89830eb6 0x145e28d85190ca5 0x19dc33c8e8d19ed))) (q (q (w 0x134404f809d0132 0x145c06a84d909ae 0x26649c897701aa 0x24e43be8c6514a5) (w 0x27e3418938813b 0x237435e8c0b12f5 0x2a347af89fb1dda 0x1eac04f87a31306)) (q (w 0x134646080d51272 0x135e12c812116e5 0x19b455186ff1b61 0x1b1c2f8829d088a) (w 0x3ad4715835714d6 0x2a343a189fb013a 0x27c3d087a31306 0x134449c8ec30796)))) (q (q (q (w 0x26406a809711ee 0x26624c89a6812f 0x2f1204ec5490fdd 0x27e2a4892f0156) (w 0x12643798bab08ed 0x96c0ae40d58c2e 0x13661ab844489a3 0x34e228bc3cb0f4e)) (q (w 0x37740b445198d36 0x146e04b8137038e 0x3ea28ec8a315c9 0x254449488a707ea) (w 0x17c604b85d910fa 0x1d742f887fd1851 0xa9424045f18ebe 0x194e4598cbb0722))) (q (q (w 0x32ec1c882a509d1 0x196e3688974854b 0x1b6c336c01d1de1 0x1ccc31d863f0db2) (w 0x196a341c75f0eba 0x2ee2353c75d18e2 0x17647578c930806 0x1a9c32d8d910a3a)) (q (w 0x1d7c4f6876101d2 0x168c094465b8eba 0x4c760857b106a 0x1b643b8801b003a) (w 0x1d743af8eef0e6a 0x1a643fe89228d4f 0x1a9c32082230ec2 0x1d743af8eef0706)))))))) (q (q (q (q (q (q (q (w 0x196c00b46a78e66 0x1046e582668cb7 0x88c2f8857b1cfa 0x1ccc1c186d10c82) (w 0x155c4f687610e6a 0x57c3ae875f1dde 0xe0c32d86828be3 0x17c43ae875f1dde)) (q (w 0x196e368863a8be3 0x1d7c77787330d36 0x1ccc32d46838eba 0x1b6e3ae875f1dde) (w 0x1d7c3ae86251889 0x4c2ec857a8fdf 0x1d7c3ae87350082 0x1a9e35388f49103))) (q (q (w 0x1d7c777864104a2 0x1fbc34c87330eba 0x15ec08f86a69147 0x228c41a801b0bb2) (w 0x1fbc32088810d32 0x1d7c77787350e66 0x3bbc399865b0eba 0x2caa32dc75d0ebe)) (q (w 0x30b44b1840d1a4e 0x22f42f88c3f0366 0x6c00e8c291926 0x27b43b0872b0e6e) (w 0x3bbc440865b0d06 0x15ea2f8c75d0ebe 0x1d7c7778735060a 0x1eac2f885d90eba)))) (q (q (q (w 0x18dc2f885d90ef6 0x311432045f18db6 0x1ccc3128eef0be2 0x30a22f8c75f0eba) (w 0x6c00e801311b2 0x27b43af875d0ec2 0x1dec5c0893c8c6f 0x142c2f887b70ec2)) (q (w 0x18dc39986d90c82 0x5fc55f89068cb7 0x247449f80e10786 0x1e845c0865b1462) (w 0x1d8439a87b70ef6 0x11e428580f708c2 0x18dc36c87330c82 0x22e2070c9ed0be2))) (q (q (w 0x386070873314e2 0x3845a283cd19e1 0x1d843db877b0f42 0x1b64320850b0be2) (w 0x2862070c6370e66 0x1ccc36c86410a16 0x2c6a070c0e10c6e 0x24f448e8361105a)) (q (w 0x17c4070876111de 0x19744ca40e18b86 0x454494417f9602 0x18de08a891288f3) (w 0x244a32dc3310e2d 0x27b400b82a51c36 0x21fc51187611252 0x17c4462826504a2))))) (q (q (q (q (w 0x197674680e104b6 0x288c1528e1b1219 0x5c34c88351246 0x96c2f889ed0ec2) (w 0x1a0e070825104ca 0x96c3418699117d 0x5a341ce8d01c2 0xa9400b46a79c36)) (q (w 0x96c2f88b3f112e 0x1eac43d46d981c2 0x1a9c36c8a23081a 0x1b6e19a80e113da) (w 0x1ede3d5851d0549 0x38412d85f1002e 0x1a9c20647ef9d1a 0x27443538896881b))) (q (q (w 0x1b6c3f7840d1446 0x27b474680e10446 0x1b62206c65d0d06 0x2264034801715e2) (w 0x1d842068a0f1446 0x38412882650446 0x1036341865d1d1a 0x1e8c0848b5304f1)) (q (w 0x33cc32985c7116a 0xe0c4f68625002e 0x288c44888bb10a6 0x25c070825b0902) (w 0x1036746865d081a 0x2b5a329c10f0711 0x22dc4628361022a 0x38411187611166)))) (q (q (q (w 0x18ea32ec5f1081a 0x142c4ba46838d36 0x1a6c36887330c76 0x2aec341465d8cba) (w 0x1ccc00d801d1926 0x1b44070875f0eba 0x3c00c82668d07 0x197632e868284cf)) (q (w 0x100c47583c70769 0x83c14c468387fa 0x5fe0bf863a8d4f 0x2aac697827517fd) (w 0x88c66f46d9914a 0x379236dc7611e96 0x1b6c494891307ea 0x17c407082230ec2))) (q (q (w 0x1e8c00b82e28db7 0x1ccc36d88ed11d6 0x27b43b0874f0e56 0x2aec35046db881a) (w 0x1d7c3ae801b003a 0x3a459e47ef81c2 0x24a2416c7fd08f2 0x88c3b0882d0ffa)) (q (w 0x20b636885f101c2 0x2d4c230817f11f9 0x1a0a0bfc5d11452 0x184c1f0820d04e6) (w 0x1f4450087b105ae 0x25c42d88f1038a 0x233c3d5834e85af 0x1184350461387ee)))))) (q (q (q (q (q (w 0x184c16b87270aba 0x7ec0bf81010226 0xf1c34880b5014a 0x174459f8d29112a) (w 0x1cac39a87370e66 0x88c3ad875f0e9e 0x23ec64c86d101c2 0x23b44f687a30be2)) (q (w 0x1a3441688f50ec2 0x1b4436d87ef09e6 0x18ea0bfc65d081a 0x23f42ee812f0976) (w 0x180447a816708c2 0x4240f98a2916a6 0x1ccc44a85d1167e 0x23ec32e872b0e6a))) (q (q (w 0x27b420687a30be2 0x106435342d78da2 0x184e1e383b91d0e 0x4bc0a68f5511f9) (w 0x386c47582d70c26 0x1cac39b88ed11f6 0x17c420680e10ec2 0x27b40bf865d053e)) (q (w 0x1036074844485af 0xff41da86a70646 0x1d3c39587370f16 0x24aa191c9ed01c2) (w 0x178c19146838ffa 0x88c3b087a30d06 0x5fc32e829f01c2 0x184c0a682d713da)))) (q (q (q (w 0x3843958737078e 0xc8e0bf865d053e 0xe2431b8e1b08f1 0x88c3b083231e96) (w 0x5fc32e85f101c2 0x24a20bfc2d713da 0x344c1c4836112b6 0x88c3b082d702fe)) (q (w 0x27020bfc5f101c2 0x25c4f242d7812e 0x11e604b8b5c8647 0x3132309c097185d) (w 0x25c3de4637812e 0x1a0e04b881e8cbb 0x1f3a348c0971841 0x25c05046db812e))) (q (q (w 0x1ef604b87d08143 0x1f022c2c0970b09 0x25c41247c1812e 0x1f4604b882e8f9f) (w 0x13723ddc0970f75 0x25c50044dd812e 0x207e04b8cca8fdf 0x201a412c0971a59)) (q (w 0x25c6394807812e 0x20be04b89be905b 0x388243dc0971c4d 0x25c0db4881812e) (w 0x218e04b8862836f 0x2df2451c0971b65 0x25c03348c1812e 0x236604b8f0280cf))))) (q (q (q (q (w 0x26c246ec0971e31 0x25c2ad48f7812e 0x1e04b80068ab7 0x3e22487c09718ed) (w 0x25c0b94925812e 0x9e604b827882e7 0x7c205fc097017d 0x25c0c941f1812e)) (q (w 0x208604b88208327 0x24fa04bc09701f5 0x17743718e5d0bd2 0x24cc433878b0f12) (w 0x4bc6ea8b0a81f7 0xff420383bd0f7a 0xabc139827701f6 0x274403483370672))) (q (q (w 0x24cc4338053126e 0x2d2c70d89070d02 0x386c483895d1136 0x2354700829f09e6) (w 0x1cac39b873304c2 0x30d407082230e9e 0x24743ae875f13da 0x5fc2f8893d0ec2)) (q (w 0x101e3fe88ee81f7 0x1384070822301f6 0x24743ae875f186a 0x2d2207dc17f0ec2) (w 0xfce46a88ef07e6 0x22e42f4c25704b6 0x2474070822301f6 0x17a207dc17f0ec2)))) (q (q (q (w 0x1d8448e80e10446 0x88c20345e982fe 0x1a845168430880f 0x1a41578273002e) (w 0x384111872b0e66 0x30d434689370d16 0x17c6368875d0ebe 0x229403381cf0f1d)) (q (w 0x353c48384031556 0x126c37084ad028e 0x364218843b091e 0x241a0e7c9371266) (w 0x9cc452878f9222 0x5c3508461039e 0x24743a7872b0e66 0x1a3449b868b0ec2))) (q (q (w 0x1d743af89ed186a 0x17c444d811b0da2 0x1d8448e80e1080e 0x3ec27085e91172) (w 0x5fc3ae875f186a 0x9941f9891c81f7 0x384111876104c6 0x2c1c45c41cf82fe)) (q (w 0x93c48e88d511de 0x73c07d82510496 0x386070876102fe 0x3ee31d84610ac9) (w 0x250a0bfc9bd0cb9 0x1d6c21f41cf90ea 0x98e40786828497 0x152404c43f388e2))))))) (q (q (q (q (q (q (w 0x18745b540998c2e 0x1563268054880f 0x10fe1b885610e7d 0x264c3a3812f02cd) (w 0x2cfc084897116a6 0x302c2dc85b703e6 0x1b4436389971cda 0x1dd475a85c70d7a)) (q (w 0x23a22f4c1990eee 0x66465585e9146e 0x65407c81b88bd3 0x17c607089ae8373) (w 0x17042fa468d9956 0x21d6128845a901f 0xb12497c0a51739 0xcac059493980fa))) (q (q (w 0x11144798a048657 0x250e39587310fe6 0xd7c4b2c3f90709 0xcdc19c847892e7) (w 0x160468a8c1b0466 0x23824bac27d00d2 0x25de35e86d71816 0xd44156823511c1)) (q (w 0x1b844bb8713066a 0x17c44c485770cfa 0x25de13e8681053e 0x7b24bdc5db1d39) (w 0x38466a41ed8daa 0x18145da890e9307 0x185c24c8baa932b 0x26c6511887e934f)))) (q (q (q (w 0x18b46048607087d 0xcb41a8893c936b 0x1d743af819d1ab2 0x26fe36b87750ef6) (w 0x2882195c1d90655 0x139422284191912 0xc1c064832a9383 0xd3458a49e5861e)) (q (w 0x34606881fc869b 0x27b60ca819711ed 0xf9c5708a3b01dd 0x28fc47981d50ed2) (w 0xf2c1b98445088e 0x21dc21e877681df 0x18ba3b4c9bf0ec2 0x229a479c24108d6))) (q (q (w 0x231465c8a018f72 0x283e4c489130ada 0x376c6d787851439 0x12442508679026e) (w 0x2314507898d1402 0x15b64c489130ada 0x24f42b683bf06a5 0x3b5c1398f74941f)) (q (w 0x26343a2893d083a 0x2624304856d141e 0x39c07685968adb 0x16ac59488c51ea2) (w 0x147407b81e9114e 0x14c6638cbb148e 0x15b44c3874b0942 0x2d446c456d927a))))) (q (q (q (q (w 0x325c49481fd06ce 0x11141fe876903b2 0x26fc470895112de 0x25dc46283cb06ae) (w 0x229c4c4893d0942 0x23143dc856d1226 0x15b4489893d12ee 0x28145e8456d8942)) (q (w 0x29aa4bbc93d079a 0x24f2507c93d079a 0x29d45074a1986ae 0x25de4bb80ad127a) (w 0x1af470d88771251 0x8d428e89131812 0x24f44c489bf11c2 0x283c4bb898c941f))) (q (q (w 0xcf24bbc7b9118a 0x1ecc222433d86b2 0x2312507c3cb12de 0x14dc5074a199432) (w 0x30241118be0943b 0x1b8433c86090caa 0x262438d87190d7a 0x15b44b488c50d3e)) (q (w 0x25a450e893d1432 0x286446289770ada 0xa94663456d927a 0x26344948e1b1226) (w 0x1af44fd88770eea 0x26244df88e11816 0x24f44bb856d053e 0x15b64878604854b)))) (q (q (q (w 0x348406381f31329 0x1e8c0ce84f313a2 0x1dec4c6875d0b8e 0x25440f689fb0eea) (w 0x23844c482350d0e 0x243a4bbc93d137e 0x18c4063860509ea 0x7cc3d189d11a42)) (q (w 0x16dc35e8407131a 0x1d7c3bb87750b8e 0xa944a889770b5a 0x23844c482350d0e) (w 0x13d43f740c7937e 0x26a469086310c0a 0x26340f987a317a6 0x171c2db86bd080e))) (q (q (w 0x16b43af87770eea 0x1a1c152887d12a2 0xce419b8989046a 0x243e4df88e1018e) (w 0x3bfc6908c511249 0x6742798bdd0dc2 0x2634494875d0f46 0x27ec43b87750ef6)) (q (w 0xcdc19c890f03da 0x1a1c49e80c7066a 0x26fc470887d12a2 0xc3421a40c79312) (w 0x34c3b4881b0e32 0x111405380a5019a 0xf2c1ab8a0f12de 0x7b23b4c2a50bd6)))))) (q (q (q (q (q (w 0x373c20387750b6e 0x1da449e490f8eb6 0x31e06388c502be 0x64a3b4c2a5121d) (w 0xfdc43f8c490042 0x1cfc49483750806 0x21fe43e895119ce 0x261c4a78d2f1251)) (q (w 0x21fc39886170726 0x16f44e586070e4a 0x1af40f686c70b72 0x288c3ba82351226) (w 0x1ddc4628ebd0a3a 0x1e8c49e83cd0f72 0x26fc4708769131a 0x31c45382a51312))) (q (q (w 0x34840cb881c8ed3 0xd9c1f187891622 0x14741fb89130806 0x13cc3dc88c51d7a) (w 0x24a43d1819d127a 0x1d84546875d0ebe 0x31c45387690e9e 0x26244df88e112a2)) (q (w 0x1a5c2f940c7854a 0x17c406342a5880e 0x1da607087748d2f 0x291c71788871409) (w 0xf3c26847b9877e 0xc4017838c89a3 0xb1c1a2829c90ff 0x4403986b316de)))) (q (q (q (w 0x23da163c25b079e 0x44c2ac8345845a 0x15742b2853f0a82 0x17342ea87ce8a7f) (w 0xb4080855d0f7e 0x18c468b87230c1a 0x1a14233862b1d3e 0x1b0435f83448b9b)) (q (w 0x17561468a7e868b 0x72c0a687ed1489 0x10f42cc81fc910f 0x25bc2ccc44503b2) (w 0xf2c17383570dae 0x66465587770eea 0x1ed4421490f928a 0x1ed64fb8a3b1c7e))) (q (q (w 0x1ed24a7c25b1d21 0x26344a287b58796 0x38f43bc490f921e 0x1d2c39f86b1031a) (w 0x39c0ee8c7d1326 0x13a465d819901da 0x2e5c6638ec3131a 0xdc417388af0f6a)) (q (w 0x296a0c6c945121e 0x3bec65342e78d3a 0x1cf41bb897e8f6b 0x25de055843a921f) (w 0x28940fa8a731085 0x2a342fb877483eb 0x26564fa84488bef 0x23da4dfc59f1589))))) (q (q (q (q (w 0x9d41064a0f88da 0x26f4431822906d2 0x11bc2b1823a9433 0x9d43d8423b8226) (w 0x351c6be83a30262 0x11e440989b28ac7 0x26ce09b81350cba 0x356250ec3771ded)) (q (w 0x49c2704a2d81d2 0x178c0614a31823e 0x1e8c54e80c38f46 0x3142fe4a378bc6) (w 0x19445e489cc94b7 0xe8c18e871f0b0e 0x1d444d0813b155a 0x367c2bf8e830f1a))) (q (q (w 0x178c3d18a950ea6 0x1ac000828294c3 0x1fc427d84b100ce 0x2847c588a30f86) (w 0x19dc2fe8a610db6 0x123c32884631792 0xe8c2c38273063a 0x1c7c3a987510dc2)) (q (w 0x1e34556813b0272 0x367c74189a1152a 0x1e8c6d185e30afe 0xb5416787ee8003) (w 0x4ee0708f6680d7 0x22dc48e8d8316e5 0x3b0c44842cf9aee 0x494093801f1136)))) (q (q (q (w 0x1fc5448be2803f 0x1eac2f844fb8e26 0x298645c88c91343 0x28ec12d8a6d1311) (w 0xdcc3b08ae11aee 0xf2c505889a94d7 0x139c4774a6b94d6 0x29ae535889514ff)) (q (w 0x22e446483cd18fd 0x29ae53588b31122 0x226448e880b1259 0x29ac47688b71252) (w 0x4944fb82ce9017 0x22dc4948899079e 0x299c1cc42cf91da 0x1cfc0798663003e))) (q (q (w 0xdcc71d83e90c46 0x29fc45940f38ec2 0x6cc45c4663912a 0xdcc0798891118a) (w 0x202c31282cf0cc6 0xe742bf801507fa 0xb3e00084030efa 0x3a46ac892111a9)) (q (w 0x1b1c638480b9282 0x1eac43b89531243 0x29ae2738a67914e 0x3d3c45e480b9016) (w 0x1cec1bf838114d6 0x33543628bc294ff 0x29ac3b080e9127a 0x15fc00a880b14fe))))))))) (q (q (q (q (q (q (q (q (w 0x1b1c7b946c58efa 0x1eac43b89531d6a 0x1d8436288c51172 0x24b42e389828d8b) (w 0x112c0f480cf0c02 0x24741e883570f56 0x1e8c36288b71132 0xff4167835f0bc6)) (q (w 0xb3e1ce80010806 0x192e38e864b1a81 0x1b160748d851281 0x1eac2738d851155) (w 0x18e45a1889a9017 0x198c1b98a6101e6 0x2474746892c81e7 0x19dc33c8c3101e6))) (q (q (w 0xe7c1d0864b096a 0x178c3d18ab31e8a 0x54000840307fa 0x14f43be839d0afe) (w 0x148c25a4015859e 0x1c8c325858681e7 0x3cc1d342cf8bc6 0x1c9c1cf858881e7)) (q (w 0x1a0416780f3073f 0x178c3d1801504fa 0x19446a040158002 0x16242c683a70e3e) (w 0x1e8c00a8137073e 0x232200ac0010bc6 0x1a9431680170bd6 0xa0c10186770dd6)))) (q (q (q (w 0x28442287f10e46 0x10242058f610fee 0x1c7c6a086e108c6 0x9cc00a87a30b12) (w 0x123c000839f074e 0x3ce2f181370b1a 0x3cc41781051615 0x1fdc1d3854518c2)) (q (w 0x3a0c1cf85890b1a 0x178c3d1857f026e 0x5400084090816 0x17f40d8860281e7) (w 0x6ac01984a3020b 0x1fec19d808b05fe 0xacc06186db105e 0x102c2f187a300ce))) (q (q (w 0x3da2019c0010812 0x22e2f187a30186 0x318437586ab0065 0x163438f85451a82) (w 0x3a0c00a83a10b12 0x22c05088450afe 0x102c2f187a31ec2 0x2492019c0010812)) (q (w 0x174c45187d11a62 0x160c25385fd1c52 0x178c7b0857f1d06 0x83435586ea8507) (w 0x161c38f87231a82 0x3a0c03087b10506 0x3d8405088450afe 0x41417f40618bc6))))) (q (q (q (q (w 0x1bac26a86ab0a5e 0x1b438f80231a82 0x4e419d80611f16 0xcc1d382af055a) (w 0x1f0c3fd8827108a 0x22c40f86db0142 0x3cc00a84090816 0x43d1839f1ec2)) (q (w 0x306c3d840338bc6 0x186153833b0466 0x3cbc2a283a11a06 0x207c2f18c611f16) (w 0x102436d87fb0f86 0x17ec0da406d8816 0x23c2558105837a 0x160c677847507f6))) (q (q (w 0xe9c3d881191432 0x20343e58067004e 0x3a2c29e88010fba 0x15143f385430336) (w 0x12c41fd8104804f 0xc4119802d0056 0x1aac01382b1105e 0x1840cd86eb09aa)) (q (w 0x15142a18d411d16 0x20043f3865d0e3e 0x28442286db0ff6 0x1ca42e988a2804f) (w 0x1ec425382090bfa 0xe840308cc30562 0x9c2c485870272 0x207c36d87fb00da)))) (q (q (q (w 0x3a0c204840b0806 0x178c1cf8f610afe 0x273406281b4804f 0xb4015823707f6) (w 0x20043d8819b0466 0x396c24a402b8fce 0x15142a1802b1022 0xe8413a85890b1a)) (q (w 0x102c2018027146e 0x3a0c07980150002 0x178c3d18f610afe 0xae35286ea804f) (w 0x228c7c584ff1ed9 0x21140158d410e3e 0x9c04580330142 0x5400084090816))) (q (q (w 0x1e8c7b0857f1d06 0x178c4e640278bc6 0x39f447240318f46 0x18f2019c6871282) (w 0x19dc66980330156 0x2b8c53340618d0e 0x1d843bc8a9919ae 0x18411882fd0986)) (q (w 0x118a033c6870446 0x1b613983a11b3a 0x2ec30085c700cd 0x1aac3528031018a) (w 0x15fc74184031e6e 0x1b8403682ab0f02 0x30c00080150cee 0x14f43d185e31be6)))))) (q (q (q (q (q (w 0x19c11282dc8063 0x13fc3fa806180c2 0x2e42fe88410b8e 0x135427b852b0dd6) (w 0x1024201853d0062 0x1b8403682ab0446 0x30c00080150cee 0xc63d185e31be6)) (q (w 0x82435486151021 0x22e2c38729092a 0xaac04585430061 0x54370878100da) (w 0x19dc000839f01e6 0x30c013868b0d0e 0xc63d185e31be6 0x171c27f85cf00c1))) (q (q (w 0x13dc29580b90bfa 0x204411187f50fa2 0x161c1d084950556 0x1c7c3a987510b12) (w 0x30c6f980311a82 0x420484030bc6 0x1e8c74180f3002a 0xc6013868b0afe)) (q (w 0x1de2030c2a900cd 0xbfc669803301c2 0x171c0d881af00c2 0x1aac29785fd0c06) (w 0x3504375802b09aa 0x209c4228db70e3e 0x1b6c0508c611f16 0x9c343868b0062)))) (q (q (q (w 0x100c2f187a31ec2 0x5400084090816 0x6ac1c2402781e6 0x296c300402b94ae) (w 0x24743d584d88063 0xf2c4484061916e 0x1802033ca0b1136 0x8fc0f4889315ba)) (q (w 0x1eac40583570892 0x170c5168eca80db 0x1b4015408b8446 0x17ac3d580ef112a) (w 0x1b644d88991122 0x1b41e884e700c1 0x540798027073e 0x178c00083fd0806))) (q (q (w 0x28b446a40618f46 0x17ac362802b047e 0x1b4030891d0e12 0x540798027073e) (w 0x178c00083fd0806 0x7543f940618f46 0x282c5128e3b15ce 0x2e645c87ab19e6)) (q (w 0x2e4459808b0055 0x1b403088b9116e 0x1e8c0798027073e 0x420183fd0bc6) (w 0x2edc7a44001802a 0x1a0a00ac95310ee 0x1aa424a80279026 0xae3c08729059e))))) (q (q (q (q (w 0x350440887510fa1 0xf9a015c02b092a 0x185c4bb4061833e 0x9cc33b86e10c8e) (w 0x187c144821c80db 0x2ee77e87728173 0x1172061ccd30ee9 0x16b447b40c58a9a)) (q (w 0x10e0218a6481df 0x1952079c5b70be5 0xff417241058e3a 0x6ae3d5851c8337) (w 0x24da0d7c41b15b5 0x24da0d8c1ab0cfe 0x24417741b58356 0x2842048c4e50a1a))) (q (q (w 0x6ac49f41bd823a 0x6ac1ed8f048413 0x25042e3813a8507 0x1e8c67a8e0d0abe) (w 0x614029893701ee 0x1e43f6893d110e 0x251414780b31276 0x108c5d2842507fa)) (q (w 0x24741bc8b27084e 0x6ac1e488ef0506 0x6ac364874b029a 0x203c21381a680f3) (w 0x3d472e81df0b82 0x4ee1e4814d0aa2 0x14c09d8def1179 0x2a947ab82170b42)))) (q (q (q (w 0x29640d5837103ba 0x7761e4874b029a 0x11c46a8091090d 0x25041c58223047e) (w 0x1aca023c91d06c2 0x109c023c0470d36 0x291450d87ed0192 0x1e43a58b0111f2)) (q (w 0x23bc08a85a1030a 0x62c2cf893d03ba 0x6ac0a683c900e6 0x3ad43638c348123) (w 0x1cdc3c882838eea 0xeca144c1ab0fda 0x3242f78289008e 0x76c50180b30fda))) (q (q (w 0x1e43a580530b36 0x23bc08a85a1030a 0x62c2cf893d03ba 0x2441bc873d00e6) (w 0x11e0d583c9029a 0x11c048c5eb0ff1 0x26c2ad4047829a 0x25042338af30716)) (q (w 0xb24111825d0cee 0x36fc1ae83250582 0x29c056828b148a 0x167c49b893d008e) (w 0x1cc0c2818b0b42 0x1d2c0a683c90042 0x774477886700f2 0x14c09d40218356))))))) (q (q (q (q (q (q (w 0x2fc410b828f0b42 0x8445e837d1676 0x1d2c0a68a590356 0x2a644e340218792) (w 0x17f41c587a10446 0x28a42af84a30e4e 0x38439f86070cae 0x2cc0d88b371282)) (q (w 0x166c2ee81e70ba2 0x1e40a6893700a6 0x2fc42a8837d01ee 0xa3c14582730e96) (w 0x47449e83c91676 0x8240ee88ef0042 0x18d426740478356 0x123c4e9869d0596))) (q (q (w 0x286c7ce879301a6 0x72c2d08887148a 0x9cc147804700fe 0xdf459d855117e2) (w 0x6ac3a5814d0792 0x286c18440478412 0x76c53e40798792 0x1e447c873d0b2a)) (q (w 0x1684020874b029a 0xf2403981cb0042 0x1cf40298b3880f3 0x5341e488f9102e) (w 0x3262e88ea48137 0x391414780531672 0x48c49e80f70136 0x11c45e80790042)))) (q (q (q (w 0xf243a5814d14b2 0x32204dc1ab0412 0x24da064c02101ee 0x48c49e8079166a) (w 0x53452c8047117a 0x8407b83c90e96 0x285209dc1ab0412 0x1e8c4a28a99138e)) (q (w 0x6ac4a083c90f42 0x28541ac80d68317 0x1e2c2fe89450a4e 0x177409d8b5f0316) (w 0x3dc02980c90b36 0x1e4020803b00e6 0x24f404d85d102f6 0x296402388bd0246))) (q (q (w 0x841e4874b029a 0xee1fe81ab0412 0x1cec59b8a711281 0x24dc048803b11f2) (w 0x104091893d00f2 0x23bc0108047117a 0x53452c81ab03ba 0x8610483c90e96)) (q (w 0xee4c880451505 0x11e05281d5197d 0x333407a81df0765 0x1e600c80ad0e5e) (w 0xecc1db86a70ac1 0x19dc340888a8123 0x984128883a8137 0x28fc5c440c996de))))) (q (q (q (q (w 0x3d61e2841b1442 0x4ee2cb8e330b25 0x151a0bdc7ab10dd 0x2b2a0c5c0e3026e) (w 0x152c6ab41b18bae 0x20ea0eac5d70ebe 0x79c07941dd8242 0x27dc093883a8413)) (q (w 0xa260f285f4842f 0x27a2153c12d1edd 0xa2624c86610512 0x224c27285b11339) (w 0x2edc549874b0bb6 0x1d84208844111c6 0xfd44698b5306f2 0x23842e3811516ee))) (q (q (w 0x2cc447242a9919e 0x289448880c901ee 0x3261b883c30726 0x83c51281dd1221) (w 0xf0c06488e31602 0x85c56640c986e2 0xb9a0eec3c11476 0x16ec05c42ab8c36)) (q (w 0xace1288d348173 0x187c167c4bf0439 0x1b9c3ba42938526 0x1d6c3d28dcf05bb) (w 0xbbe3b088d285cf 0x3dc217ec5d91865 0x37141b1836510fe 0xa3a192c3851c0a)))) (q (q (q (w 0x238219dc273180a 0x1ff4469436585ce 0x1ccc39a873713e6 0x1674144438b8e56) (w 0x39fc46942898a92 0x23540d582711126 0x111446a439f81d2 0xd4c5ba43a181d2)) (q (w 0xab447182231d96 0x6bc49782730b3e 0x22c434588d503f2 0x170c76543fb91b6) (w 0xfec44989d10446 0x23541d08335140a 0xe8646d839f1162 0xe841e38da11125))) (q (q (w 0x235446d839f1162 0xe2c16e8776873f 0xe2e47080e91d96 0x17642eb8ac71865) (w 0xe864c1869908fa 0xd94474839f0716 0x11121c5c8e101d2 0x3a41c58a1f078a)) (q (w 0x16ec07a438b91aa 0x1a7c0bd40f5851e 0x106451f80f50a6e 0x3d646a8a210836) (w 0x3a41d08ecb0ff9 0x235420888d301ea 0x1c5c6718c4681eb 0x39fc449417b81d2)))))) (q (q (q (q (q (w 0x14d404e859f073f 0x5ee074898302f6 0x4b435d8b4d05d1 0x175c6198c470eba) (w 0x238c2a4817b0bb2 0x1d543c486e1152a 0x38b41cf412d91a6 0x2a5409688e300a6)) (q (w 0x10641fe8a050f46 0x234c3aa8a210836 0x3d447488d50822 0x3d647083650716) (w 0x235420e87a311d1 0x291c0698716825b 0x106c50287ab188e 0x27dc0d1889f1442))) (q (q (w 0x1e243c586e10bba 0x1d541fe88e1077e 0x1074474841111a6 0x3d4467812d11aa) (w 0x3d40ee88ce825b 0x1b6c70f417b91c2 0x2954604827b09fa 0x158474b89d119ca)) (q (w 0x1a1c15682731dae 0x53c44982b311ca 0x88c048812f0292 0xcd40bd88b110ae) (w 0xefc50281c1068e 0x3d4467837111aa 0x3d44678cc7025a 0x83c10b409191aa)))) (q (q (q (w 0x23541df8cbb198e 0x5ee47080f5119e 0x27dc5218f7b0885 0xecc04888e106e2) (w 0x5ec76b874b077e 0x3d446788d5025a 0x3d666388d48123 0x244097814d1ec9)) (q (w 0x38c45f58bca825b 0x1d2c1fa88d306f2 0x30c42e888e316ee 0x234a0a6c09111aa) (w 0x534467417b969e 0x68e4198444829b 0x5ea0eec6b91ac9 0xedc0ee8af5022a))) (q (q (w 0x53439b872b076a 0x5ee07a88cf0122 0xedc471812f1ea9 0x23a41be809117e2) (w 0x238a0eec8d514f2 0x2440ee874b1862 0x23540bd8cc7119e 0x7763d588d482f7)) (q (w 0x106c0ee8a050899 0xba646a817b04f7 0x233c1b2c3f5012d 0x215c0fd889301ea) (w 0x10744748a2111ae 0xba446a841111a6 0x3c4c0e540f582f6 0x72e01f84ce82f7))))) (q (q (q (q (w 0x234c1fe8c6b11c5 0x107447487a30822 0x29d40bd42e991aa 0x9ee13d88d482f7) (w 0x4bc46086e90e8d 0x31bc0b380fd0a76 0x9ec0f481090ba2 0x1e243c58c990bba)) (q (w 0x2d41fe8091073a 0x234c3aa87a31442 0x15fc20e88e90822 0x106c174817b1126) (w 0x233a0bdc8d50832 0x88c0488c1112f2 0x5ec3a58bf101ea 0x233c1ae865284f7))) (q (q (w 0x24446a8ed7076a 0x532174c0f50446 0x5ec07a826901c2 0x195c3ff8492829b) (w 0x53415988e50c12 0x1a9c156810d0622 0xa7c34082e904e6 0x128407a822304f6)) (q (w 0x5ec3a58bf10afe 0x9ee2d089a4829b 0x9a4278894b0c75 0x1d3455d873b06e2) (w 0x9ec44988d5029a 0x3de441d8041006e 0x3d40bd874b17e2 0xc460708ba685d3)))) (q (q (q (w 0x9a427884cb0b1e 0xba41db8cbb0932 0x9ec449814d0e9a 0x20ec55d8041006e) (w 0x23543a58bf11ef2 0x238a0a6c17b01ea 0x536048814d18fa 0x23540a681ab1125)) (q (w 0x1d2c1a988e2829b 0x5ee0a688db0ac2 0x233a134c7a31529 0x224a13dc2230ffa) (w 0x22c413d80c9167e 0x53446d80f50122 0x16ac029813a8193 0x238c06481ab051e))) (q (q (w 0xee41fe841b04d2 0x5340488557076e 0x2a1c46987550efa 0x32209dc8d502f6) (w 0x20ec08b88e504ba 0xdc41be837b119e 0x215c54388d30276 0x3d4111809111aa)) (q (w 0x45e0bd814d11b6 0x4ee04883610ca5 0x233c60881531ec9 0xa7c0d588930276) (w 0x3d4111809111aa 0x3260648117025e 0x4ee46a841111a6 0x23920a9c68b1981)))))))) (q (q (q (q (q (q (w 0x22c4147825d0cf6 0x238c5f8883b02a6 0x236c11180911eaa 0x3de408b812f029a) (w 0x38c413980f50276 0x23540bd80c911a6 0x32409688928193 0x29e447440c9822e)) (q (w 0x2cf2064c8d50192 0x1da207acead0d7a 0xaa44c141179296 0x32446a83bf0aae) (w 0x314c756412d8122 0x4b44728bbd0d0e 0x224c08783c51162 0x233c2ab82a9078e))) (q (q (w 0x24406488d5077e 0x27aa048c8d50f56 0xcd415840c98d02 0x2c61b580b0825b) (w 0x96012802d055d 0x1de2016c7e1027d 0x233c4db83f505de 0x27407b81250a1a)) (q (w 0x24446884a91b6a 0xd6c06b409d8b3e 0x128404e413b83f6 0x233c0748982813b) (w 0x2742548125029b 0x5ee00088e8813b 0x23a412ec24b11a9 0x244468800104d3)))) (q (q (q (w 0x27604e827b91c6 0x24446885c902f5 0xba6173817a8553 0x2eea177cac90731) (w 0x27c078883b0432 0x1d0c2e28e3500a6 0x27425085a90bde 0x1d942a584850122)) (q (w 0x3c63d08982813f 0x5fa04fc09f1469 0x5a4558854500be 0x9fc14081c70b16) (w 0x238c09b84911bc2 0x215c30e87430cfe 0x5fe04888d111ae 0x238c2ee81371e69))) (q (q (w 0x14c41d8dbb1582 0x224c25080ab0c36 0x152c04888d1013a 0x20ec1ba81288433) (w 0x5fc10c873f01d6 0x1d9404f80f70ae2 0x1214230809d1126 0x17c23c409f8a96)) (q (w 0xf9455884ad0416 0x17142cd8191091e 0x4bc036831d0bba 0xe9445287890f16) (w 0xaa4471875511ae 0x3c404888d10806 0x1b61ba8b2280bf 0x1cdc520805f11a5))))) (q (q (q (q (w 0x18cc3bc405f86ba 0x224c02f80e10e7e 0x152c2428461013a 0x3d9a02fc09f11d2) (w 0x17e777805f0e56 0xdd446a8b431161 0x49c08f883b1656 0x15242bd814d01ee)) (q (w 0x224c02f82a911c6 0x2741cf405f813a 0x3ae3d18268813f 0x234409b8aab04d1) (w 0x19443ec40f18122 0x318c25884ab00ca 0x4a618e868505b2 0x20ec5ea8b2b1161))) (q (q (w 0x3dc093811f0dc6 0x11ac232857b149e 0x4c446a812908c2 0x22945558d0702f2) (w 0x3ac12e88e90eaa 0x233c07888e30a92 0x215c1b3894d013e 0x17c472855711ae)) (q (w 0x244468809d1126 0x232c098800a813f 0x8043048e6b02ce 0x20ec3ed81f31656) (w 0x215c07b8127023e 0x1de435e868511ae 0x234404e88930ec2 0x2e2a483830122)))) (q (q (q (w 0x15ec54f8b610731 0x12842a4800b013b 0x17c47287610ef2 0x9ec04f88d306e6) (w 0x2c07488ce8017 0x2342005c09f14c6 0x5b202fc09116b2 0xbe238802f0052)) (q (w 0x4d40e485e703a5 0x3ae30b8170813f 0x4a611185c311a9 0x224a0a6c4ef188d) (w 0x1e7408388d309ce 0x235446b88570f46 0x3b2c04888d106be 0xd7c1c289b70252))) (q (q (w 0xa22094c09111a2 0xb9c47441718c2e 0x1a7c38941298252 0x3cc3cd417f943e) (w 0x646056841f1606 0x86623f81270af1 0x5c212ec73d00da 0x20ea134cbe70486)) (q (w 0x235476183cb13ee 0x167417488e284f7 0x2342144c09111a2 0x18da154c09105d2) (w 0xab406483171aa2 0x2394340827d0c12 0x3dc5f382230402 0xe4c41d82b31822)))))) (q (q (q (q (q (w 0x86446b89f7072a 0x7cc04888d10a92 0x235412e81b31126 0xe9c08689b285b3) (w 0x1ec46a3831f0452 0x3b1424988110ac6 0x1a1c13e867d18be 0x152437d826885d3)) (q (w 0x7cc6a882e884d3 0xe44290883a863b 0xc7447282bf023e 0xb641e588b104d2) (w 0x152410c81b31126 0x235c42b82a911c6 0x128446a809111a2 0x4a4467828904ba))) (q (q (w 0x1dec3ae82fc8253 0x23543d58c470eea 0x13bc2eb800a8513 0x4a4005c8db0512) (w 0xe4c090806c8253 0x1b646a83cd0736 0xe542ac87371cf1 0x2e7c59986bd01ee)) (q (w 0xf3446d868b1492 0xacc4728c110446 0xa2646a8a2300da 0xf341ca87371b59) (w 0x1e8c17142a991aa 0x234425f869511d2 0x35dc46982890122 0xf341ca87310e76)))) (q (q (q (w 0x88c316871d1812 0x304415988e50d0e 0x1af446a8a2300da 0x4a447088930552) (w 0x1a9433e82ce857f 0x1c8c2a0862d11ee 0x2d4c4718c8f0abe 0x28a42e8846d08de)) (q (w 0x24446888d710ae 0x80410a820f0d0e 0x3dc090883b059f 0xacc4728289057e) (w 0x288c03682231822 0x235409488e11126 0x1e143cd88e8857f 0x300426f85dd07fa))) (q (q (w 0x19f417486e1026e 0x1a0446b88571d52 0x28a216cc09111a2 0x1ba17ec6251492) (w 0x18b43e389bd0452 0x2dc04787230f9a 0x5b40df80fd18de 0x424514846d08de)) (q (w 0x1dda047c5d103e6 0x1d7c1e5896f0b32 0x311c458869506ae 0x1af404786870cf2) (w 0x57c46a88d710ae 0xafc08482fd0942 0x23e09488e10122 0x82c16d808718a1))))) (q (q (q (w 0x1e240e281bf0d56 0x1e2c07283a307c2 0x30cc1b3840309e6 0x1d743af88d30f46) (w 0x1dd443b88e90e9e 0x235446b885713f6 0x7cc084809111a2 0x4a415f88e10ba2)) (q (w 0x21c0478cd2810f 0x7bc205809e810f 0x23543d58086811f 0x4a470a88e0810f) (w 0x2444688087119e 0x27e0978660810f 0x2de5118c1100d9 0x1d840ee82dd12a5))) (q (w 0x9a418e88e481cb 0x224c13d88b11f2e 0xfd446781b30432 0x235c42b80e511a6) (w 0x21c46a809111a2 0x15240ee857f0942 0x1cb 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,8523538487),(3,145658135095417907623300921830533836619780),(5,117111411540012),(6,1153027619761234080),(9,128657491853445),(10,1153025970762301540),(11,15638241382),(13,128657491853459),(14,128657491853475),(15,7859128208856237539352),(16,100616656592982),(18,468396903785209861),(19,1472735358306844738),(21,1427420573097838296346084012799430890468401202),(22,119989060684458093478871058),(23,97926090784102505085403161),(24,70375053164561),(25,1026941668366319657),(28,1026937276964839561),(29,497711744409979333033210290309),(31,125358554259597),(33,108314177724565),(35,455617249381033367649469497491),(36,6789226074625289551974),(40,57181517660167),(41,13423403111),(42,9445791439210440949862),(43,454896551404675117),(44,454893802491322409),(47,6346134854058461437972),(48,986392784549527711),(51,101716972601368),(53,1825605051164074658084741137432582),(54,815246101561155628),(55,9740205152083120300036),(56,70124818809616195195641989),(60,5010210789351343659607817928736915),(64,756688309946753156),(65,109961968525449),(66,900812294115631236),(67,11543216172),(69,869297543694426149),(71,576530574983028761),(72,12282331180),(74,1062975417483559014),(75,4685770265286538371078),(76,999917329072070758),(77,1148542160934346793),(78,4807495643222139361526742492004500),(79,7969961829224621588503),(80,1823983139865886726),(81,1144045712696524903),(84,14362927207),(85,15369789542),(87,74355837817346209709605008),(88,30239120072723),(89,11678236816),(91,7121258458552708988968),(92,968384432145981542),(93,77380476818273348853997604),(95,141574580498257781551788840026116446011396),(97,140754266390572),(98,117112149655684),(99,1153046863160975444),(100,495452590436704297),(103,102261359853621),(104,97317584879768),(106,66801121495539135792324710),(110,174245674696746135374676017301061806235654),(112,2056421),(114,65289927318518904036622380),(116,2105397),(117,35893517124231020489653812833838096437),(119,542249776545418703551110103044),(120,8117342059400826028057),(121,122610379309214),(122,77375089833013893933596692),(125,71335183677961888196108308),(126,50583239335955),(130,554003234286264358),(133,16779149441),(134,468396903785332753),(139,17181745196),(150,797194311400996872),(157,7674714813513627435144),(158,129207985799332),(159,84023517550922875531362322),(160,10256777044239291965458),(161,959369535638675603),(166,15906725932),(169,328785315336847385),(171,77378373718300618474578066),(172,963857191877664914),(173,963870386419859607),(174,828761848245592211),(183,524944914080121219494433792102),(184,9371927892375014809702),(185,31133049917344587083751430),(186,71335072925416768129892485),(187,55528894341140),(188,576530577600503863),(189,1144008869191016492),(190,977373488116531337),(191,9445804952206466949164),(195,1764747920343815086853295607848976),(197,119989208389033215431745559),(198,139650124816510),(199,7969862727489610219665),(200,77380661420844622611488943),(201,2576029446489474959069758986698756),(204,16845357141),(205,105011883991099),(206,1053962173800874068),(208,120409074008211),(209,9445602264933326971031),(210,131406874599526),(212,8560320691627378376857),(213,12953510041),(214,1062975417752035430),(215,7121271975399778410649),(216,120411020501188),(217,959372835650158745),(218,109963444953160),(219,21269473559892738711398384953412796422),(220,3394471157977940434963),(222,7859114700806605160595),(225,576530574983045151),(226,4722938473011629932591),(227,391843406231576596),(228,4722938474110872969243),(229,574473094970082798742380060808),(231,75565981266202486929530982),(234,9445759906865351401672),(238,17248387116),(240,17047478427),(245,30238650343444),(246,130306759360596),(248,163424709612943488351683543044),(250,9371774751293301792894),(255,135805726679142),(258,9445602261634255102097),(260,122610379309247),(267,64382089111544230095003692),(268,7969952822025367494789),(269,21269514077669317495403102012050554884),(270,8560307181928007909478),(272,69218862391235961693569126),(285,3837377681477190623237),(289,120411020501140),(293,17114562753),(302,65289853477488418620801068),(305,1463728159052103746),(307,810742502202318995),(308,4381532852988369879982242610217062),(312,1153027620029784233),(316,316942876375770539037487734790),(321,140754267357376),(322,96218073251992),(324,7379512875584643047468),(326,96218610196582),(327,100616656707686),(328,628942456698644021242087284862),(329,968384433085505638),(330,3837386691973973581859),(331,819750800968704162),(332,783718705347706983),(333,819752450236145767),(334,819750800901554279),(336,9224353924389826543762),(338,9445881521097854861414),(339,9076856545638803193958),(340,8707678448891731279916),(341,8449568162991865888931),(345,8449424031860602847276),(347,959366236768223379),(349,29140078370836),(355,70126146961678702662951015),(359,33400342377117319811970991222008610836),(363,15287460736651202491602309000133214214),(364,5192722741041908279570205904281625),(369,4990047234985571087472224757047351),(370,69824827342907),(371,17114505260),(372,17115859182048210539405743432115732484),(374,486445391383273517),(375,8449559144798098718866),(377,1062975420436652134),(378,3837197511650619736072),(382,7379472304150770188308),(385,995413729377673420),(386,117110874611861),(388,7416419876731041906841),(390,17114718310),(392,1108011416508842086),(393,17281708413190526589696146536373886992),(396,2097387),(397,9076870068534930620518),(398,2089338279058619450611052665053190),(400,70125372288515545213903001),(401,21762362033678585266511876),(402,257522056647681663110960414726),(403,131403519107230),(404,100067035119783),(405,105014837387408),(406,633896635371543598595803840685),(413,6752269531131325251685),(414,9445876990556903710823),(416,11879686302),(418,2211032737889233837254991509766148),(421,76775238983076559075819646),(422,9445795929614049452201),(423,9445602261634725028000),(425,6789226047682825085001),(426,70125113998062017867710609),(434,4685770264736782557190),(469,5839167508),(470,8449473576405178679442),(473,855785096552431766),(477,3984965149813551693844),(489,116558433640501),(492,1031441425541939272),(494,905329640255856742),(495,815249400700018821),(499,104466155389082),(502,5704687661),(504,70377267748926),(505,262470492258837264976979705860),(514,47834460512281),(515,1153061709118423142),(518,869299194036617269),(533,1153061704890065055),(536,9076843043636752203878),(537,16779018433),(541,9076870068534930358374),(542,5071189251291811713448174310301868),(543,9224389965831564861542),(544,1126006022265561258),(551,89070240825411),(556,108312768168068),(557,109412279795844),(558,116009349562500),(559,124805442584708),(561,1071984267951915110),(569,9445881513952169959611),(571,1053962173867958469),(572,163424709612943488351884935172),(576,1031423831544315944),(580,9076766461001670762649),(581,1026932878649892996),(582,1026937276964839556),(585,179226167279687),(586,179227241021511),(587,179227241136199),(588,118210990497894),(589,14362935495),(590,9076870065234516426854),(591,100067035111527),(601,1153027620029669529),(605,74357535088955371766227094),(606,119311374540937),(607,15638012006),(616,1031423831812808851),(619,869294245227470981),(622,1824016129241743426),(623,463904850170945558),(624,112710814679172),(627,106115422822553),(628,7822288782598394282130),(629,120407396073604),(630,129203489095812),(632,128108474212454),(635,70375053041696),(636,4021867639112643133484),(637,348488360658933377165029631386907336450151),(641,579426064126848921316006887557),(643,454892702174224403),(647,74357018553099709329178777),(650,3984951623619828949028),(651,1148524020603723945),(652,1031423832081375395),(653,255046176679764342656070787092),(654,140750441865369),(655,9076626847212990832787),(658,824258248618221716),(665,1108014716520022118),(668,114912656949392),(671,17614380564840611455486289553618477062),(675,14647120165776485146642),(682,981902380739747986),(684,3837377677628765667349),(688,16577388646),(691,1053968221718880453),(694,2596410900364356922266424044683280),(699,1049464070926041191),(702,8449599696438547783828),(704,3800358072196287201305),(706,1805968741356404742),(713,999917878962077846),(722,864790645600198802),(727,50033483800596),(729,1062970472634286228),(730,2213811968422308904977),(733,128106594902118),(737,15369511076),(742,3984951630217771237382),(746,8560118008751278063718),(754,128108473950310),(756,1143983580289245209),(757,15637749862),(758,12913288357382577635358),(760,2097381),(762,139652943790238),(763,1153061156879179902),(764,67103352950386161659338793),(777,314456719431473752424658894852),(779,16577650790),(782,17114783846),(783,15235047526),(785,125359560679527),(787,8560158544446459527332),(788,9445858991554443149414),(801,135803042062438),(802,140202632290479),(804,131406874861670),(806,16040943718),(807,16040452198),(813,9445795929612371746983),(814,1783450743219552262),(815,131404995551334),(816,7969961829224621981798),(817,842272089854771224),(818,1031442525658071142),(819,70125667499472766603804774),(820,1031441426146426982),(821,1148545463496523878),(822,70730204146705235658997925),(823,1071967224515027046),(824,125907840344166),(825,8781618563517892575334),(826,1062975419631042662),(829,463926292661215268),(830,495452590638030889),(833,1783483732595408962),(836,3726571092053426774024),(838,1876094),(839,7969961824275611672678),(840,163424709428498565612926271492),(841,71938502750000860926165094),(842,140201223004262),(843,140751716917332),(848,15369535590),(856,1067478471247413351),(858,131403183644839),(859,102266796236867),(868,105565264355481),(869,8671014675666288943305),(871,14462427510968596635652),(876,174245674696738706222618857631483460370436),(878,1067479020399493293),(883,130306960695340),(886,38085258972452033805811718),(887,129757741351014),(889,129207046316134),(890,1062977070777794662),(892,9408897942814805246054),(894,8781695138458540515430),(896,77380661420849019315822694),(899,125906229502054),(900,105564458917940),(928,74357387276285060783947878),(931,8191322758109136601190),(932,1153050712794071142),(947,905329639316308121),(950,16845545598),(951,1058473469740974251),(959,609133602681357536389220491319),(967,864790644526317622),(973,1153061708313116862),(975,1031441426146500710),(982,10219793473103403728900),(983,30240126828569),(984,14499438098204019703812),(985,105014166225040),(986,76776013971534028551331966),(987,621509979910967944046393466983),(988,1153027620029784245),(989,1806001730732261442),(990,1765436344710070278),(991,15089733908562725355524),(992,1841997538375368710),(996,316940458487035140954776567812),(999,1837526928123854914),(1000,1769972933713297474),(1001,14757800630218742456338),(1002,125907236135081),(1003,8560081976655523119113),(1008,3252503),(1010,3350807),(1012,9224389968582357172326),(1013,3252517),(1015,262470491963644309505084358662),(1020,70124449807171929561407590),(1022,3959857188),(1026,75566313294082264026914918),(1027,38083487868848175575072774),(1028,89070240825351),(1030,3219781),(1033,3252551),(1034,3285319),(1037,6789226070776260657254),(1038,33551602663466231138893870),(1039,14462819345579271913478),(1040,1159728594007875671700569129997916985918373894),(1041,125908377215078),(1042,14610105065593773359110),(1044,118478198724492468508950544),(1045,576530577466515481),(1046,32039744327097051387052036),(1047,163424709428498568361369796612),(1048,9076766468696171503718),(1050,900808995714924616),(1053,774708206148550700),(1054,756693807639068712),(1057,1144003375592931454),(1059,7896035226495378194534),(1060,1026909785281298532),(1061,1108014715043725414),(1062,963859390498111574),(1064,106114751668377),(1066,609136625364764877852272533606),(1068,1108000969604751462),(1070,125905692598374),(1072,454892702778204165),(1073,30529029805961730265759748),(1074,1031433178601300070),(1076,8707894635969509474406),(1078,810737003167514676),(1080,1108014716520284262),(1082,8449505101601697841284),(1083,17181802683),(1084,6752301057431114416230),(1085,970583681111988267770926202886),(1088,262473817026188621641226010630),(1089,9445858993204851482726),(1092,609136624331711182028036972646),(1093,1148545463496261734),(1095,1026926275069509668),(1106,69822948237350),(1110,69218862391245859177250918),(1118,105563989098628),(1121,1031427131153162388),(1125,3984965150914137309189),(1132,255035597656455968619560566788),(1134,2109620689871344523598971118075908),(1135,990910129817165977),(1139,7416415369282788204646),(1145,3837377684774920232965),(1147,262470491963644302907209203716),(1152,16577470637),(1157,140752253878316),(1159,609131789255658049714836103320),(1160,100617461899412),(1164,1153058950473359396),(1168,1067474622017110040),(1171,125909249466537),(1178,8634121187518869840077),(1180,70125113921492577663877265),(1185,9445845460962875236536),(1188,8117526748223207784580),(1189,15906676780),(1190,32439284260889),(1191,1058473471150301353),(1193,17181671611),(1195,6678482553739794333720),(1197,46732801245204),(1198,74355690229874573739974759),(1199,990909029164671124),(1201,4989873899201702315859107291406361),(1202,29140413947940),(1203,38689020811405656854831124),(1207,9445602259984987791520),(1209,30240126902308),(1210,2109625636493197938334576721207319),(1213,1153050711854579916),(1214,574457377200226675858805620761),(1215,609131789255712101706524459154),(1216,14647012065089696333830),(1217,17181745372),(1218,3984965149811403989012),(1221,1017922379719188582),(1224,905332389907341457),(1226,9445602263283522601104),(1228,102816484417563),(1229,1031445275377049801),(1231,70374113517600),(1232,1876161),(1233,391858252256043033),(1235,8154447287659701805158),(1236,576530579479822367),(1237,30527553908795554704728099),(1238,212945636025510547506212257796),(1239,17181917413),(1240,64080189698028401410998356),(1241,1159778958623154567292196497280771460402561028),(1242,619033495000543447372092186660),(1243,32989040254996),(1244,9408947483511157735574),(1245,55529028624429),(1246,14647012050793696116740),(1247,8449577176790941769861),(1248,5192881228197939864253143849500845),(1249,3984951630217771065385),(1250,1026915284316102803),(1252,819752450236145826),(1253,3984965149814423920681),(1255,16949563708186773108130061673681698820),(1258,8560118005452541993105),(1259,1044961022799421613),(1260,1130522268021588116),(1261,63475173286815285688565907),(1262,454896551270432813),(1263,8449631219985866236036),(1264,959366237774971033),(1265,4058752127205888016406),(1266,8707723487088370548897),(1267,9445602264932320272537),(1268,9076798002144061595846),(1270,262466260354309245034119086084),(1271,576530577466515488),(1272,100065961246871),(1274,106115691405456),(1275,117110337872019),(1276,9076770979996407218326),(1277,17114693825),(1278,972894631594459205),(1279,9224214307852434751632),(1280,954862638146945048),(1281,122607426191521),(1282,12953460894),(1283,1108014715043725475),(1284,1071984268623225001),(1285,101716973527080),(1286,8560262138234951311496),(1287,17614319690375003425671461013129576452),(1289,140200686117008),(1291,101716168220724),(1294,9224480046622352777363),(1295,11879653420),(1296,106115691372688),(1297,106115020038291),(1298,101167217713299),(1299,8191327264458147430550),(1300,5704810516),(1301,70125667436400930001584260),(1302,12550774837),(1303,100617462063273),(1304,959379432719794325),(1305,574473094970082794893887996036),(1308,125906430894243),(1310,4706083584322330994628697533776004),(1311,106114751733918),(1312,120409074065540),(1315,1153027619761332384),(1317,9224480020230516654212),(1318,11879653534),(1320,1058471818124632210),(1321,9445881521096176894135),(1322,56631627382820),(1323,30240126828564),(1326,1153027619828400287),(1327,135802438246554),(1328,11275108392),(1330,108314177724548),(1331,869297542620938264),(1332,7933059333877948137574),(1334,75566940483364826897465493),(1335,534855083523274103454310801556),(1337,101167217877155),(1338,106114550341785),(1339,99517413482644),(1340,140200686059703),(1341,574473094970082794893888233608),(1342,7416419880579332604062),(1344,8707705475438841536675),(1346,7416419872882348507272),(1348,8560118009301034098824),(1349,75566940577960761782321298),(1350,17181925502),(1351,391847256133091353),(1352,17181802693),(1355,1144019862696714295),(1356,15906373732),(1357,114907555790880),(1360,1062977070777671843),(1361,70124745022639900491784337),(1364,70124745022643749386526856),(1365,69822948237334),(1367,4685752250888431747114),(1370,9445602263284059603097),(1371,69219342060636069860417682),(1372,986394433817075871),(1373,108312969625746),(1374,9445795861984151109657),(1375,534855084482621866335315386423),(1377,8560248627436069265541),(1378,8449581680390569140357),(1380,1031440325292630162),(1382,100617462030484),(1384,7010587004609114587238),(1386,8560320698775009304709),(1388,120410819035284),(1390,12953428061),(1391,972888033719558289),(1392,102816686710948),(1396,17181401197),(1397,17181597867),(1398,382838957232390169),(1401,454914145604149284),(1403,3800484172986323378212),(1404,3691397127),(1405,9371909829037633249303),(1406,463904850171019305),(1407,9224241334399142150288),(1408,7932928714643804045465),(1409,9445881521099197046974),(1410,270248416792387625),(1411,32439150157865),(1412,8560320698774203957381),(1414,414377898989232148),(1415,9261256435132012273865),(1416,32439284391977),(1417,60480052568134),(1419,9445795942808658911401),(1420,5704925204),(1422,46733204037682),(1423,5704736821),(1426,1153027619291390103),(1428,328785314934104084),(1429,40134926082068),(1430,30240126902292),(1431,454914145604149268),(1433,3837377677627759034388),(1434,55531042054164),(1435,55531042054197),(1438,9445795861984151109652),(1439,46734143463449),(1440,1031423832416952468),(1443,17249058942),(1444,32989308690468),(1445,125909249663177),(1446,1126015367845797990),(1447,3959857172),(1448,17181581517),(1449,50583374045204),(1450,9371909829040116768788),(1451,137453719101633),(1452,454893802491289620),(1453,47832447000596),(1455,67626139820052),(1457,129205569658982),(1458,129758144053350),(1459,1071965574308085862),(1460,468414498118901777),(1462,30240126844950),(1463,1031424932129742981),(1464,102816485113893),(1465,869294245227561108),(1466,15369273446),(1467,50583239622709),(1468,1031423832416788613),(1469,9445602264933327020201),(1477,905324691513983121),(1478,131403183644834),(1479,9224389968582155886770),(1480,38387896264766051968630826),(1481,9445804952208547651729),(1482,9076798002144061571095),(1484,65289853518012018033066130),(1485,472948712347018595385354674312),(1487,486444290798067748),(1488,270246217769132073),(1489,1026913077574344741),(1492,8560284664479895593158),(1493,9076793500193768792262),(1494,10256772556582583205911),(1495,50583374045252),(1496,8560262142083443769353),(1497,454896551404675113),(1498,70377267748896),(1499,995415926924337330),(1501,140203101831270),(1502,1026915276597567525),(1503,38689463573798571913543697),(1504,125909316288644),(1505,128657693253824),(1510,4501284809600976396314),(1511,819752450236145829),(1515,9224480046622017118371),(1516,1044961020786155693),(1517,414377898519330841),(1519,8412471985915394564120),(1522,995408229403304106),(1523,534855084482626399623435165798),(1524,869294245495906437),(1525,7932955736791659724959),(1526,77380661420849020255346832),(1527,9076843043634604195911),(1529,486445941139071012),(1530,8449410519962276364451),(1532,9408965512754617630815),(1533,31133566426180300218638372),(1534,3800484182882397790244),(1536,423386199433338905),(1540,59380540940324),(1541,486445391383207977),(1544,815242252061605928),(1549,3837170490052855488520),(1551,414377899861417989),(1555,2251600032976984778332598683672619),(1556,1053962173263855674),(1557,140203102052525),(1558,138002400739352),(1560,5839167541),(1561,1053962173263740972),(1562,128657491853504),(1563,60480119693379),(1566,900825484294955033),(1567,1053962173263806516),(1568,140752253780020),(1570,130307833151588),(1571,15906586668),(1573,3800295016303744548899),(1575,22541666254865),(1576,314468810017930061360973086726),(1578,17181671597),(1580,15906586816),(1582,55531042127949),(1583,463926291654434857),(1585,314468810017952583208743059462),(1587,130299040931876),(1588,8412679162495584509989),(1591,5704925209),(1592,1053963823134998552),(1594,1053962173263822902),(1596,486445391383273513),(1597,3837125451857222836232),(1598,5839167513),(1600,609123930057148783290159931400),(1602,70124486763723117422739619),(1606,576530575251464215),(1607,6107602964),(1609,1053962173263708200),(1611,454903697558937605),(1612,70377267486751),(1613,1153058959399805141),(1617,69825095966746),(1618,4722938472459994865684),(1619,137454323204269),(1620,17248551038),(1621,2105470),(1622,5704802324),(1623,576511335006248992),(1626,9445858991004687310980),(1627,7084364968207005712532),(1629,106115154485396),(1633,468400752277372933),(1635,106115154485412),(1636,486445941138989091),(1639,21103644626023769412527744235839275014),(1640,138002400968756),(1641,15905620012),(1645,16845996224),(1646,1062975421308764229),(1648,140752253550616),(1649,17181671643),(1651,1108009767241474229),(1652,1062975419295498403),(1653,98531291685284252786163750),(1655,3837170491702391414819),(1657,120959232442408),(1661,12214222855),(1662,6174711875),(1663,99517815881782),(1666,1819481190579929104),(1667,576530578674245687),(1670,3837377677625946963973),(1672,257510570782376071020819980296),(1673,116558433525781),(1674,3800358068347996520473),(1675,486447590608248900),(1676,33551602663466231138893873),(1677,499956736397221924),(1678,609129974833834379752808161348),(1679,70374918447127),(1680,481942341511651369),(1681,125357748199527),(1685,9224480046622621212819),(1691,1031425481885515820),(1693,3984965149814021595204),(1695,7896021708000048857174),(1696,576530579479969879),(1697,8707894644217054699668),(1698,837769590276005924),(1699,14499438109751106387972),(1701,1053962173263970376),(1702,207996898847158477818741964804),(1704,22542136057861),(1708,17181401261),(1709,100066363891861),(1710,4990007617582793221878388376150036),(1711,4685950428514630565959),(1712,954853840913604754),(1713,842274297536159913),(1714,128654404575399),(1716,212947450041573385342862540804),(1717,2109625640120602663034315274764292),(1718,9445881521099733590183),(1719,14290539729910203940206604704790134788),(1720,9445858994303288934424),(1721,7859258841836089974932),(1723,102816686710932),(1725,990910679572963476),(1730,17181769957),(1734,7859150744447635071034),(1735,17181802707),(1736,140751784067130),(1737,576530577466515536),(1739,17181663445),(1740,71335183677961896250147016),(1744,40135731519513),(1746,959382182840967301),(1747,576530578674532443),(1750,16779149505),(1754,990910679707459780),(1755,51682885673030),(1756,828761849185280169),(1760,8560118005452541960325),(1761,121501739794452),(1762,3984965149811873849380),(1764,1112507869512106132),(1767,2089180),(1768,118779396995073917778444292),(1769,119988322720105807885680644),(1771,1764780107087473812536668566265862),(1775,99517815881786),(1778,32989040255012),(1780,17181745316),(1781,4058752127206357917737),(1785,70375052550153),(1788,17181802715),(1790,17181917419),(1795,4026966035),(1796,572011034249224245),(1800,5071211538142560840257239671783586),(1801,864790646271262852),(1805,572013781484757033),(1806,5704745013),(1809,50583239565348),(1813,1148555360443310255),(1819,1067478470241067140),(1821,104466155479194),(1828,68916741670855888258367620),(1831,7896030720696392024215),(1833,9445809455258419200176),(1834,9076626847213796245663),(1836,468414497984487432),(1838,999917328065290387),(1839,36876296268389996135145517),(1840,55531042054169),(1844,140754267496677),(1846,1144042962843959422),(1847,140754267496621),(1848,8449581680390569533588),(1850,824258248953725061),(1854,14765531309),(1855,3959857177),(1858,38552236802006370351273841550741864580),(1859,74356059205296692592320662),(1860,12064494896574430781444),(1862,15571132609),(1863,1153058958191542326),(1865,990891433756827685),(1866,34636696854536),(1868,576530579479838767),(1869,8117526766917120196756),(1870,17181794524),(1872,8449599694786998206597),(1876,3837377677625947004933),(1879,1053963823135244342),(1881,7859128216003466666008),(1882,17181917389),(1885,54429986775078),(1886,1026937274548166740),(1887,1026919682362122292),(1889,106115020169379),(1890,30239120105491),(1892,8707894648615906992292),(1898,15839494331),(1899,9076667383459068944550),(1900,77380661420849021799080155),(1903,3837377671030823256069),(1904,1153052362061488329),(1906,32988905898009),(1913,125357748199465),(1914,1053962173935091798),(1917,1144042963045359742),(1927,7416487432919978786868),(1928,4685752250888431706147),(1931,619044377030187124733630783666),(1934,1053967671761666148),(1936,1053962173263577112),(1937,463903200232415267),(1940,8707894651364685750405),(1941,9445795942808658911377),(1944,8560226109437932511365),(1948,9445859000902104072370),(1950,9445881521097653518526),(1951,9445881521099733713074),(1954,69824827531334),(1956,15906586724),(1957,102266795630643),(1958,125356808290357),(1963,864790645130338453),(1964,9445795925764081000593),(1965,125909249630372),(1966,1067481769178464308),(1967,17114808493),(1971,16779092188),(1987,1026926279700840485),(1990,16949563708187679802494784191038799876),(1991,9445804950007443751057),(1992,864790644190036005),(1994,864790646271131780),(1995,17181745353),(1996,148380393990240405582996430886693528190980),(1997,70124486700650727842684965),(1998,9076770979995400216723)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2481343 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x234c4a986e710ed 0x39412e88cf07ea 0x338a072c1dd010e 0x31e4458412983ba) (w 0x234c71d84e7119e 0x3cf435e88e90806 0x4a42de89a70eea 0x2444688f9711ca)) (q (w 0xff407281dd11aa 0x100c46941298ebe 0x2444688761151a 0x6fc6238774837f) (w 0x17a094c1dd0252 0x250a02fc8e1022a 0xf343ba8489087a 0x22c402f88cf0eee))) (q (q (w 0x23547cb84e711ca 0x17e3b080e503ba 0x29ec10a80371075 0x185c24c84bf10aa) (w 0xa7c57e80e50122 0x1b45118c110566 0x234c1b383f5119e 0x244468812900be)) (q (w 0x239202fc08711aa 0x14ec04f41299f2e 0xb640f98c6f02ce 0x224c09481090942) (w 0x77407288e100be 0x30442a88be6813f 0xf2c4878393072a 0xa820dfc4990c2e)))) (q (q (q (w 0x1cf42a7855115d6 0x1f4519420b8ec2 0x27c4007838115fe 0x1d84105866112fe) (w 0x6fc46783f511a6 0x24430b84990b76 0x4a4312808711aa 0x22c40ee80e500be)) (q (w 0x16dc5ca407d813e 0x7cc2ed873102ce 0xf2c3bb8eb50726 0x6fe470810911aa) (w 0x287c0f8869f0fad 0x215c6b582730502 0x234408484a111ae 0x233c1178c6f0122))) (q (q (w 0x11bc04f88b1037e 0x19e431682230c56 0x224c094807d0c12 0x39447081dd00be) (w 0x1f43af8c4680fb 0x1e8c3e4407d8d7a 0x1dec2e38a8d03e6 0x159423787750212)) (q (w 0x42403e877b0b8e 0x23840ee8129013e 0x1f602f889301ca 0x14ec39a8dc30eed) (w 0x17c449810900fa 0x17e07288e103ba 0x9e45ac88610f91 0x1744087835f0f46))))) (q (q (q (q (w 0x236434a407d83e6 0x234c514836708de 0xff45098417016a 0x1e9c3ad8f3d0252) (w 0x24446888d511ae 0x23842d088930212 0x236204fc05f0b3a 0x1d1c17483230812)) (q (w 0x14ec39385dd0182 0x1804302812f0052 0x59c0b68c6f1452 0x23a43d18279011e) (w 0x174408481f3013e 0x15fc25088d710ae 0x1684449859d11c2 0x17e04888d100be))) (q (q (w 0x44748cd313f5 0x27e05b88d4811f 0x14f404f89a31125 0x3b0c1e5821711c2) (w 0x235404888d1053e 0xe9a05bc05f11c6 0x151405e805d105e 0x162c0b381690e4e)) (q (w 0x2382072c137038e 0x39444981250756 0x234446b80b71162 0x3dc02f88e30122) (w 0x20ec16788e4816f 0x48447082230566 0x2354092806d1446 0x351c0c3406d81ee)))) (q (q (q (w 0x5a440880bd00ba 0x146c0e3849502ce 0x1b4449808f026e 0x234446b88571162) (w 0x238c25088d50122 0x1b605b80f700be 0xa7c04f8b5b1125 0x24446880f700da)) (q (w 0x3042036c05f11c6 0xf2c5b9839506ee 0x1be4619408f853e 0x1764139827d11d2) (w 0xe9c55585d70af2 0x4dc6eb88e101e2 0x238c25088d710ae 0x234c04888d100be))) (q (q (w 0x22c439e835d1aee 0x27141ca83751576 0x34dc46a808f0736 0x302434a408f80da) (w 0x415488e90d7a 0x88c472808f1126 0x17c471839b1a6e 0x24446888d500da)) (q (w 0x234420288e080db 0x224c173808f8122 0x238c46a806d079a 0x244468817b00be) (w 0x234a036c05f11c6 0x175c1fa8c3308e6 0x1d6c4fd87771d6a 0x234400088e90f4e)))))) (q (q (q (q (q (w 0x238c04388d50122 0x27e03688cf00be 0x234c20b8a5f0f31 0x176c1fa85bd0b6e) (w 0x3e3205bc08711aa 0x3ad405b40bd8bbe 0x66403688cf0eee 0x23a43d3809f11c2)) (q (w 0x244468800111aa 0x2c02fc05f11c6 0xbf43b080c28017 0x45404383f511a6) (w 0x1eac02f800b11c2 0x1e84061406d91aa 0xbf4472827901c2 0xa24449808f0212))) (q (q (w 0x2c470806d119e 0x24446888d710ae 0x323c47b400b80be 0x1b63aa82e280bf) (w 0x21e3b080e11259 0x23e475800111f9 0x22ca048c75d1cd1 0x4454409f9816)) (q (w 0x11dc2bd40b7915e 0x30e39a875d0ebe 0x1934072cb930a71 0x449f40f18e92) (w 0x3c444f6410f928a 0x4a61fb8755179a 0x1a142338cfd0a7d 0x369a0b4c6c10d7e)))) (q (q (q (w 0x1a14479417b8bc2 0x1afc36087d0830f 0x71e33188ec837f 0x16ca0eec7ab04e1) (w 0x240a0f8c6bd08c2 0x63445789311cfe 0x7741e28a790356 0x85673f8f4c8417)) (q (w 0x111c2268421147d 0x1f3c10087be842f 0x43e0878906845f 0x29d420f83430889) (w 0x189a12ec3d1042e 0x27e41528e2b053a 0x13ac095845b0ade 0x9741258ec30eb6))) (q (q (w 0xe3c1bb87310f4e 0xb2c501879884e3 0x370401a8a131ada 0x1cc41c7827100e2) (w 0x85c3ad8a531ab6 0x69476c40358f4e 0x2a8c14e873f0bb6 0x292c509841f01da)) (q (w 0x14447618f3f14da 0x92c3ad8a5313f6 0xe4c12c87a7042e 0xa745514035806a) (w 0x3b0c28b8a13083e 0x1e9c10b875b14a6 0xddc22d866a80e3 0x2dcc1ca82590e76))))) (q (q (q (q (w 0x3b0c038861d006a 0x1c62ec8b56806b 0x2a0d2c6c71eb9 0x14d438d421786a2) (w 0x207c4178dd084e3 0xd3c005427b8816 0xa8607086288513 0x184413b881519d5)) (q (w 0xa960a089ad0fc6 0xaa674c80310f79 0xace1b38403155d 0x1c8438f802b0b0d) (w 0x178c6a0817b0f1a 0x152c36e8ec88057 0xb3e544829c857f 0x117a12bc2570015))) (q (q (w 0x19944b842d98c3e 0x118a16dc993132e 0x25b44c78499061a 0xb7634586771776) (w 0x116a171c9d70015 0xb9e00e80130036 0x15342a585111515 0xba6738857d0e7a)) (q (w 0x118a127c24f0015 0x14cc32686170936 0x1b5c4f2844485fb 0x19dc746432386a2) (w 0x1a5c3d182788687 0x1eac3bb8f390bae 0x1264399873b08c6 0x25644c78617043a)))) (q (q (q (w 0x19dc02783431de6 0x1a2c34382dd05b6 0x3af216dc27304fa 0x1ddc2eb85c717b6) (w 0x2ac47f87ab1e72 0xa7c23184310e66 0x263a16ec6870cee 0xd0e3438ef30932)) (q (w 0xd0c10e873b05b9 0x19dc7468ef3131e 0x159c15042dd8d0e 0xb721a7c9830d42) (w 0xb6c139827d0546 0x261c68980fa8547 0x260c36888230b8e 0x25ac4c788fd0f56))) (q (q (w 0xb6c151872d0c2e 0x9f4343868b0cee 0x199449b40fb82be 0x1a1c4a0868b127e) (w 0x3ee139827d01f6 0x52c03a8a0d0165 0x199c30f864f1092 0x185c10e84631f3a)) (q (w 0x22ac4c783430b42 0x52e34386771de6 0x3a447a8a1d10e9 0x2dd43508045069e) (w 0x1994218853301c2 0x24fa022c0ab0c2e 0x52c0228d850f56 0x19dc13e827301f6))))))) (q (q (q (q (q (q (w 0x3a344a240458d16 0x222c022800101f7 0x9f405582730cee 0x18743d487008297) (w 0x9cc44587331282 0x3bcc343867704fa 0x44cb42a38296 0x1a1c022814b0546)) (q (w 0x7240e181d2808b 0x52e2f3840b1a3e 0x1ab2030c41500c1 0xe520e1c6e505a2) (w 0x31c20e4c393060a 0xaaa0e9c9830122 0x1534062849b0e82 0x329c00542a38a92))) (q (q (w 0xb4662a800a8557 0x2c2216dca730015 0x2a132c26509e2 0x12fc37e426184c2) (w 0x64c06e838485bb 0xfd405a83870222 0x3a422283fd1442 0x213c44e836106ae)) (q (w 0x22bc3d181dd1132 0x64e44d83c514f2 0xa7c65d89f7003d 0x64c44a401f878a) (w 0xf7200fc89b003e 0x74a0c9c7ab067a 0x1ff2182c89b0f56 0xc16182801f17be)))) (q (q (q (w 0x32ec1df8a731d65 0xc1644d8305112a 0x3acc2b58a0718e1 0x22541b88cbb19c2) (w 0xc1400583f7160a 0x7c448889b0f56 0x7c5338898803f 0x1cfa00fc5571136)) (q (w 0x28a2182c0c506fa 0x268444d433d88c2 0x88c5cd859286d7 0x178c57980531152) (w 0x22842d580490bba 0x1d540c980cd0f16 0x22bc1fe8a210f46 0x17440068a79088a))) (q (q (w 0xf140ee83571132 0x226c3d5801f114e 0x22520c9c36b1156 0xe061118bdf198e) (w 0xe2e2e38e23114d 0x225466387b70ee9 0x302435e877b0716 0x45459e438f8f56)) (q (w 0xe2c3bd43918d7a 0x3ba1c5c89b0f56 0x11bc236860b0206 0x18b466489851e42) (w 0x1af436386d50c62 0x229c427889d0716 0x1dd2077c8910d0e 0xd4436b89c1185a))))) (q (q (q (q (w 0xefc3dc8a4702de 0x1eac1c780ef112a 0x22ac0c983811136 0x7e00f889b06d6) (w 0x39f2077ce6f1ae1 0x1b7c3d58351065a 0x1d84616875d0207 0x14fc0b48d168327)) (q (w 0x15921b5c68508ce 0xb5447b846f0226 0xacc7888197032a 0x213c44e85d1179a) (w 0x13cc07088ab0e9e 0x1d6c4578403185a 0xfdc00f889706ce 0x64c00587611132))) (q (q (w 0x229c6388ce08327 0x64e3ae87ab0326 0x27dc759895716e5 0x1dd20cbc3cb1d86) (w 0xe063d58ce11242 0x2824448438b8326 0x1d1c2cd8e1b096e 0x1e2409786e10976)) (q (w 0x1e8c3be80b71556 0x7c44b84030eaa 0x176c2db877f0b56 0x64c3d58ce11d6a) (w 0x1df400f8897016e 0x1eac6708eb50606 0x7c44b80b70326 0xc0e1c580b78efa)))) (q (q (q (w 0x7a0cbc1971121 0x3ad42ed438b8ac2 0x1cac0c9438f8eee 0xfba1cfc9af0327) (w 0xe861b98ce70c46 0x302c44880670069 0x2dc45787950dfe 0x1b5c00583a11132)) (q (w 0x175c2db85b90b7a 0x64c3ba86bd0eee 0x1b1c79040359156 0x1eac0c98eb50eea) (w 0xbac3d58d58816f 0x339c1f78413043e 0x13bc0c98373176e 0x22ba10fc5bd0b72))) (q (q (w 0xe7c01a8303080e 0x87c44c85b70326 0x2dc0c984330f56 0x2c35e8c0a806b) (w 0x22643d58d590eea 0x2d4a05bc1931c36 0x3bc1cc88a701ee 0x302c604800b0446)) (q (w 0x1d0c35e85c71152 0x22bc3d389fb0496 0x64c4d088ab016e 0x46205bc0350e62) (w 0x46601280b10f5a 0x226a10fc0b11add 0x30ac44d439f816e 0x2c1c201800b115e)))))) (q (q (q (q (q (w 0x3421d0c35f15fa 0x1e9c22384450856 0x74c0db88a681a3 0x226c3d5884f113a) (w 0x22bc3d1840902f6 0xa7c1ea889b01a2 0xe9c0e683fd073a 0x22641af8afd04fa)) (q (w 0x225433e88ab0742 0xc5423c40d1873e 0x58c0b080251a22 0x34546618d6882c3) (w 0x37ac0b08b2a82c7 0x18120b0c27d13c6 0x7dc296894115ba 0x278c4ba800b02c2))) (q (q (w 0x313a0e9c67d04fa 0x20643d887c1004a 0x2d4429c439f9022 0x334c05a87a10e36) (w 0x25d40b081d30aee 0xc541cf84930942 0x4d43088163066a 0x19f432c804d026e)) (q (w 0x37ac4f18c370192 0x9f4340829f1d8a 0x284682416181a2 0x1a0409b89e28143) (w 0x13405041d384fa 0x39621d0c315026a 0x88c4a583a119ba 0x124c034858112ea)))) (q (q (q (w 0x18440b18315073e 0x37ac02681350c0e 0x278c61b80c90cb2 0x58413e86811d8a) (w 0x14a068c0d103a6 0x15243a189f91ce2 0xc9c0c841618b3e 0x111c2228a7503f2)) (q (w 0x1d6c3d3824b079a 0x19f4068894102c7 0x6463408deb07fa 0xfa410880411091) (w 0xdcc5118ae11aee 0x25044968087079a 0x3440c889971c36 0x1a046f583fd0cfa))) (q (q (w 0x167c0db89888323 0x10244c785dd0bf2 0x40bd8e1b0f0e 0x30dc06889970f46) (w 0x9f44f181cd009a 0x1a046f580c90e3a 0x6de33e819111fe 0x3d241ad82711e39)) (q (w 0x2c0c4dc8bed0de2 0x15dc0b9898f0e86 0x1e9c3ad829f12da 0x9c623d8cb483a7) (w 0x14dc03d8f1d098e 0x26e45f686f113f2 0x1d6c3a18b030b42 0x3cc6e7407b8f4e))))) (q (q (q (q (w 0xc9e53a81f90c8a 0xcd41a88bbd0559 0x74c03d83270892 0x1ee3d3827d0d02) (w 0x4bc0268c3701a2 0x9f432c848f13c6 0x23fc3408deb07fa 0x25040db867d0322)) (q (w 0x6de4d081918cfa 0xdcc48e8e1b1951 0x74e0708775075a 0x4204802d0cb9) (w 0xe641118cab021a 0x3d5c0e980d906ee 0x1dd40af827d0d02 0x159449e402d81c2))) (q (q (w 0xeb423080f7024a 0x641ba825119d2 0x2a643bc85c7005a 0x3440db88ef01c2) (w 0x278c0e6804d0cfa 0x1c943408deb04fa 0x24da00cc1910192 0x88c2e181d39eb6)) (q (w 0x1f7c09f8173070a 0x26dc05880250f62 0x30dc068815f0032 0x9f434089e3009a) (w 0x32430887250c0e 0xc5405040198322 0x2472050c2ad021a 0x386c183802d05c2)))) (q (q (q (w 0x3a4655870f11de 0x88c2e18de90c7a 0x13406886d30142 0x37ac13e89e3039a) (w 0x32439286070d02 0x4b2016c00b0322 0x2860c2844300b6 0x88c0c885c311dd)) (q (w 0x24f2096c02d0462 0xe641e681251632 0x22f2193c3751472 0x3440968327036e) (w 0x88c0c880c90e46 0x1a044f180db01b2 0x32ac6f4412d84fa 0xdcc1e6891d1c36))) (q (q (w 0xc9e0908b790736 0x34419381b711dd 0xb411882230322 0x3440af8d6f025a) (w 0x1a044f1804d186e 0x324308872504fa 0x74a068c02d0466 0x88c0688173036e)) (q (w 0x181c4f1804d186e 0x1a0413e81910192 0x1341fb880681a3 0x6401689e3039a) (w 0x3441568315021a 0x4b63408deb04fa 0x318c25285d30a01 0x5ec3c384930f9e)))))))) (q (q (q (q (q (q (q (w 0x206409687a30002 0xc5417c82f70f82 0xbd406882ad021a 0x196461b8019005a) (w 0x9f44f181cd009a 0x183c38e86811bd6 0x37cc32e40198192 0xb666182b1137a)) (q (w 0x2fe11c8025017d 0x277a064c69711f5 0x87a068c7391b4a 0xd7c1c289b7046e) (w 0x276436682e8825b 0x88c07b86411b92 0x5ee23e8385136e 0xd7c09682270709))) (q (q (w 0x64619c86ec825b 0x3ad43ba86c71cd9 0x17a434b41b7951a 0x2a343bb81b70bae) (w 0x22bc73f89031956 0x111a0dbc27d114a 0x1ddc1ea80f303b6 0x2de14f839d016e)) (q (w 0x7cc30085c70495 0x2c0c3cd85dd016e 0x64370875b0f4e 0x6dc1b38afd07fa) (w 0x24fc6558b02816f 0x226c54b81370eb6 0x229400c86e1016e 0x2bf41fe827d074e)))) (q (q (q (w 0x115c32b40b786ce 0x312c10d41b788a6 0xe6c0f48223055a 0x3dc01280b10142) (w 0x2bf41fe839d19f6 0x6dc1b383a7025e 0x2dc1e6868104fa 0x20e42f68030839b)) (q (w 0x2eb43f187e10b0a 0x74e5a98c8f0abe 0xf340fa800b039a 0x2c442e88b1f1206) (w 0x10041ce8cfb074e 0x2bf454b80b702be 0x73613e88a506ce 0x171c19c811905ad))) (q (q (w 0x88c2bd82ad1896 0x2841cd8abb03d2 0x288c39e83750016 0xf340d981f5024a) (w 0xe7467d8b111206 0x6dc1d3812f07fa 0xd9c57e8a9702be 0x28613e88a5131a)) (q (w 0x25c430c85a302f5 0x265c0b980e10f6a 0xfd411c800b025a 0x263405087fd0462) (w 0xe7467d88a5039a 0x1a0413e81b706ce 0x1ea050c0b702be 0xff41ce8cfb1856))))) (q (q (q (q (w 0x6dc1d3812f15fa 0x15e203dc68104fa 0x329c2d1847d057e 0x1ec49e8941126e) (w 0x15fc0b980a90eb6 0x2c1c3812d01ee 0x8c41fa82230472 0xd9c1ce8cfb0ffa)) (q (w 0x2dc0af827d036e 0x209203dc6810142 0x8944de802d0672 0xbfa054c4010466) (w 0x1aac35289bd0046 0x312c5df8191104a 0x4e405482ad055e 0x1e6c58185dd11fa))) (q (q (w 0x6437081630f4e 0x33ec1d388a51622 0x2bf420083fd073a 0x1a0413e81b706ce) (w 0x8e050875b016e 0x32ac69085f11281 0x46600c86810322 0x4e43988bf90059)) (q (w 0x3e1c0b0893f0732 0x4641568cef0446 0x9f4340829f024a 0x1d6c09780190dc2) (w 0x8c477893d0016 0x2294588800b07ee 0xff41ce8cfb074e 0x6dc1b38afd0802)))) (q (q (q (w 0x28403d868104fa 0x1d6c7af4023816e 0x8e01180a1005b 0x2a44128c4b1379) (w 0x32ac3cd40318062 0xff445286e10bba 0xc413e836715fa 0x94058802d0016)) (q (w 0x6401185d103a6 0x33ec1d388a51622 0xd9c57e8401073a 0x57c340827d036e) (w 0x2122011c0a1016e 0x8445c402d8432 0x11642bc4031920e 0x2e45618a2a80f7))) (q (q (w 0x20c424c807f0b76 0x2fc5ac40a18c2e 0x2a61af8af904fa 0x2a05bc7a704b9) (w 0x7e453740bf85be 0x2c7208cc3d1015a 0x167c075412d86ce 0x403e40eb8a92)) (q (w 0x4e6540800a80fb 0x19720b0c3cb1aed 0xce419b89bd1d2a 0x345460d823309be) (w 0x9f4034858112ea 0x1e140e8840e82c7 0xd9c32b84931802 0xc7c40188110e4a)))))) (q (q (q (q (q (w 0x11e419c882082e7 0xc7c0b983a7026a 0x9f476282330f62 0x4dc249417b844a) (w 0x5ec75d83a90cae 0x8cc11287b11022 0x5ca0bdc27d1d8a 0x26cc26f83a71a8e)) (q (w 0xabc0868d1b00ba 0x3b1400c816302f6 0x31ea02ec27d0d02 0x1d841f4406380c6) (w 0x157c39189ca82c7 0x5ee129800a82e7 0x2a0e6c25f0015 0x91c00541d1849a))) (q (q (w 0x7e612a800a83a7 0x2a10dc6d70015 0xc1c005421f861e 0x89e178826e844b) (w 0xbaa119c30b0015 0xbc4135423785e2 0x92e1a4800a848f 0x2a126c2e10015)) (q (w 0xbc451e4253867e 0x97653b800a84ab 0x2e3212fc3410015 0x2f94005426b85e2) (w 0xac673e800a84df 0x31a215fc2f11779 0x2f6400542df85e2 0xba66b1800a85c3)))) (q (q (q (w 0x3592175ca510015 0x36e400542f585e2 0xbe65bd800a85ef 0x2a0d0c2f10341) (w 0x230c00542ff9682 0xc2e517800a860f 0x1ad2187c85d0015 0x1f54005431585e2)) (q (w 0xc9e6ac800a863f 0x271219fc2f11f0d 0x1e7c005434185e2 0xd46383800a8693) (w 0x2a1cfc9010015 0xbc421e43a19cde 0x5be178816e874f 0x99a0d6c1ad0015))) (q (q (w 0xbc4336426785e2 0xea628c800a85e3 0x2a1f0cbe90015 0x28b400543df87be) (w 0xfa62fb800a87cb 0x2a1fdcf290015 0xd3400541f583ea 0xcb6196800a869b)) (q (w 0x2a191c3230015 0x40c00540ef81de 0x40e1a0815c8017 0xe820aec1d11575) (w 0x73406243a18eba 0x101e0928eb28803 0x100612e84010731 0x7460e681d10189))))) (q (q (q (q (w 0x19020a6c14d1785 0xf7a204c2611296 0xf7e45e891d06e6 0xf341f08ddf0729) (w 0x157a1efc25d07be 0x2502205c5410202 0xb8e33b868705c6 0x1f4a207cd1f0549)) (q (w 0xec71b40df81be 0xee0528f591322 0x35a167c2cf0591 0x214455a40d78396) (w 0xd6c4fa41cb888e 0x3b920e5c1cb156a 0x105e118841387f2 0x1a344cb82390719))) (q (q (w 0x77448d441b820e 0x41c73f89b71262 0x106e4a2841b119a 0x108e10d8a8d0ee9) (w 0x106e20d80e907f2 0x1a444a28cbb1235 0x2ca40a9816b01ee 0x1a1c031896100d2)) (q (w 0x10960c688cd046a 0x1814363875d0215 0x13cc2e984f51cda 0x264c4e785df07e6) (w 0x26344b0888d02e2 0x240c0c688cd0bd2 0x59a085c9710836 0x3dc2ce891b15f6)))) (q (q (q (w 0x1d7c56c81b1136a 0x10944b8810b0a96 0x332439184611aa2 0x1a1c69089cb0c62) (w 0x17a44c68c0b046a 0x106c481818d119a 0x109e2308a548217 0x1674121857902e2)) (q (w 0x177c41441718a92 0xbc1f9880d0b96 0x4cc07c81668857 0x4ce2ef89ce81f3) (w 0x18bc46e87230c1a 0x3e4031842b14aa 0x258444681711326 0x17a44c682350d0e))) (q (q (w 0x25c40c688cd1aa2 0x23dc52a813282e3 0x4ce07c882d1a9a 0x15d439f86211df5) (w 0x295448d84610e96 0x15242ce8a69063a 0x8041ba81331326 0x47c0b38843025e)) (q (w 0x5c407b81270eda 0x8d44b0888d12e2 0x17a44c686bf0d82 0x634466810b1aa2) (w 0x3544212841b1206 0x106c481818d119a 0x42c34689968217 0x4ce65583e88217))))))) (q (q (q (q (q (q (w 0x63446685e9131a 0x42e085841b1206 0x5c61bb811f05fd 0x27a2085c1f30215) (w 0x32ec2ee8ef50ade 0x258c63a860113de 0x116c3d18c350b8e 0x176400e80130036)) (q (w 0xf2c17b42ff83e6 0xc0c17f82f79926 0x36442ec8c350366 0x2a34395873705a2) (w 0x86c3ba875d0ebe 0xbde00582f687d3 0x22e461a8a1f0659 0x1d7c39b82d105ee))) (q (q (w 0xbde10d87750eba 0xa9449f85dd0e8d 0x3f43008613025e 0x3294627816716a6) (w 0x4240f98ea9126e 0x247417187a3167e 0x106e2e389411266 0x6c4b184e918e9)) (q (w 0x2c614801d0026 0x1ccc168815f0836 0x1d7c546872b0e6a 0x45c1f480c70eba) (w 0x106e17b821b0eea 0x1d7c168800b0bb5 0xfa410d87750eba 0xb6c7ab8394884b)))) (q (q (q (w 0xf0c36c89068857 0x70411d840b0856 0xb8c3d1832d04be 0x24cc433891d1282) (w 0x106c212889b186a 0x1d741f480c705ee 0x1ccc39b8a8d0ebe 0xb443ba85c7022e)) (q (w 0x10542fa40c78436 0x1cd42a781e107d6 0x7862cb85930e7a 0x29d420c82530889) (w 0x20fa129c3c70512 0x2b2212fc6c309ba 0x331c65d843f01da 0x23da076c0ab01c2))) (q (q (w 0x20c451540bd817a 0x2e62dd807f0172 0x1bba168c54914d1 0x153456442e39296) (w 0xfa634f8f8e85ef 0xfae1e88a0b1165 0x105606782390ff9 0x31a20cca8d1bf9)) (q (w 0xf340fa441b864e 0x109608588ae83eb 0xa42219c94503ea 0x2d52148c3cd0b46) (w 0x91c095820f1602 0x1041a080f70ba2 0xdc41df8cc71976 0x155c2198945031a))))) (q (q (q (q (w 0x8ec50786308257 0x16b44d5840b1a42 0x1af436383671cda 0x1dd475a89310b8e) (w 0x6643d581cb0eee 0x8d43438961111a 0x22bc1e6818d119a 0x2514095891b0216)) (q (w 0x2512095c9970866 0x1094095898d0522 0x1eac20c8efa8257 0xdd41cd8abb12be) (w 0xf3451181b3024a 0x25144c6810b115e 0x1dd435e89c28523 0xa440cc812b12e2))) (q (q (w 0x1eac0c688cd132e 0x17a4457412b928a 0x2514148812b03ea 0xd2a095c18d119a) (w 0x109409583cd1446 0x14744a2412b928a 0x240c08580e9115e 0x3bea085c91b0256)) (q (w 0x24607087770122 0x15844028ad50545 0x21942f2828f0156 0xd7c4ee8132831b) (w 0x666085812b1206 0x240c0cc83f90265 0x4b449841998256 0x240c07489450966)))) (q (q (q (w 0x6644c6810b0256 0x7d60748d848333 0x6644cb869b01f5 0x2e630b80b881f7) (w 0x15346b941998b42 0x47623e8ab7023a 0x4ac48180e90121 0x265c02c81328123)) (q (w 0x42c09589030122 0x42a02cc0fb119a 0x3ec46682311bca 0x240c1fc812b1206) (w 0x2d6408540918256 0x240c08a80fb119a 0x16602c898d0256 0x265a048c091022d))) (q (q (w 0x1665a3809100b2 0x1092048c0e10555 0x92c226405980b2 0x42e4c880b281f7) (w 0x126405c850f0a05 0x1fc34f86f30c2e 0x3cc41cc40b98b42 0x13242d0817d0102)) (q (w 0x231a08bc499098a 0xd6c37081170056 0x13cc282871b0e22 0x1d7c3b88c931522) (w 0x22fc45d87370eba 0x291a08bccf30f46 0xa5a095c41b02de 0x1c1437e84630c3e)))))) (q (q (q (q (q (w 0xe62099c499068e 0x55c1bb834101ce 0x2eac3a385a10266 0x446386170932) (w 0x16dc2dc812b116a 0x33cc08b838f0eea 0x155c45f841b1172 0x16434a88b8822f)) (q (w 0xe5a08bc8bf022e 0x3dc1d541338902 0x92e07b8b3482df 0x6120b4c1690b99) (w 0xe20c2c189097a 0xe626284cd04e2 0x49473882f70351 0x6a610e88c68313))) (q (q (w 0x1cec14685eb0875 0x2c32138c64f0e62 0x3712148c10907f2 0x692151c23f07f2) (w 0x8d46638bf312ca 0x1af44c58c93048e 0x117c622821b0da2 0x4c00e801b08b6)) (q (w 0xafc6a242ab8daa 0xbde08485ae857f 0xd2e30586bf0c59 0x23221c7c21511f9) (w 0xd121d5c6790d02 0x19e4447862b0482 0xd1643389330c12 0x23da151cebd0545)))) (q (q (q (w 0x26f2169c2d305aa 0xdb61b7836d192e 0x262204fc09f11fd 0x23ea151c8fb0546) (w 0xa521b7c109020e 0x348447b42958c22 0x26ac2d7840b0833 0x28a4063846f08da)) (q (w 0x21cc34387ab0ba2 0x31e1b383db128e 0x22fc06389a112d9 0x5740e88578818f) (w 0xde4208801482bb 0x94c73f838a802b 0x1eac340892d160e 0x1eac00a86871282))) (q (q (w 0x3af200ac6871282 0x16842ce88ab00fa 0x2db4496812f03c2 0x263c1a18617114a) (w 0x5448b80450002 0x25b43408059053e 0x256444289410d16 0x11445240158d0e)) (q (w 0x72c28e892d122e 0x250445583cd0f56 0x5475f80590d0e 0x16741344045853e) (w 0x74648b8001131e 0x15242ce868f0059 0x49c123402d8526 0x171c0198cbb198e))))) (q (q (q (q (w 0xb44c7884713de 0x1a040e883bf03e6 0x1a1c4a0868b12da 0xa7c00a8ebf0f46) (w 0xb602c804502be 0x1a04019c7ab0255 0x9e2095c29f1d7e 0x3af409589170002)) (q (w 0xa7c00a8045005a 0x1a1c4ac88851282 0x268400ac0590f46 0x23ac0008f0e805b) (w 0x10fc30b810e808b 0x2a8445e85531a56 0x99461a86d101c2 0x36da095c0ab1696))) (q (q (w 0x178c2b08871091e 0x1bcc49f8059021e 0x23ba087c93d0256 0xb449b810f03ea) (w 0x54340868b0cee 0x19340728054805b 0x1a84368834f0906 0xb41ec88230f56)) (q (w 0x19dc3458681002a 0xbec046806a802b 0xf3416d402d8602 0x1ae29b8f2a80ab) (w 0x10444a98eb51c21 0x397a072c76106f2 0xcbc231410f8d7e 0x2f3c1c9412b8c9e)))) (q (q (q (w 0x113438284630d26 0x11120e8c3cd14ea 0x72a0f0c3470256 0x1cdc1cc41f5879a) (w 0x1c0c37f832084cb 0xa4e39e840084d3 0x38aa17dc1151311 0x122c53a81811b92)) (q (w 0x2a3450980710896 0x1524724418180b2 0x245c000898f0b3e 0x23fa0c0c1810356) (w 0x1cc464839b160a 0xd5c0c04073806e 0xd6c2264085810a 0x1ce0398085019a))) (q (q (w 0x282042c0b700b1 0x149c5d840a18b46 0x1774097860302d6 0x12fc04c84990cc2) (w 0x217a05bc59d0a92 0x136026804f16da 0x1112027c4e51269 0x68c1db4181877e)) (q (w 0x68e1df83711dae 0x84432857f0935 0x346068811c8043 0x47647f81071659) (w 0x39d2180c6c716c9 0xf1c0d74321824e 0xd0e1ac8f58835f 0x1b2a0bac12702e9))))))))) (q (q (q (q (q (q (q (q (w 0x17ac2ea43b78c32 0xf6e34d894e87b3 0x2a00ac09b0029 0xd641f4400b89ca) (w 0x6262d181888137 0x3521f4c5611111 0x1a6c16340d58b3a 0x11e0eb8046858f)) (q (w 0xc8a0ebc73d05dd 0x183c0e142ef8f56 0xc8e22883f28387 0x22a087c757021d) (w 0x53c03c408b89ce 0x53e18b819080f3 0x232a0c8c4e50659 0xd6401d43178c12))) (q (q (w 0xc4e34583128077 0xb2154c9a90551 0x14003402d87ee 0x1e2eb82fe800b) (w 0x16217fc75b00b1 0x1d0c02c432d8e8a 0xfce3b1805886b3 0x162200c76500b1)) (q (w 0x1e9c02c44258c3a 0xc3618680588867 0x16221ec6f100b1 0x107402c44438dee) (w 0x117e2f78058883b 0x162217c42f00b1 0x107c02c442d885a 0x10862108058883f)))) (q (q (q (w 0x162214c42900b1 0x1e5c02c446b8f36 0x11ce3cc805888e3 0x28a02cc79500b1) (w 0x1df42fa40a38efa 0x10d63be843488eb 0x74e0e981f91179 0x165c0fcc1e508e9)) (q (w 0x242c0a6877488f3 0x7941218474829b 0x1524168809917ce 0x90e191862a83cb) (w 0x1a1c11c83911b89 0xe4607489831282 0xe461c885c716ed 0x17642eb8cdb0505))) (q (q (w 0xe461c8893d01d2 0x11fe3b08b491239 0x11fc3b986bd1b89 0x260c4a086870472) (w 0x3b921c8c0e90722 0x4bc3a3447f8472 0x180429d81670bba 0x8dc10889388903)) (q (w 0x540d44211862a 0x12fc7c740158cee 0x88c10b821e8353 0x171c2898af306d6) (w 0x69427987ab0ef6 0x23ec61f88f511fe 0x14e218ac85b11e2 0x88c59e40cb8196))))) (q (q (q (q (w 0x1eac10b836b843e 0x121e1fc8b768907 0x1dec08a85130906 0x2cdc7a48f1d0ba2) (w 0xe2a241c7ab0542 0x25c48984898a3a 0x25443d583f91376 0x29d44ca448b90fa)) (q (w 0x368401b88a70276 0x87c2f588c504da 0x144c38d824d017e 0xac410b826f16a2) (w 0x26240f6848b0016 0xa8418a8483033a 0x144c1b540378f56 0x1b5408a82b1042e))) (q (q (w 0x25a42e884870f56 0xa8418a80371a96 0x35744b540378f56 0x16ac08481f316a6) (w 0x17ac06340bf806a 0xe5448680f700da 0x1e8c05f83cd0a3a 0x21dc34b85d11246)) (q (w 0x1cd439b87330daa 0x2fe3d58eb50e56 0x11a476186d91191 0x13844428087122e) (w 0x3dc020824b0aca 0x288c28e83950726 0x1cdc2e8815f079a 0x1f22043c7ab1d6a)))) (q (q (q (w 0x2cfc08481f3183e 0x102c4d48087006a 0x1d3c39585d119fa 0x1a5c3d187ab1d6a) (w 0x17ac58b40878f56 0xa8404380be818f 0x3dc13240878f56 0x17445798b2f0446)) (q (w 0x2dcc64940bf8eea 0x18c407b8223046a 0x1a1405f86bd0776 0x21c78e8d4b08ce) (w 0xa8401b841b0d2e 0xde3d583190f56 0x8ec3168c5d10c5 0x171c35e85590816))) (q (q (w 0x106c3bb8775046a 0x1eac779811511ea 0x21cc4b6875f0b5a 0x2fe0ec8434810f) (w 0x25bc1ca844504e2 0x1eac65d83cb02c2 0x45447a416186ae 0x3dc04388bf02c2)) (q (w 0x25a401b87ab0542 0xf4403e88a0810f 0x34226819d921a 0x7b64b4894710e6) (w 0x251c43983c50339 0x3347cd8bda833b 0x99653a80b31142 0x29c19985391411)))))) (q (q (q (q (q (w 0x11140ec85d104ca 0xd5c2f584e303da 0xdc4b68969033a 0x10d20cec7ab0542) (w 0x7641d3804907b2 0x25bc0b084450106 0x1ddc3ba80498796 0xd5c0ce88f50836)) (q (w 0x20e01b875f0f56 0x1dd42e386bd02e5 0x6763d5841b0eee 0x67447a823901e9) (w 0x21c04188bf1de6 0x1eac150896d12d2 0x86a041c0370ebe 0x2e7c24540878576))) (q (q (w 0x86c5d1808705f6 0x1052043c29f0d7a 0x21c3d582fb10ee 0x10445db877a81eb) (w 0x2d3c489892906f2 0x24b20cec98916b2 0x119c5ef81ed8116 0x28a459f8b4f167a)) (q (w 0x3d40ce87ab053e 0x24b2043c7ab010e 0x245c0fa80f58db2 0xcc45584691352) (w 0x2d7c20588ff110a 0x2cfc5978565195a 0x32414f85d10f46 0x9ec1d2419d8f56)))) (q (q (q (w 0x23ac24b8bad16d2 0x1ec428e88190fbe 0x26a442d88950f7e 0x8a4393871f0836) (w 0x2bcc5d7855d046a 0x1e8c67e87ab08ce 0x7d40a580f484cb 0x221401988ab122e)) (q (w 0x1e8c67e826511fe 0x4043d580c9053e 0x17440ce81130212 0xa8477980870192) (w 0xce04180370f56 0x1af442985cd14c1 0x21e3d5877502c2 0x285c11182ef0899))) (q (q (w 0x22541ab8af302d2 0x21c459885b11fe 0x1eac2e8810919fa 0xdc150875f01ee) (w 0x1eac06480330106 0x23241ab8048810f 0x106c3bb8775166a 0x20c01b875f0542)) (q (w 0x21c3d580c90066 0xcc59a88fe8067 0x20c3d580c90542 0x122c4c44033810e) (w 0x36b2024c3f91c3a 0xde01b80838ebe 0xcc01b80490435 0x3512019c7ab0542))))) (q (q (q (q (w 0x1eac01bc4b30356 0x1d8410a81928093 0x1dd435e8514810f 0x18943d58049010e) (w 0x22d404b84888093 0x1eac02488531176 0x175c05d8ad88093 0x8fc02b8048810f)) (q (w 0x3ac4c7404987f2 0x245c3aa80010806 0x22ac25981ab125a 0xd3c4428959012e) (w 0x1e8c01987ab16c6 0x5c44180f080af 0x2ee070834f0da2 0x1eac05d80571191))) (q (q (w 0x25c01b88a080af 0x12445f894710e6 0xfe43d58057047e 0x1af443b80ce806f) (w 0x299a024c7ab1b8a 0x24b448b81070a3a 0xe345838ba10092 0xfe401b8ef30462)) (q (w 0x1eac05d80330aae 0x26dc06e8de4806f 0x147475780578806 0x202422780971e42) (w 0x6c009836107ea 0x2c2eb8d91003a 0xdc19382b10742 0x2e3d580330f46)))) (q (q (q (w 0x174c04684650a01 0x6943ba40378d82 0x31042ec85d719a2 0x324c54d80c6811b) (w 0x6cc18181f3000e 0x1d746c885c70bb2 0x21dc3bd87370e56 0x2c04687a30eea)) (q (w 0x2072003c7ab0066 0xfc416a8c63006e 0x341c0bc82b3038a 0xd746ef83f70806) (w 0x3abc000884d0fd2 0xb640628771087e 0x3763d1844f1012 0x7844b780bf0889))) (q (q (w 0x17ac1ab83cb1316 0x101c0f98b291926 0x3744a9894901ee 0x6c009801d05b2) (w 0x3d243638d4b05ce 0x23420d80070daa 0x365c3d580330016 0x3bd2003c7ab0066)) (q (w 0xc6c2ce86e11a82 0x1cac3a7857505ce 0x11dc36a87330e6a 0x12fc74e877b0eee) (w 0x232005cd970f46 0x288418181a306ca 0x55a019c7ab0a3a 0xd5c42682d10142))))))) (q (q (q (q (q (q (w 0xcc75782970002 0xc6c404844f0662 0x4c00e806b0862 0x1dc46c882e70036) (w 0x1ccc39587610eba 0x2c2ec8d97097e 0x262019c7ab000e 0x364204cc2d103f2)) (q (w 0x394638808d06ca 0x3abc2b0851d087e 0x113c04c8ef50002 0x7406282d91012) (w 0x1dd4363801b0026 0x365c00585d90066 0x202005c0070f56 0x169c26284cb0a6e))) (q (q (w 0x463a851d1316 0x1c25f87ab1dea 0x176c3bd40338016 0x324c34382ab0143) (w 0x112205fc7ab1316 0x55c2cd81e703b6 0x26441ab81990166 0x87432780bf052e)) (q (w 0x2124019861705ba 0xb6422d845909c2 0x3e5c25f845d09da 0xce00580070f56) (w 0x2fe399873b1e71 0xe2c1b781f302d9 0x87414b8cc701bb 0x193c02d8075017e)))) (q (q (q (w 0x1c442648f31018e 0x4c29886d508f6 0x12fc30b86f30932 0x1d600387ab0016) (w 0x197c28e85a70989 0x31c38d87111392 0x1d2400986d508f6 0x4a05fc4bf0f56)) (q (w 0x1eac05f853112f6 0x133c02d8164817f 0x169c0f9836f025e 0x1474510801f15a2) (w 0x1c3d5800b097e 0x3d2c689838681cb 0x3ad2075c04507f2 0x1b449540f18f56))) (q (q (w 0x1b63d18d41122a 0x1b451081a301c9 0x1cac3a7876100db 0x1b8407887330e6e) (w 0x1b5423d806b0e22 0x2fc18c80130a62 0x1eac25f803300ea 0x1b2019c00b000e)) (q (w 0x1eac25f84990cbe 0x1e22036c6e1000e 0x111c1fe80758f46 0x13240408a750306) (w 0xd1c370806d098a 0x2a44063871b0e22 0x7429886d500d6 0x1cac3a787610eba))))) (q (q (q (q (w 0x1c3d584bf0e6e 0x7205fc61f0022 0x2e8c1c240e59d6a 0x39207ac04507f2) (w 0x2fe3d580bf0632 0x1cdc3a7876100d9 0x142c0ff864901e2 0x1b54035877b0e22)) (q (w 0x1eac18c801b0a62 0x2fc0198007097e 0x1ccc395843080db 0x20428e82970eea) (w 0x31c327850b0992 0x1b54770806b0ef6 0x1b418c801b0a62 0x1eac05f8033001e))) (q (q (w 0x276a019c007097e 0x3c059808102fa 0x33421a844880d7 0x1234264806b014a) (w 0x29d41ea406b801e 0x23b2036c4450892 0x1d5445b892d082a 0x20603683fd00ea)) (q (w 0x7440ab859b0b4d 0x16e4271806b0102 0xfbc38286e10b6e 0x13bc30f864f046e) (w 0x16f4218873b0436 0x118c38180390eee 0x3e5c00584bf0eea 0xcc3af80070f56)))) (q (q (q (w 0x331c1b7816680d7 0x1d1c275812f1e62 0x7c2d381f31cba 0x16dc2dc806b0a3a) (w 0xe4218861f0eee 0x12fc3ba84630e06 0x1c3d58f970016 0x42a035c0330ebe)) (q (w 0x55c0078151091a 0x1d9c2d38747001f 0x1c0c01c806b07ba 0x12fc231864f0e0a) (w 0x138c00580071f2e 0x1ddc2db85b90eea 0x1ae01987ab0ebe 0x138c5d585a1001d))) (q (q (w 0xf440ad400f86ae 0x2ca040c0a50076 0xd5c0078081164a 0x2063d18604801f) (w 0x31e01c80bf8a4e 0x279c22485a703d2 0x1eac3bb85c71f2e 0xc0c44c40e586ae)) (q (w 0x1e8c293860503e6 0xf4415e85a7099a 0x18407281d9089a 0x13bc17a87770b8e) (w 0x1eac3af87750436 0xf442d340e586ae 0x394059803b15be 0xf74146800f0b36)))))) (q (q (q (q (q (w 0x2c0038f97097e 0x1d7c3bb85b70b72 0x3e03580330f56 0x2fa01dc61f17ad) (w 0x193c224871903d2 0x12fc14b89c90256 0x31a072c0070f56 0x1ddc2e38f970b4e)) (q (w 0x1eac28e801f03e6 0xebc5028444818f 0x31c3a381550762 0x1ac007803b01ca) (w 0x1ddc2e385b90b6e 0x2c00384bf0f56 0x23b2007c0330ebe 0x1d54494892b1862))) (q (q (w 0xff409d8aff00ea 0x1b401c84c1007e 0x1b84327870304d2 0x1c7cb800b097e) (w 0x1dd42b086170e62 0x1d7c00787770b7a 0xf441e680330f56 0x24ac09688fc807f)) (q (w 0x23aa035c987122a 0x44898905163e 0xfc0d4406b80d6 0x1ac5db89f5086e) (w 0x1cc40058007079a 0x3c3bb85610c2e 0xfe01987ab0ebe 0xf2c07280111d09)))) (q (q (q (w 0x1c0c57f846300d6 0xfc2d380390a6e 0x2c0038f97097e 0x1dd42b086170e62) (w 0x3c3bb85bd0b8e 0x4601987ab0ebe 0x14dc3868a5d0165 0xd5c0e8806a807f)) (q (w 0x169c0e58a75089a 0x440f0803f0072 0x3c30b85610eea 0x1c3d58f97097e) (w 0x3e019875f0016 0x2d4c4c7801502e5 0xb641ba873f0c86 0x484511811709d6))) (q (q (w 0x61407b806b0d2e 0x72c53a844703c6 0x2c25f84a10a3a 0x1c00784991f2e) (w 0x16e42e3821b0d7a 0xcc3d5875f0eee 0x46502834706ae 0xe4c1ca83411ac1)) (q (w 0xdd414b843a8073 0xe439d873106e2 0xb7c016892a80db 0x12c0608955118e) (w 0x3741518b530c0a 0x7c0f9836f0f46 0xec17a82970882 0x2bfc72a806a805b))))) (q (q (q (q (w 0x704016843b0e76 0x2bfc075402d80da 0x1b401687310ac2 0xd1c50287050022) (w 0x12fc19a835706b6 0x16b4277800b1f2e 0x1af4003800f0932 0x16e42de85c70436)) (q (w 0xcc3d5875f0eee 0x6a44ff806a8023 0x1264398856103fe 0x344c3908386805b) (w 0x1b84022807507f2 0x1ac4fa8ab50352 0x1c00784990016 0xee3d5844507fa))) (q (q (w 0x334267833d0545 0x28842d3836f0a6e 0x12fc01d851d003e 0x86c35e84991f2e) (w 0x44226802d088a 0x1d7c00787770b7a 0x1eac003800b0066 0x197c5c580b2805b)) (q (w 0xf6401f403b8c9e 0x12fc01d87190972 0xee226844503b2 0x171c25f80bf0e31) (w 0x7a4019875f0eee 0x1eac0038011089a 0x192421f8434807f 0xb41d3803f0c9e)))) (q (q (q (w 0x113422281d90076 0x1eac3bb85b90022 0x3c019875f000e 0x1d7c3d587750436) (w 0x20c01940118066 0xa8c5a9838e805b 0x1d7c3bb85c706de 0xde420883bc8077)) (q (w 0x2ae40d082f502b2 0x7c1df803b0882 0x3e5c2b0851d078a 0x1d7c277800b0f56) (w 0x1c00784990066 0xb410d86bd0022 0x1eac5db87768077 0x1c8403a403f8ebe))) (q (q (w 0x27d40d486e101ea 0x1eac7cb803f07fa 0xec016821b0066 0xfe003800f140a) (w 0xfc052819f15fd 0x18201fc0330ebe 0x11627780ad046e 0x12e17a826b0875)) (q (w 0x3e5c01f835d01e9 0x86c003800f0f56 0x6a201fc03b005a 0x16f45db8aff086e) (w 0x1eac39881ff0eee 0x192438c40618ebe 0x2bfc39f84370a6e 0xdcc2de85b9176e)))))))) (q (q (q (q (q (w 0x1d7c25f87ab0eee 0x84404d406d80c2 0xd5c57f83ef014e 0x1d42de877680eb) (w 0x1d7c27787ab097e 0x14dc21c80d680eb 0x12c2de80b307ce 0xdfc3bb8077008a)) (q (w 0x1d439d82711482 0xfc1ab83d10b4e 0x3e5c25f806100da 0x1d7c277800b0f56) (w 0x1c00784990066 0xfe016821b0022 0x2d4c4c7868702e5 0xd408b85c70212))) (q (q (w 0x128434b8777079a 0x1eac7cb800b097e 0x3c24c80330ebe 0x86c35e8011000e) (w 0x1264005806b005a 0xfc01d8007001e 0x1141e5806a808b 0x1c00784990016)) (q (w 0x11601f803b0022 0x22a400a810902e5 0xf3408b8f45131e 0x171c03586970796) (w 0x11439686430eee 0x1af410d803b007e 0x123c24c8011005a 0x2c019875f001e)))) (q (q (q (w 0x12fc25087ab1f2e 0x2ea42ed4007800e 0x1e8c6c9400b9756 0x462ce81e4801f) (w 0x5647688a511d5 0xb636a85350e2d 0xc6c24e85eb052d 0xb9c00d801d05b2)) (q (w 0x1dd42db86c70026 0x2814059802d0eee 0x164210841f083a 0x109417f830d08e2) (w 0xc6a009c7ab000e 0x1ccc20083f305ce 0x1074239401b884a 0x2ac21f401d865a))) (q (q (w 0xae415a8718805b 0x108420f80b28067 0x1161b88b8e807f 0x3212025c3911171) (w 0x1b0401740618492 0x2dc2138578805f 0x88c213406b8b3a 0x262036ccb70af2)) (q (w 0x16740e78075934e 0xdd412483988107 0x27604e8778814b 0x112a056c21b1da9) (w 0x1a2205fc35b0866 0xc3423840c780d2 0x20946e982d681af 0x1d645e640dd87fe))))) (q (q (q (q (w 0xda072c8f713da 0xc3402c40378a52 0xc4c76f882e81d7 0x4c409a8137055e) (w 0xa5415740f180d2 0x5044de849104ee 0x30240178a5481eb 0x4063d1882a805f)) (q (w 0x93c1fd830505d5 0x299478b410b8c32 0x11c208bc569090a 0x1c5a095c41d065a) (w 0x53c15641358a6e 0x1b1c3ae8dac826f 0x351c3f2813e8277 0x35ba09fc8111032))) (q (q (w 0x124c32b87250c22 0x9f40588025027e 0xf404940258d02 0x106a01ec233044a) (w 0x10b41da40939956 0x96412488488163 0x5060ef81a6827f 0x53e20e832d0345)) (q (w 0x54637080190619 0xa74464813f0c4d 0x16422186ff02a2 0xdd41bb87310026) (w 0x3d242db8371122e 0x1eac39b87770eea 0x135c45541559282 0x470d82791192)))) (q (q (q (w 0x175c4c481550f46 0x245c424892d1e92 0xdd41b987750eee 0x221439b837106ee) (w 0x25043d5801312b2 0xae472980a282ab 0x1d2c10583b90066 0x2d4c4c78279122e)) (q (w 0x262405380d30ba2 0x47c07388ab03fa 0x76407b813f0236 0x25bc1ca8393088a) (w 0x256444283cb06ae 0x5544a087ab0026 0x1dd439583b88067 0x59c7a4820f025e))) (w 0x1040f48d97048e 0x291c45580f70072 0x147465d83bf198e 0xe64a081550f56))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,8523538487),(2,17780534069264881301672475809391337476),(3,12953051238),(5,609136625180378520053364629702),(6,1153027619761234080),(7,69825163092048),(8,64987622022585309270630502),(9,1581158),(10,6863008549516704383014),(11,15638241382),(12,60480052191273),(13,9261337509270549151846),(14,9445858987704877244542),(15,135252212383768),(16,8449509606301105332326),(17,576517381112127529),(18,2089301136625979110075425441882118),(19,1472735358306844738),(21,316951037510573226062422540354),(22,9224403476630446973030),(23,6571755757759710328253223100743705),(24,864775246866464808),(25,1026920232185233508),(26,1107991623353171992),(27,55530505183277),(28,8412539555860441759789),(29,106115154042982),(30,8707782033883324874796),(31,106115691053182),(33,108314177724565),(34,9224389968582155886773),(35,55617340012333174761881747),(36,58334508174069740872310820),(37,105564391047221),(38,12214247431),(39,1044961022799683789),(40,57181517660167),(41,13423403111),(42,869294244824817708),(43,21270223962004538978532697807350235142),(44,9445859000902036996222),(46,255041340201673087950111580166),(47,2150145890765781275614209122549764),(48,70124486763725866671612067),(49,3837125451857222901777),(51,101716972601368),(53,35727323059960762373198228181303427097),(54,35893476559431157991882352043183890533),(55,9740205152083120300036),(56,137453249339585),(57,23386568772200890413791947849064236252575021097005),(58,66801121495539135791751270),(60,611597996746990192823219945619),(61,65289853518010367826083972),(62,38386531016524822453886982),(64,69825163034656),(65,75565796785243252222582886),(66,106114214731902),(67,633900866058473867448024866852),(69,869297542687793189),(70,140751784017972),(71,963870387896049716),(72,15369732140),(73,12147736620),(74,1062975417483559014),(75,4685770265286538371078),(76,8043748807168727441510),(77,1153052359980818577),(78,5071166968069611077038056758722708),(79,68915413302564516335616045),(80,1153051261610393804),(81,1076488965479981159),(82,99517145047188),(84,257522661737780766182893494296),(85,15369789542),(86,14765482028),(87,74355837817346209709605008),(88,74355727132375419448508542),(89,11678236816),(91,64987622022555619100459033),(92,7933005280784667582566),(93,140752857923686),(94,1182078345184905416560405706453932130038759428),(95,7121298997546895679614),(97,1130524467044884628),(98,117112149655684),(99,3726571092053426774041),(100,140751716122676),(101,114912656949389),(103,102261359853621),(104,1031441426146467993),(106,8154429271610985324646),(107,9445859000898814984294),(110,1025924124146143057424831310495900866030125060),(111,14757800630218742456341),(112,2056421),(114,144292352579230421448645771256575880642564),(116,2105397),(117,9445859000900962467942),(118,1031430429822328934),(119,9445858982754322317336),(120,17282012649333070207477987458339233808),(121,122610379309214),(122,297096063561156233993265647149130447516363372990873604),(124,47830903496723),(125,9445602261633785397292),(126,50583239335955),(128,69825163091993),(129,68915560935096889872900141),(130,554003234286264358),(133,5071211538747540371501252926021676),(134,468396903785332753),(135,4058765636908144353325),(139,619044377030200638281493291191),(140,65289927228429318027944084),(142,8412526000523754971161),(148,21103644556690362094476323665446223876),(149,9445858996500970266750),(150,46733204054069),(153,69217792390006044389163048),(154,9445804952206467006609),(155,20937592543553152393854253093183799302),(156,8707705475438841454636),(157,1925313),(158,129207985799332),(160,119859586744475),(161,959369535638675603),(165,576530577466253343),(166,1153058957856079916),(167,1153027619761332350),(168,131400095686697),(169,328785315336847385),(170,125356473737316),(174,65289853387407627899781164),(177,104466155454634),(180,30528771529025054149287942),(183,9999933525),(184,1031441424804110380),(186,8707894644215914078341),(187,55528894341140),(188,576530577600503863),(189,99517145063468),(191,9445804952206466949164),(192,9445602264933259976880),(195,454917443333496837),(196,8560320691627378516121),(197,119989208389033215431745559),(198,9224403478279714316390),(199,7969862727489610219665),(200,77379960313947288163975212),(201,138001662541848),(203,7859182269644354682904),(205,105011883991099),(208,120409073803309),(213,12953510041),(214,1062975417483051052),(215,869295344537821337),(216,120411020501188),(217,959372835650158745),(218,109963444953160),(219,57181517406246),(220,3394471157977940434963),(222,7859114700806605160595),(223,14499631789826468495405),(225,4501492001575671291949),(226,4722938473011629932591),(227,810679822253883416),(228,959372286095696050),(230,99516876365868),(233,864784048261840940),(234,9445759906865351401672),(235,1031440325292490898),(238,106115422937257),(245,30238650343444),(246,68915892850352037306998821),(248,990909025942872133),(250,1153027620029767833),(258,9445602261634255102097),(260,122610379309247),(266,125356808249369),(267,12953460780),(268,7969952822025367494789),(269,1941548),(271,1062946280089681964),(272,69218862391235961693569126),(274,1062946280492531756),(275,8412526036265064235053),(279,403600492662010000414735384580),(285,3837377681477190623237),(289,17946728136036408525537908886224830468),(293,81920394960969),(294,102815814148140),(297,1153027619761102892),(298,4706083584322330994627046051708973),(299,125905424130092),(302,99516742271020),(303,4021867639112307589164),(304,125906229436460),(305,1463728159052103746),(307,810740302977589293),(321,140754267357376),(322,96218073251992),(324,9445602261634724921388),(327,100616656707686),(328,414377898519404569),(329,959382731254562860),(332,783718705347706983),(333,819752450236145767),(334,819750800901554279),(338,141574580194021640821596681091986724372484),(339,9076856545638803193958),(340,118479453260740757960753158),(344,14765531180),(345,571990141984759850),(347,959366236768223379),(351,68915634726517403998855209),(355,8449424030210529992807),(359,574459795531526292528778248295),(361,1825605051164074658084740332044292),(365,101167217795116),(366,1071980970558169190),(368,1044961020786155564),(369,125905088069676),(370,69824827342907),(372,842274297536127020),(374,486445391383273517),(376,70730204146705235390537773),(377,1062975420436652134),(379,50033483800601),(380,9445602264933326987308),(382,1058473469204021350),(383,2056318),(384,15771975782),(385,9076667362564588920856),(387,1031427131152957484),(388,7416419876731041906841),(389,100617462030380),(390,16040050790),(391,125905423613996),(392,1108011416508842086),(395,486445941273698309),(397,9076870068534930620518),(398,2089338279058619450611052665053190),(399,125907236102188),(400,959367338091946117),(401,32039855012065095822385156),(402,257522056647681663110960414726),(403,17181401132),(404,100067035119783),(405,105014837387408),(406,16577388670),(413,6752269531131325251685),(415,1026926279431397413),(417,1153051260469190801),(418,564558690153959099783505616914),(420,1031441426145919020),(421,481942341511651364),(422,9445795929614049419308),(424,125906228920364),(425,6789226047682825085001),(426,70125113998062017867710609),(428,16577650814),(438,8052366698602980249047719064313862),(439,116560312344597),(448,1126017017784238104),(456,105557143232553),(463,16577470508),(464,17181794348),(467,5071189251291811713448174310301741),(468,1031423831812890668),(469,125355600715879),(470,8449473576405178679442),(473,855785096552431766),(475,1058473471150563529),(489,116558433640501),(493,129207985676457),(495,6678410486799504195628),(496,869294244153565228),(498,12549791788),(500,70125003304086777667854438),(501,869296443176157224),(502,5704687661),(504,70377267748926),(509,8707894651364685422636),(514,47834460512281),(515,959366237305085976),(516,1031448572636602412),(517,6174711827),(518,869299194036617269),(519,1427389267286275631820864407653611059051380740),(521,29140078329881),(522,102261359812649),(523,29140078370841),(524,141574247968162236527217378487081768108036),(525,17181351980),(526,106115691372670),(527,106115691307134),(528,106115691176062),(529,17180901420),(530,16576921702),(532,105015911243902),(533,7084378486153652936748),(534,105015642808446),(535,105015642677374),(537,17248559230),(538,7047494005754975993983),(542,16040943742),(545,16040452222),(551,89070240825411),(556,108312768168068),(557,109412279795844),(559,122610245099646),(565,1153052361390276734),(568,9445859000902036734078),(570,122610177523839),(572,609133904986603922695329988735),(575,454896551270359065),(576,4361215755370291641855136411885588),(585,179226167279687),(588,118210990497894),(589,14362935495),(591,100067035111527),(601,1153027620029669529),(607,15638012006),(616,1031423831812808851),(619,869294245227470981),(624,112710814679172),(627,106115422822553),(629,120407396073604),(630,129203489095812),(635,70375053041696),(636,4021867639112643133484),(637,348488360658933377165029631386907336450151),(643,454892702174224403),(654,140750441865369),(655,9076626847212990832787),(658,824258248618221716),(668,114912656949392),(671,17614380564840611455486289553618477062),(675,14647120165776485146642),(682,981902380739747986),(688,16577388646),(694,2596410900364356922266424044683280),(704,3800358072196287201305),(722,864790645600198802),(730,2213811968422308904977),(754,128108473950310),(757,15637749862),(758,12913288357382577635358),(760,2097381),(779,16577650790),(813,9445795929612371746983),(814,1783450743219552262),(820,1031441426146426982),(823,1071967224515027046),(824,125907840344166),(825,8781618563517892575334),(826,1062975419631042662),(829,463926292661215268),(833,1783483732595408962),(843,140751716917332),(848,15369535590),(856,1067478471247413351),(859,102266796236867),(868,105565264355481),(871,14462427510968596635652),(876,174245674696738706222618857631483460370436),(887,129757741351014),(890,1062977070777794662),(900,105564458917940),(931,8191322758109136601190),(947,905329639316308121),(951,1058473469740974251),(967,864790644526317622),(983,30240126828569),(984,14499438098204019703812),(985,105014166225040),(988,1153027620029784245),(989,1806001730732261442),(991,15089733908562725355524),(996,316940458487035140954776567812),(1000,1769972933713297474),(1001,14757800630218742456338),(1012,9224389968582357172326),(1013,3252517),(1015,262470491963644309505084358662),(1020,70124449807171929561407590),(1022,3959857188),(1028,89070240825351),(1033,3252551),(1037,6789226070776260657254),(1038,33551602663466231138893870),(1041,125908377215078),(1050,900808995714924616),(1054,756693807639068712),(1061,1108014715043725414),(1064,106114751668377),(1066,609136625364764877852272533606),(1068,1108000969604751462),(1076,8707894635969509474406),(1078,810737003167514676),(1083,17181802683),(1084,6752301057431114416230),(1085,970583681111988267770926202886),(1088,262473817026188621641226010630),(1095,1026926275069509668),(1106,69822948237350),(1110,69218862391245859177250918),(1118,105563989098628),(1134,2109620689871344523598971118075908),(1135,990910129817165977),(1139,7416415369282788204646),(1160,100617461899412),(1164,1153058950473359396),(1171,125909249466537),(1189,15906676780),(1190,32439284260889),(1193,17181671611),(1197,46732801245204),(1198,74355690229874573739974759),(1203,38689020811405656854831124),(1207,9445602259984987791520),(1209,30240126902308),(1214,574457377200226675858805620761),(1216,14647012065089696333830),(1218,3984965149811403989012),(1228,102816484417563),(1229,1031445275377049801),(1231,70374113517600),(1232,1876161),(1240,64080189698028401410998356),(1242,619033495000543447372092186660),(1243,32989040254996),(1245,55529028624429),(1247,8449577176790941769861),(1253,3984965149814423920681),(1258,8560118005452541993105),(1264,959366237774971033),(1270,262466260354309245034119086084),(1271,576530577466515488),(1275,117110337872019),(1278,972894631594459205),(1280,954862638146945048),(1282,12953460894),(1284,1071984268623225001),(1291,101716168220724),(1294,9224480046622352777363),(1295,11879653420),(1296,106115691372688),(1297,106115020038291),(1298,101167217713299),(1299,8191327264458147430550),(1300,5704810516),(1304,959379432719794325),(1318,11879653534),(1322,56631627382820),(1323,30240126828564),(1334,75566940483364826897465493),(1338,106114550341785),(1341,574473094970082794893888233608),(1342,7416419880579332604062),(1346,7416419872882348507272),(1351,391847256133091353),(1356,15906373732),(1364,70124745022643749386526856),(1373,108312969625746),(1374,9445795861984151109657),(1375,534855084482621866335315386423),(1378,8449581680390569140357),(1380,1031440325292630162),(1382,100617462030484),(1386,8560320698775009304709),(1392,102816686710948),(1396,17181401197),(1398,382838957232390169),(1401,454914145604149284),(1403,3800484172986323378212),(1411,32439150157865),(1414,414377898989232148),(1415,9261256435132012273865),(1416,32439284391977),(1417,60480052568134),(1429,40134926082068),(1433,3837377677627759034388),(1435,55531042054197),(1438,9445795861984151109652),(1439,46734143463449),(1446,1126015367845797990),(1449,50583374045204),(1452,454893802491289620),(1459,1071965574308085862),(1463,1031424932129742981),(1464,102816485113893),(1465,869294245227561108),(1466,15369273446),(1480,38387896264766051968630826),(1484,65289853518012018033066130),(1489,1026913077574344741),(1493,9076793500193768792262),(1497,454896551404675113),(1498,70377267748896),(1504,125909316288644),(1505,128657693253824),(1525,7932955736791659724959),(1527,9076843043634604195911),(1530,8449410519962276364451),(1533,31133566426180300218638372),(1534,3800484182882397790244),(1540,59380540940324),(1541,486445391383207977),(1555,2251600032976984778332598683672619),(1560,5839167541),(1562,128657491853504),(1566,900825484294955033),(1567,1053962173263806516),(1573,3800295016303744548899),(1575,22541666254865),(1576,314468810017930061360973086726),(1580,15906586816),(1583,463926291654434857),(1587,130299040931876),(1591,5704925209),(1598,5839167513),(1600,609123930057148783290159931400),(1606,576530575251464215),(1607,6107602964),(1609,1053962173263708200),(1611,454903697558937605),(1612,70377267486751),(1613,1153058959399805141),(1617,69825095966746),(1621,2105470),(1623,576511335006248992),(1627,7084364968207005712532),(1629,106115154485396),(1635,106115154485412),(1636,486445941138989091),(1639,21103644626023769412527744235839275014),(1641,15905620012),(1645,16845996224),(1652,1062975419295498403),(1657,120959232442408),(1662,6174711875),(1663,99517815881782),(1667,576530578674245687),(1670,3837377677625946963973),(1673,116558433525781),(1676,33551602663466231138893873),(1678,609129974833834379752808161348),(1680,481942341511651369),(1681,125357748199527),(1693,3984965149814021595204),(1695,7896021708000048857174),(1696,576530579479969879),(1697,8707894644217054699668),(1701,1053962173263970376),(1702,207996898847158477818741964804),(1704,22542136057861),(1711,4685950428514630565959),(1723,102816686710932),(1725,990910679572963476),(1730,17181769957),(1734,7859150744447635071034),(1735,17181802707),(1739,17181663445),(1740,71335183677961896250147016),(1744,40135731519513),(1746,959382182840967301),(1754,990910679707459780),(1769,119988322720105807885680644),(1775,99517815881786),(1778,32989040255012),(1788,17181802715),(1795,4026966035),(1796,572011034249224245),(1801,864790646271262852),(1805,572013781484757033),(1806,5704745013),(1831,7896030720696392024215),(1834,9076626847213796245663),(1840,55531042054169),(1859,74356059205296692592320662),(1860,12064494896574430781444),(1863,1153058958191542326),(1865,990891433756827685),(1869,8117526766917120196756),(1872,8449599694786998206597),(1882,17181917389),(1886,1026937274548166740),(1889,106115020169379),(1898,15839494331),(1928,4685752250888431706147),(1934,1053967671761666148),(1937,463903200232415267),(1956,15906586724),(1963,864790645130338453),(1971,16779092188),(1992,864790644190036005),(1994,864790646271131780),(1996,148380393990240405582996430886693528190980)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2481343 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3d2402e85d71311 0x254c0fa88771156 0xe448b8023125a 0x256444280331192) (w 0xce4a087ab0026 0xf3401cca050409 0x11ac4558421007e 0x2564442815100ba)) (q (w 0x16dc0a789170026 0x1dd47a485d71312 0x25043d582ff0eee 0x2d4c1ac898e8083) (w 0xe5435880f70e7e 0x10446483cb1d86 0x171c2eb85b91312 0xbfc3ba87771e92))) (q (q (w 0x1eac0aa80330f46 0x1d1a019c9410026 0x1eac20d4041854a 0xce4a08033014f) (w 0x1d844a983a710ed 0x39e3af8c9a81a7 0x2cf458683f503d9 0x46e01988ff022a)) (q (w 0x85c1118513043d 0x22ac1488abd0562 0xcc47f85d10236 0x1dea08dcdf91e3a) (w 0x26246fc8f1d0bb2 0x1394050411b8236 0x1d9a050c11b09de 0xd5c0d583d109f6)))) (q (q (q (w 0x4fe33b83ab1a46 0x2d43d886cf095d 0x25b429c80ff0922 0x1c5c1848527136e) (w 0x10f4111823d0456 0x25644428001070a 0xa7c01984e511fe 0x1fc12a40b582be)) (q (w 0x196a07fc69f1b4a 0x63c16080b30a72 0x26dc07b811900e6 0x152407f83850446) (w 0x4fc05a898f0b3e 0xf4448b801306ae 0xe841fc84e50356 0x21dc49683610236))) (q (q (w 0x1ce01988ff0142 0x21dc03982151155 0x2322039c03311fe 0xe844968073160e) (w 0xcc47f811b10ee 0xfe4050ccd300e7 0x23fa05ac03311fe 0x245a08cc0331bca)) (q (w 0x2e8c05a81190a3a 0x46601988ff0142 0x28408c84171155 0x46601988ff1192) (w 0x46208dc27f1895 0xcc08e4085810a 0x47605080851156 0x47448b81dd0429))))) (q (q (q (q (w 0x46447f80851156 0x3fc0ea40858066 0x167c0508f4906ae 0x4b44c789890a92) (w 0x12cc48b892d0002 0x25c45581ab07a2 0x1cc08c8085016a 0xcc47f8959110a)) (q (w 0x2c2019c9410f56 0x2faa039c32d0516 0xdec7434085885e 0x2860a481af0532) (w 0xeca058c0cf11d9 0x5aa05ac3b51c9e 0x3c6343806901e2 0x3fe0348c8102a5))) (q (q (w 0x2f449f815105b9 0x219c4e58cc90c0e 0x1a1c69089371266 0x46608a895a817b) (w 0x24f417f8cab0299 0xcc47782390232 0xdc41e1842a823b 0x476049811c827f)) (q (w 0x1af40aaccab0ee9 0x23bc1fc839082af 0x18c423680bc82b3 0x1dd205ec6871816) (w 0x102c05e815b8d7a 0xbfc0b48cab0476 0x1744343893310ce 0x155416e8936817b)))) (q (q (q (w 0x26d430384670b7e 0xc3402c89cb0c62 0x1a1c17f8c0b1956 0x241c196855702b2) (w 0xf0c0818157017a 0x56417f80bd120e 0xcc44d811d067e 0x32ac0438282817b)) (q (w 0xcfc019868705fe 0x56405e893d024a 0xb72043c89b023a 0xcb400f40bd861a) (w 0x35e21280d6803f 0xc3406b820900b1 0x2af40a6893c823b 0x24c10d88ef0472))) (q (q (w 0x21c01982ff1956 0x323c1a5856c829b 0x174459f81f3189e 0x8d40848b3308da) (w 0x16dc07541578d0e 0x1ddc35e8c591816 0xd6465582ff0eea 0x11fa075cc7d127e)) (q (w 0x365c62c415987f2 0x59649e81618eea 0x53417f8cab01d6 0x21e45c8033010e) (w 0xe62075c0b9127d 0x34ea052c0a51c26 0x74c473414d88da 0x5ce1e4828f0a3e)))))) (q (q (q (q (q (w 0x27820beccab0845 0x3ac49b418382f6 0x6160da890c81d7 0xa1c1bd8e551509) (w 0x88c2308e9a831f 0x6663048c090c56 0xc920cecaa9059d 0x26ec477419f9c3a)) (q (w 0xc920d1c03302fa 0x219c0d180311862 0x8fc043829f0942 0x19e40be88ef07f2) (w 0x4743bb41a38066 0x68c21280b9023b 0x2e604382ff1956 0x2e605c86c9010d))) (q (q (w 0x8fc1fc8aed0649 0x3042ff41a38cf2 0x1f1441b806f0bda 0x8b413f800480df) (w 0x1c9c03787b10fa2 0x7ac205855f191e 0x241c236846f02da 0xf04002cc7d1452)) (q (w 0x19e40f98933053e 0x174443381a311de 0x219c00240c18212 0x174433c81f31266) (w 0x2872002c89b0212 0x1842d283430d62 0x2145268a7d0166 0xcb465582ff0d3e)))) (q (q (q (w 0x186043837100e6 0x140308b53127d 0xa7c2e881090182 0x2e444d81a311de) (w 0xcc0be88670942 0xbfc6558165010e 0xd9c547893e800b 0xcbc483891d0ce6)) (q (w 0x79c059842d0852 0x35c04d805907fa 0xc3421282ff1956 0x21c05c889b000a) (w 0x1661ba8458800b 0xcc030c5d102d1 0x24dc499886702fa 0xbfc6558165000a))) (q (q (w 0x1ce0838176800b 0x88c2218c670e25 0x10cc34f8309059e 0x1fc1e881ab06ae) (w 0x2ca042c033000a 0xcb453a80bf0142 0x4aa043c3c7083a 0x21e043844305fe)) (q (w 0x22cc01989bb1169 0x140428433010e 0x2865d980328137 0x464050885f0649) (w 0xcc11a867907f2 0xfc50281348143 0x70409b40b38842 0x11ac1ac877301e6))))) (q (q (q (q (w 0x1af435f80b308e2 0x19e421982ff1812 0x640a8885b046a 0x28447580b384fa) (w 0x28601984a1000a 0x26c0508433010d 0xfa043c005010a 0x13aa01cc4210072)) (q (w 0xe6c1c9812106ea 0x302204dca23079a 0x324c04d80a18446 0x1dd475a86bd0d8e) (w 0x10cc043803305fe 0x2462042c085000a 0x21411a843305fe 0x612042c0050066))) (q (q (w 0xca043c8f51376 0xbfc219815b05da 0x23447d409b800a 0x216c47880610173) (w 0xcc04280870136 0xafa042c0050866 0x142198c0b15d2 0x111a043c03307f2)) (q (w 0x10cc01c844510a2 0xe60028085079a 0x225a042c43d187d 0x1ce039801f1376) (w 0x21638980e70109 0x3940dd808901b9 0x171c35181b913da 0x216c0738773187e)))) (q (q (q (w 0x2261b383f711e2 0x7ac04dc7b100dd 0x10142058c8f02da 0x3241b785d11cc2) (w 0x30241168241011a 0x7cc478885b0866 0xe403988eb112a 0x1ba05fc033000a)) (q (w 0xbdc0b6846f037e 0x398420281091452 0x46a037c1f30ba2 0x23d464b8089045a) (w 0x23ec03880850d3e 0xbfc219894d00de 0x22cc1ab81f311e2 0x23b2037c6c10d7a))) (q (q (w 0x2fc35e806f10ee 0x1cc44a843311d6 0x1be01c8033000a 0x30fc0b3807106dd) (w 0x2d41d9845f025e 0x1b8421e81db0676 0xf14095801d0896 0x19e4037832d083a)) (q (w 0x22540f982ff0866 0xe403988b306ae 0x21a00ec0050066 0xe40198159003e) (w 0x2fec05988f4803f 0x102c02f406f846a 0x30fa02fc5d10212 0x17c47d807101ce))))))) (q (q (q (q (q (q (w 0x1b8421e865504ee 0x354403788eb0256 0x1af436086bf03e6 0x23c444a809f14aa) (w 0xa7c11a801f10b6 0x1421982ff003a 0xcc33c80390c12 0x1cc40508392803b)) (q (w 0x1dd435e803500ce 0xb0200fc43305fe 0x107c066829d0142 0xd5c4b78445007e) (w 0x53c35e83cb1d86 0xfe21982ff0eea 0x7ac0b680fd0135 0x9040848c7d1cc2))) (q (q (w 0x175c6048697045a 0x214c45a8c930b5a 0x7c0f9803f1176 0x1ddc2e386bd1d6a) (w 0xbfc3ba86c7029e 0x1dd435e8c0b0866 0x14019843305fe 0x244a00ec01d0072)) (q (w 0x4c002401f8356 0x86c3ba401d803a 0x7400282ff0866 0x1c941b18f98800b) (w 0x26141c48d511b42 0x8e408c401d8a0e 0x1a1c5fe80a88073 0x33fc0d9403f8472)))) (q (q (q (w 0x26ec019405f803e 0x206c0a487f880df 0x239c03f818f044e 0x1c61e485610bd6) (w 0x1c424d819b07d1 0x15fc4ea80af123a 0xc414785610792 0x22e42f5806f120e)) (q (w 0x357c589406f800a 0x1c4c29386e10bfa 0x23d42e8869f0e36 0x19ec1a586bd0d82) (w 0x19e43d187ab1812 0xd5c00280330026 0x173c360814c80e3 0x19e4343806e80e7))) (q (q (w 0x172c154406f8066 0x44434187b10bc2 0x26041a5872106c6 0xdc7038385071a) (w 0x24cc433806f033e 0xfe4019823f0f46 0x19e4003406f800a 0x122042c0050066)) (q (w 0x8fc04280498ffa 0x1be03783f90066 0x24cc43380971135 0x4c33c8048810b) (w 0xcc11f806f010a 0x333a024c00507f2 0x6543b388f51102 0x3c4435582730ca2))))) (q (q (q (q (w 0x5e468383f107c6 0xd9c15981c5114a 0x71c3aa83f70806 0x1e8c478885b053e) (w 0xcc47780130cf2 0x1be024800502be 0x124c19c80291d11 0x2bdc52a8bfd055e)) (q (w 0x21611a827d18be 0x19e4000806f1166 0x12400288ef0026 0x23aa037c15f0066) (w 0x23bc3d5806f0a3a 0x1b04131406f8092 0x30241a58071005e 0x23bc009867911e2))) (q (q (w 0x4243e4402f8066 0x90405c81f30ba2 0x1e8c03788950f56 0x14019804911de) (w 0x100c1b3812880e3 0x1b040c388770162 0x30241a5802f0d7a 0x23c442d829f00e2)) (q (w 0x7cc5da86090f56 0x19e43d1806f112a 0x12400288ef0026 0x160418e40718066) (w 0x403888b3046a 0x23bc00988f110b6 0x1bc44a8033000a 0xdf402340718092)))) (q (q (q (w 0x5b4436844b01ee 0x16c03b82871442 0xb2c161835514fa 0x23d4017869f0446) (w 0x23bc1e283570f56 0x37c0718166805f 0x1eec1b687290fa6 0x43a023c6090d06)) (q (w 0xdc1a980470dc6 0x2c43aa802f00c2 0x23c442d83c503ba 0x1e8c0f98bb50c12) (w 0xcc00288ef0026 0x2c464680f4805f 0x2cac43b816b01b6 0x1a0c19187df00d2))) (q (q (w 0x1af436081bf14aa 0x8d40ab8d211aa2 0x23ac01788b3013e 0x22540f98bb500e2) (w 0x23c442d87a300de 0x23bc00986790f56 0xbe0198049000a 0x16d2023c6ab0251)) (q (w 0x151c06f87ef032a 0x1eec1b68729038a 0x143aa80330d06 0xa1421a404987ee) (w 0x25bc22280d303b2 0x124c647802680df 0x9633d8c5f004a 0x2c4468383f11039)))))) (q (q (q (q (q (w 0x3a4c44740278806 0x30240f880330332 0x323c11740718066 0x219c49980f71eae) (w 0x254c3858ed480ef 0x185c005891d098a 0x12fc24c80270b42 0x241c0008025127e)) (q (w 0x14fc23080771222 0x1cc205823b1a42 0x1b2419f88b90d0e 0x18449b85d11136) (w 0xcc3d1893310ce 0x9e01780050aae 0x7cc2e887a312cd 0x21e14f80778212))) (q (q (w 0x22e2044c005004e 0xcc013808902ae 0x9e00289330f46 0x1846a5832f0ecd) (w 0x13b427584e114ea 0x25bc2228809089e 0xf343d58ec3144a 0x18601984d706ae)) (q (w 0x2261fb82d30565 0x22dc11a8d210049 0x182402880730112 0x174400286790816) (w 0x3c8c20c40258066 0x11bc01288b5120a 0x3dc0b78a29191e 0x182402880730d6e)))) (q (q (q (w 0x174400286790816 0x1cdc48c40258066 0x941cd83950446 0x1eac009851d03ea) (w 0xbc03083cd0066 0x19c1c94025804e 0x1af46048223046a 0x1eac00987750e62)) (q (w 0xcc0128193006a 0x28a012c027005e 0x1c6c22286af0666 0x9e1ab87ab1412) (w 0xcc67e815700ed 0x942e880050f46 0xacc0238d06804b 0x309a01ac3670806))) (q (q (w 0xacc68385e1038a 0x226a023c17906ce 0x34fa030c02f0d92 0x2dcc00085790b3e) (w 0x101c062805f08b2 0x3b0c0cb84d713ee 0x28040338061053e 0xbc0128005053e)) (q (w 0x15242cf89fc80bf 0xcc000893f14aa 0x4943c78061800a 0x2afc48e4073805e) (w 0x15e423080d51a3a 0x152446f859f0c2e 0x143d18001127e 0x2260198687024a))))) (q (q (q (q (w 0x22e409280730f1e 0x9449e889b067e 0xe6a039c05f005e 0x15242cf83751732) (w 0x231446381b3024a 0x19e4042409b879a 0x2244081809a810b 0xcc000808500ce)) (q (w 0x1cdc7474085800a 0x3246cb851d0366 0xbc01283830f56 0x229c0c983808137) (w 0x140428006813f 0x17c039809f0136 0x267a02fc02f004a 0x16742678d4d0a4e))) (q (q (w 0x1ce23084a10d3e 0x1afc3a881c310f5 0x1cc49b888100ca 0x8041a280290f62) (w 0x5b445e813100b6 0x3dc08f812702ce 0x24fc4338933127a 0x7cc0198bb50002)) (q (w 0x292014c0050f46 0x167403582190446 0xfdc01a405b8a92 0x1ca43c183a2806b) (w 0xda413f85470c02 0x36444086830b8e 0x1694447834b00e2 0x24741b983990446)))) (q (q (q (w 0x24dc0c38037006a 0x182433c802900b6 0x24fc4338933127a 0x7cc0198bb50002) (w 0x11a014c0050f46 0x29b404e403587ee 0x1d8415388591786 0xdc01a891d06e6)) (q (w 0xa430b80b7126e 0xcc000893f0a92 0x17c0f9802f0f46 0x144998025127a) (w 0xdc41e081c88053 0x9449e8029120e 0x14dc3d94029805e 0x1eac013896f088a))) (q (q (w 0x9e34f83570796 0xd5c1e587ab00dd 0xb9401b8048806b 0x20d42278c990696) (w 0x47c6c6822307fa 0x3243dc81810642 0x9c01a8acd198e 0x57c1c187ab1d86)) (q (w 0x2ed4304805106ae 0x1e8c0f980330cf2 0x140148007000a 0x9e02f802f004a) (w 0x24fc18e80b7126d 0x7cc3d1800101e2 0x1401988671266 0x2cac13b8dd28053)))))))) (q (q (q (q (q (q (q (w 0x1b04341832302a6 0x1a1c6908c0b14aa 0x174c19188dc806b 0x2dc49f810101f2) (w 0x3544433893d0942 0x7cc0198bb50d0e 0x1e32023c0050f46 0xcdc68c83fd18a2)) (q (w 0x24dc063803701fe 0xdc401a8561008e 0x34845da8029120e 0x22e43438d5100c6) (w 0x24f44998867067e 0x943d18033005e 0x9c02f81f3000a 0xde3d586968053))) (q (q (w 0x4ec67985d91925 0x9f40db831c808f 0x12633c860900a2 0x11e67985d7008d) (w 0x354452a84510069 0x182433c8051176a 0x8d40f980050f46 0xdc02380070066)) (q (w 0xbc02f80270052 0xfc2012c025000a 0xf2013cca31332 0xbe407d81fb0656) (w 0xac43d584e70322 0x9cc53d82c48053 0x1b845898655091e 0x1fc34f85a102fe)))) (q (q (q (w 0x24dc49f821b01d2 0xcc33c8609004a 0xd62738922805f 0x1fc34f819d0819) (w 0xe740128a1f006a 0x287c017812d07a2 0xbe0028001004a 0x4017801301d5)) (q (w 0x1f444d402f800a 0xd61ce8005009a 0xe7c18183e51131 0x1f401ec025000a) (w 0x141ce804d006a 0xcc59b802f07a6 0x9cc0828786805f 0x21e416486e10cf2))) (q (q (w 0x1a7c1e485e302fe 0xc410d80e900fe 0xcc0128937120e 0x67201ac0050f46) (w 0x1c17c807f0d3e 0xf440d5890d0f56 0xd60128005006a 0x11e00280771135)) (q (w 0xd402380770079 0xbc0128005143e 0x22da017c033166e 0x4540968a570116) (w 0x943d58253116a 0x1dc448403d9172 0xbe017803d000a 0x1c24014c21b0051))))) (q (q (q (q (w 0xa04475403d942e 0x7bc409800d0cba 0x181424981e903ee 0x149c5898655001e) (w 0x23d40bf834d0dc2 0x182433c885b112a 0x1eac00385c70836 0x94019821b0562)) (q (w 0xf402380050f46 0xf2007c025143e 0x42444a403d804a 0x1eac2e3841b0aca) (w 0xcc23380250562 0x3c01e804700a3 0x22ca007c025143e 0xbc00788b9014e))) (q (q (w 0xf44014400f804a 0x344894029842e 0x24a43028d0703d2 0xd341f286e10a4e) (w 0x171c10d800502fe 0x1eac06480250562 0x11e42c8400d927a 0xf14144402f9756)) (q (w 0x44f7891303d2 0x16ac6c7802f130e 0x171c014800d00a6 0xac41cf87ab000e) (w 0x3c49e88c50436 0x3600287a3004a 0x3e6bd80431b69 0xe6a017c1251975)))) (q (q (q (w 0x4941e68a2302ba 0xff41bb8162807b 0xe8c1ef891d059a 0x9d47ab88a5041a) (w 0x804306822906d2 0x10e01280050066 0xca023c1131a19 0x9405340398072)) (q (w 0x9f4193801480bf 0x17c00387ab11d6 0x942ab8005001a 0x1e2ab800d0072) (w 0x17742f3812f0081 0x59c2f382a4802b 0x7cc08481010c02 0x1eac28e889500a2))) (q (q (w 0x11c01c805f0076 0x1c1ce85d10816 0x1e8c2ab800d0d0e 0xac2003c0050066) (w 0x940038cfd0b8e 0x12fc2d0800a800f 0x2bca005c6170932 0x23bc2e8824b16e2)) (q (w 0x1c019800d0072 0x317c005403b8aae 0x206401d89370926 0x10c48e87bf1daa) (w 0x219c499889b0db2 0x11c20580250436 0x52c343803911de 0xcc3d1800d0ba2)))))) (q (q (q (q (q (w 0x1c4838001127e 0x1202005c0050aae 0x4246378937063a 0x24fc0058b3f03e6) (w 0x1e8c00689070002 0x1c43389330066 0x2e2e880050aae 0x59c29d8015127d)) (q (w 0x31bc08089370c02 0x226c59f81f30212 0x23bc005839d027e 0x174420580470072) (w 0x3434380071266 0x1401985570f46 0x27dc1ef4007804a 0x37c0b3400b879a))) (q (q (w 0x1dac04c40158316 0x23201cc0050106 0x94053803b8f56 0x13e427f80808083) (w 0x1e8c5da802504be 0x2472021c1f3000a 0x11e5e18d07015a 0x9402186a30d4a)) (q (w 0x11a028c0050f46 0x1e8c38a876f0dc2 0x11e012821b000a 0x89402385090195) (w 0x287c10d85eb043e 0x449f8011004a 0x16a008c005120e 0x7cc3d1869f12fa)))) (q (q (q (w 0x940bd8033000a 0x19543c083a2808f 0x91410382030e52 0x1a0c3dd87eb002a) (w 0x2ed40008007004a 0x18240f980050f46 0x2e4200ac0330cf2 0x24dc23280150ea2)) (q (w 0x894166849f008e 0x86c60483170c56 0x449f8a1f00a2 0x22e40bd8005120e) (w 0x19e430488ef004a 0x22e40bd80110066 0x10444d802511de 0x7340938cb68023))) (q (q (w 0xf5c16d89f7117a 0x1044778011053e 0xdc47d4011804a 0x460038011127a) (w 0x336c061866f1461 0x171c01587790dc2 0x24fc2f1810109ee 0x1e8c0f98937016e)) (q (w 0x56012821b000a 0x1de415b875f0281 0x2f0c07f88bd015a 0x4bc4258223039a) (w 0x5ac12e8293196e 0x54595806901ee 0xdc444d81f30ac2 0x9410d830b1172))))) (q (q (q (q (w 0x24fc5878cda802b 0x1b8c5e18d410ef2 0xae00286a30ea2 0x94019825f0485) (w 0x32bc3154037800e 0xac01b80430ba6 0x7cc00287a3126e 0xcc30480250436)) (q (w 0x3fc0f384748057 0x1c43a5859b0bae 0x1b409782230b52 0x3dc0b58293196e) (w 0x1284595806900a6 0x35441b880150056 0xc2c45c8bb50d0e 0x7cc3d18033004a))) (q (q (w 0x10447780051136 0x29c47d40118022 0x1c0128011127a 0x561f282148023) (w 0x54008402b804a 0x3a40774015804a 0x4401280150326 0x54015889a802b)) (q (w 0x8e400e40158022 0xcc5ac800c803b 0x231475e801c8057 0x24a4015891303ba) (w 0x344c0f9809707ea 0x5449e887d114e 0xcc00380050022 0x60c4fb883c8023)))) (q (q (q (w 0x2a00ac05507c2 0x5401d400b824a 0x56012801107d6 0x6cc0058e1b19fd) (w 0x54009803b07c2 0x2e0088005004a 0x18200ac7091171 0x5404480231f22)) (q (w 0x2c4778907024a 0x2e00880050f46 0xd7c01283f500ad 0x33a00ac0050f46) (w 0x94026801507ca 0x22d200ec00b0066 0x44012801d0052 0x741f28414803b))) (q (q (w 0x760058033004a 0x2472014c02507c9 0x219c4838029002a 0xea005c00b003a) (w 0x3a41294015805e 0x2c0088025002a 0x76012813e802b 0x126c3c386e116cd)) (q (w 0xa3c0b9857f0bc6 0x247445c80310eaa 0x942b08029082a 0xe7400287a30066) (w 0x44005801d11de 0x287c01a402b802a 0x22e401883c906a6 0x23bc0158029082a))))))) (q (q (q (q (q (q (w 0x2c1ce8015003a 0x440028033004a 0xf8416d89b08017 0x24f401288fb079a) (w 0x4c49e4015800e 0x3200ec0070016 0xcc00a801d007e 0x7c005801102be)) (q (w 0x1c008800b127a 0x22ec1e58ae08017 0x12b446e80690446 0x21ac22980330d0a) (w 0x134c22880090006 0xe005893309b6 0x12445d83cb05d1 0x9400189470072))) (q (q (w 0x255400389511266 0x14019800b0002 0xc1f288f08007 0x1448480250d6e) (w 0x8e431740038016 0x139c35b40098d0e 0xf447880091176 0x2554001889d0b3e)) (q (w 0xcc01289090002 0x24cc22b8451000a 0xe003800b12a2 0x27dc09382db089d) (w 0x247a004c3bf1976 0x11540028e0907ca 0xc00488f108ae 0x94499800712a2)))) (q (q (q (w 0x1631280038016 0x252c0d683511165 0x153445640078006 0xc6c3f4873f0936) (w 0x5c186804f0036 0x2600184250156 0x134431f8059072d 0x179456a83cf04b6)) (q (w 0x2e00181250156 0xdd424d89bf08b5 0x62418d873d06ee 0x2ac00b830d0012) (w 0x882004c003084a 0x2fba006c003024a 0x11840a984ad04e6 0x1bd411180690d16))) (q (q (w 0xd244a582e311ea 0xc00b88950156 0x11f40014007800e 0x5612d80028023) (w 0xa00dc6d10005 0x1a64001401d8c32 0x961288002803f 0xa002c0051531)) (q (w 0x3614001402985c2 0xbe35080028057 0xa018c9270005 0x266c0014033860e) (w 0xde5628002806b 0xa01cc8230005 0x350c001403b827a 0xfe1d68002807b))))) (q (q (q (q (w 0xa020cd990005 0x33a40014043863e 0x1265648002808f 0xa026c1750005) (w 0x1bbc001405190d2 0x1565fa800280a7 0xa00bc0170005 0x19d400140578cd2)) (q (w 0x16e055800280b3 0xa02fc0950005 0x19c4001406196ea 0x1965b7800280c7) (w 0xa034c3a90005 0x1344001406b876e 0x1be1ed800280db 0xa038cf670005))) (q (q (w 0x26840014073858e 0x1f62f8800280ef 0xa03fc0e10005 0xc44001408185e6) (w 0x2160eb80028107 0xa044c0910005 0xc3c001408b87f6 0x2461308002811b)) (q (w 0xa04ac2570005 0x3b400140978812 0x26e06880028133 0xa04ec18d0005) (w 0x5c4001409f8266 0x8601080028143 0xa051cea10005 0x42c001404f809e)))) (q (q (q (w 0xb60168002814b 0xa053cbc10005 0x45c00140a98176 0xd603a80348007) (w 0x1de422c857304b9 0x1d610d807f0142 0x447e8617000d 0x3684486400791d6)) (q (w 0x23400387af116a 0x226a003c21b0102 0x88c003808d8026 0x23ba003c0610122) (w 0x88c4b980150026 0x28420988ea8143 0x18404680150446 0x2aec0174015800e))) (q (q (w 0x2861338213011b 0x2843f4897311f9 0x4111807f00b6 0x225c20b88b48143) (w 0x18400380a111d6 0x28740464007802a 0x9403f805b0c2e 0x54009893e802b)) (q (w 0x4c48340158002 0x1e0308007002a 0x86c0458075012d 0x1d665580a8802b) (w 0x182003c0070072 0x1fc016854d0092 0x1c00988ef0073 0xc052803a8093)))))) (q (q (q (q (q (w 0x22410d85d71786 0x2742b0804b07f2 0x1c024801300fe 0x14c1338050800f) (w 0x1c04d80208077 0x12607480a88043 0x86c040805191de 0x56009805b002a)) (q (w 0x18c03581b105e1 0x442d184bf00ae 0x142008c015000e 0x1c2cf80350026) (w 0x28741ba807a806b 0x1fa401b8035024a 0x16c2cf86170a92 0x12201ac07f000e))) (q (q (w 0xd404780070136 0x5404783f90096 0xbf201ac0350026 0x1de201bc3010652) (w 0xdc61a404b80fe 0x5c027804b0bae 0x2c006805b0036 0x2e0098035000e)) (q (w 0x36003809b0021 0x1d2008c1230145 0x1c004800b001a 0x4427540098016) (w 0x175c5a6808306fa 0x158403f80070a96 0x167c00787e88017 0xea003c00700b6)))) (q (q (q (w 0x1c24d801318b2 0x2c010801500fe 0xba003c00d0012 0x158403f80070006) (w 0x2401c80090016 0x1e04a805e8007 0x12fc24c885500b1 0x1c004c61700b6)) (q (w 0xaa003c21b0092 0x1a005c01701d2 0x241c000893f07da 0xc009893d11de) (w 0x3602d8030800f 0x1c428580090081 0x16c017801b002e 0x3449f807f0006))) (q (q (w 0x241c0098001000e 0x2c47740078026 0x2f408e40098026 0x1fc212805b1956) (w 0xba003c00700ea 0x24f42e8855d08c2 0x26403f802d0a76 0xe00380090006)) (q (w 0x582003c54d0109 0x1dc03f88ef01d2 0x6c07487748013 0x2e03b88ef00fe) (w 0x1fc0378bc300e1 0x377c0e4400d80ee 0x241c1eb8e1b009a 0x3e00180771172))))) (q (q (q (q (w 0x7449f85490089 0x1fc2e38bc30202 0x34007807100ee 0x226c005807f0036) (w 0x21c44d400f80ee 0x4603b800f127a 0x1184014801f1879 0x32dc2e380f70aca)) (q (w 0x226c005809100e2 0x24f400888b900fe 0x59a009c077001e 0x31f46a8840b081e) (w 0x7cc59f81090ba2 0x22e4340801300ba 0x24f444d87a30022 0xc00788671266))) (q (q (w 0x32ac0b0400f80ee 0x1f2008c07700fe 0x57c007c00f1956 0x1cc7ca809e8027) (w 0x1dc03388b900da 0x4e0098003001e 0x51c0a18475144d 0x24fc1b9859f007e)) (q (w 0x8c0008007123a 0x3c3d18009024a 0x69a000c00300ee 0x25740a281bd00f2) (w 0x14946bb8025117a 0x241c1e1837100ca 0xf402585d70002 0x44002800d0026)))) (q (q (q (w 0xc0078009024a 0x1dc49e400180ee 0x1a0400140058002 0x261e1800e800f) (w 0x22e2006c077120d 0x1dc48e401180ee 0x5613e80028027 0x24ca00bc07710cd)) (q (w 0x1ba4001401d80ee 0x863718002803f 0x12011c5d10009 0x244400740299452) (w 0xb614d80028057 0xa017c077007d 0x1b400740359c36 0x3c0398002806f))) (q (q (w 0x3c03b8f568073 0xe00c80028077 0x3a000c0010bb5 0x12007c077027e) (w 0xe422c4005804e 0x2c01b80690086 0x93401680548033 0x2b8401d80090272)) (q (w 0x2604883730066 0x24c00780350019 0x2c00880090026 0x11a004c21b0032) (w 0x29c018400f88c2 0x6600580370072 0x43400084f30fdd 0xe6401782230342))))))))) (q (q (w 0x1c00b801d0012 0x1fc3bc80190022 0x600583730036 0xec0148025001d) (w 0x2003c00b01ee 0x8400f8013000a 0x2c3d180350296 0xc00d80070046)) (q (w 0x55400c8011002a 0x32000c01b00fe 0x2c00380010056 0x36) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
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
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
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
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  intro h14 h28 h32 h44 h48 h56 h58 h59 h60 h94 h120 h122 h126 h188
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u37 := Z1871
  have u101 := Z1872
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u62 := (R u126 Z3158 126)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2481343 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3599,(R u1 Z6 1),(R u1 Z6 1)⟩,Z811,Z1565,(R (R u48 (R Z2458 u44 44) 48) u176 176)⟩,⟨⟨Z188,Z3923,Z188,Z188⟩,Z935,Z1754,(R u60 Z2656 60)⟩,⟨⟨(R u14 Z447 14),Z4029,(R u14 Z447 14),(R u14 Z447 14)⟩,(R Z1102 u150 150),(R Z1931 u166 166),(R u120 Z2887 120)⟩,⟨⟨Z590,Z4123,Z590,Z590⟩,(R u121 Z1280 121),Z2181,Z3226⟩⟩,⟨⟨⟨Z35,Z3666,Z35,Z35⟩,Z859,Z1589,(R u121 Z2532 121)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3948,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z973,Z1818,(R Z2697 u124 124)⟩,⟨⟨Z480,Z4052,Z480,Z480⟩,(R u71 Z1158 71),(R u101 (R u71 Z1997 71) 101),(R u57 Z2925 57)⟩,⟨Z644,Z1358,Z2258,Z3264⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3820,(R u65 Z69 65),(R u65 Z69 65)⟩,Z883,Z1652,(R Z2592 u122 122)⟩,⟨⟨(R u7 Z341 7),Z3988,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1017,Z1859,Z2772⟩,⟨⟨Z519,(R Z4073 u32 32),Z519,Z519⟩,(R u120 Z1212 120),(R u57 Z2074 57),(R u121 Z3036 121)⟩,⟨Z705,Z1422,(R u101 Z2317 101),Z3328⟩⟩,⟨⟨⟨Z157,Z3906,Z157,Z157⟩,Z908,Z1712,Z2633⟩,⟨⟨(R u1 Z398 1),Z4008,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1054,(R u101 Z1890 101),Z2806⟩,⟨⟨Z547,Z4101,Z547,Z547⟩,(R u57 Z1242 57),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u126 (R u121 Z3138 121) 126)⟩,⟨(R u71 Z746 71),(R Z1469 u157 157),(R u48 Z2385 48),Z3425⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3613,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u1 Z821 1),Z1571,(R u57 Z2490 57)⟩,⟨⟨(R u14 Z261 14),Z3929,(R u14 Z261 14),(R u14 Z261 14)⟩,Z947,Z1760,Z2663⟩,⟨⟨(R u14 Z453 14),Z4036,(R u14 Z453 14),(R u14 Z453 14)⟩,Z1125,(R u101 Z1935 101),(R u120 Z2896 120)⟩,⟨⟨Z595,Z4134,Z595,Z595⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R Z3233 u59 59) u191 191)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3690,(R u1 Z39 1),(R u1 Z39 1)⟩,Z868,Z1594,Z2560⟩,⟨⟨(R u71 Z327 71),Z3952,(R u71 Z327 71),(R u71 Z327 71)⟩,Z983,Z1831,(R u37 Z2712 37)⟩,⟨⟨(R Z487 u78 78),Z4056,(R Z487 u78 78),(R Z487 u78 78)⟩,(R u71 Z1167 71),(R u48 Z2022 48),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R u14 Z653 14),(R (R (R Z1366 u28 28) u59 59) u155 155),(R (R Z2274 u112 112) u124 124),(R u120 Z3299 120)⟩⟩,⟨⟨⟨Z88,Z3854,Z88,Z88⟩,Z892,(R Z1656 u94 94),Z2604⟩,⟨⟨(R u71 Z362 71),Z3993,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1021,Z1867,(R u120 Z2783 120)⟩,⟨⟨Z525,Z4080,Z525,Z525⟩,Z1219,(R u121 Z2093 121),(R u121 Z3040 121)⟩,⟨(R u7 Z716 7),Z1428,(R u48 Z2330 48),Z3359⟩⟩,⟨⟨⟨Z161,(R Z3910 u32 32),Z161,Z161⟩,Z912,Z1727,Z2640⟩,⟨⟨(R u65 Z418 65),Z4016,(R u65 Z418 65),(R u65 Z418 65)⟩,(R Z1070 u69 69),(R u101 Z1896 101),Z2824⟩,⟨⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z4105,(R (R (R Z570 u28 28) u44 44) u140 140),(R (R (R Z570 u28 28) u44 44) u140 140)⟩,(R u57 Z1250 57),Z2148,(R u121 Z3149 121)⟩,⟨Z758,(R Z1495 u94 94),Z2394,Z3445⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3644,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u65 Z843 65),Z1580,(R u57 Z2503 57)⟩,⟨⟨Z289,Z3940,Z289,Z289⟩,Z954,Z1773,Z2677⟩,⟨⟨(R u14 Z457 14),Z4040,(R u14 Z457 14),(R u14 Z457 14)⟩,Z1129,(R u101 Z1939 101),(R u120 Z2906 120)⟩,⟨⟨Z599,Z4142,Z599,Z599⟩,Z1328,Z2217,Z3247⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3703,(R u1 Z45 1),(R u1 Z45 1)⟩,Z875,Z1603,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨(R u71 Z332 71),Z3980,(R u71 Z332 71),(R u71 Z332 71)⟩,(R (R Z995 u28 28) u148 148),(R (R Z1844 u44 44) u164 164),(R u101 Z2732 101)⟩,⟨⟨Z496,Z4064,Z496,Z496⟩,(R u71 Z1174 71),(R u120 Z2049 120),(R u121 Z2938 121)⟩,⟨(R u14 Z668 14),Z1384,(R u37 Z2287 37),Z3319⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3896,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z899,(R u37 (R u1 Z1666 1) 37),Z2613⟩,⟨⟨(R u71 Z368 71),Z4000,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1027,(R u37 Z1873 37),(R u126 (R u120 Z2790 120) 126)⟩,⟨⟨Z532,Z4085,Z532,Z532⟩,(R u120 Z1223 120),(R u121 Z2106 121),(R u57 Z3116 57)⟩,⟨(R u7 Z725 7),Z1437,(R u48 (R u14 Z2342 14) 48),Z3384⟩⟩,⟨⟨⟨Z179,Z3914,Z179,Z179⟩,Z916,Z1734,Z2644⟩,⟨⟨(R u65 Z430 65),Z4020,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1076,(R u101 (R Z1904 u69 69) 101),(R u120 Z2834 120)⟩,⟨⟨Z575,Z4113,Z575,Z575⟩,(R u121 Z1265 121),Z2158,(R u126 Z3192 126)⟩,⟨(R u14 Z769 14),Z1499,Z2427,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3651,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u65 Z851 65),Z1584,(R u121 Z2519 121)⟩,⟨⟨(R u7 Z306 7),Z3944,(R u7 Z306 7),(R u7 Z306 7)⟩,Z966,Z1799,(R u120 Z2685 120)⟩,⟨⟨Z464,Z4045,Z464,Z464⟩,(R u7 Z1145 7),(R u37 (R u7 Z1971 7) 37),(R u120 Z2910 120)⟩,⟨⟨Z618,Z4161,Z618,Z618⟩,(R (R Z1339 u94 94) u122 122),Z2221,Z3260⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3753,(R u65 Z65 65),(R u65 Z65 65)⟩,Z879,Z1638,Z2583⟩,⟨⟨(R u7 Z336 7),(R Z3984 u32 32),(R u7 Z336 7),(R u7 Z336 7)⟩,Z1000,Z1851,(R u101 Z2746 101)⟩,⟨⟨Z509,(R Z4068 u32 32),Z509,Z509⟩,Z1194,(R Z2059 u112 112),(R u121 Z2942 121)⟩,⟨(R (R u14 Z675 14) u142 142),Z1391,(R u101 Z2307 101),Z3323⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3902,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z904,(R u101 (R u65 Z1692 65) 101),(R (R Z2619 u59 59) u179 179)⟩,⟨⟨Z387,Z4004,Z387,Z387⟩,(R Z1044 u5 5),(R u37 Z1880 37),(R u126 Z2796 126)⟩,⟨⟨Z541,Z4091,Z541,Z541⟩,(R u120 Z1227 120),Z2126,(R u57 Z3124 57)⟩,⟨(R u71 Z739 71),(R Z1446 u124 124),(R u126 Z2372 126),Z3390⟩⟩,⟨⟨⟨Z184,Z3919,Z184,Z184⟩,Z922,Z1750,(R u60 Z2649 60)⟩,⟨⟨(R u14 Z441 14),Z4024,(R u14 Z441 14),(R u14 Z441 14)⟩,Z1091,(R u37 Z1908 37),Z2843⟩,⟨⟨Z583,Z4117,Z583,Z583⟩,(R u121 Z1274 121),(R Z2167 u122 122),(R u126 (R (R Z3209 u94 94) u122 122) 126)⟩,⟨Z790,(R u14 Z1517 14),(R u48 Z2444 48),Z3524⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3608,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u1 Z814 1),Z1566,(R (R u48 (R Z2460 u44 44) 48) u176 176)⟩,⟨⟨Z189,Z3924,Z189,Z189⟩,Z940,Z1755,Z2657⟩,⟨⟨Z450,Z4033,Z450,Z450⟩,Z1103,(R u101 Z1932 101),(R u120 Z2888 120)⟩,⟨⟨Z592,Z4130,Z592,Z592⟩,Z1288,Z2185,Z3227⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3668,(R u1 Z36 1),(R u1 Z36 1)⟩,Z864,Z1590,Z2537⟩,⟨⟨(R u71 Z319 71),Z3949,(R u71 Z319 71),(R u71 Z319 71)⟩,Z974,Z1819,Z2700⟩,⟨⟨Z481,Z4053,Z481,Z481⟩,(R u71 Z1161 71),(R u101 (R u71 Z1999 71) 101),(R u57 Z2926 57)⟩,⟨(R (R Z646 u69 69) u78 78),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2264,(R u60 (R u48 Z3270 48) 60)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3823,(R u65 Z70 65),(R u65 Z70 65)⟩,Z884,(R Z1653 u94 94),(R Z2593 u122 122)⟩,⟨⟨(R u7 Z342 7),Z3989,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1018,Z1862,(R (R Z2777 u56 56) u62 62)⟩,⟨⟨Z520,(R Z4074 u32 32),Z520,Z520⟩,Z1213,(R u57 Z2076 57),(R u121 Z3037 121)⟩,⟨(R u7 Z710 7),Z1423,(R u101 Z2320 101),Z3351⟩⟩,⟨⟨⟨Z158,Z3907,Z158,Z158⟩,Z909,Z1723,Z2636⟩,⟨⟨(R u1 Z402 1),Z4009,(R u1 Z402 1),(R u1 Z402 1)⟩,Z1058,(R u101 Z1891 101),Z2817⟩,⟨⟨Z548,Z4102,Z548,Z548⟩,(R u57 Z1244 57),(R (R Z2142 u58 58) u170 170),(R u121 Z3142 121)⟩,⟨(R u71 Z748 71),(R Z1470 u157 157),(R u48 Z2388 48),Z3427⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3632,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u1 Z823 1),Z1572,(R u57 Z2493 57)⟩,⟨⟨(R u14 Z264 14),Z3930,(R u14 Z264 14),(R u14 Z264 14)⟩,Z948,Z1761,(R u60 Z2667 60)⟩,⟨⟨Z454,Z4037,Z454,Z454⟩,(R Z1126 u94 94),(R u101 Z1936 101),(R u120 Z2899 120)⟩,⟨⟨Z596,Z4135,Z596,Z596⟩,(R (R Z1313 u58 58) u154 154),(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R Z3234 u59 59) u191 191)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3694,(R u1 Z41 1),(R u1 Z41 1)⟩,Z869,Z1595,(R (R Z2562 u58 58) u178 178)⟩,⟨⟨(R u71 Z328 71),Z3954,(R u71 Z328 71),(R u71 Z328 71)⟩,(R (R Z991 u28 28) u148 148),(R (R Z1839 u44 44) u164 164),(R u37 Z2716 37)⟩,⟨⟨(R Z488 u78 78),Z4057,(R Z488 u78 78),(R Z488 u78 78)⟩,(R u71 Z1169 71),(R u48 Z2026 48),(R u121 Z2935 121)⟩,⟨(R u14 Z664 14),Z1373,(R (R Z2275 u112 112) u124 124),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3866,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z894,Z1657,Z2606⟩,⟨⟨(R u71 Z364 71),Z3994,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1022,Z1868,(R u126 Z2784 126)⟩,⟨⟨Z526,Z4082,Z526,Z526⟩,Z1220,(R u121 Z2096 121),(R u121 Z3041 121)⟩,⟨(R u7 Z720 7),Z1431,(R u48 (R u14 Z2333 14) 48),Z3373⟩⟩,⟨⟨⟨Z162,Z3911,Z162,Z162⟩,Z913,Z1728,Z2641⟩,⟨⟨(R u65 Z421 65),Z4017,(R u65 Z421 65),(R u65 Z421 65)⟩,(R Z1072 u69 69),(R u101 Z1898 101),(R Z2829 u56 56)⟩,⟨⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z4106,(R (R (R Z571 u28 28) u44 44) u140 140),(R (R (R Z571 u28 28) u44 44) u140 140)⟩,(R u57 Z1251 57),Z2150,(R u121 Z3150 121)⟩,⟨(R u14 Z759 14),(R Z1496 u94 94),Z2401,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3645,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u65 Z845 65),Z1581,(R u57 Z2506 57)⟩,⟨⟨(R (R Z295 u69 69) u78 78),Z3941,(R (R Z295 u69 69) u78 78),(R (R Z295 u69 69) u78 78)⟩,Z958,Z1787,(R u120 Z2679 120)⟩,⟨⟨(R u14 Z458 14),Z4041,(R u14 Z458 14),(R u14 Z458 14)⟩,(R u7 Z1135 7),(R u101 Z1940 101),(R u120 Z2907 120)⟩,⟨⟨(R u14 Z602 14),Z4146,(R u14 Z602 14),(R u14 Z602 14)⟩,(R (R Z1336 u94 94) u122 122),Z2218,Z3253⟩⟩,⟨⟨⟨(R Z61 u130 130),Z3706,(R Z61 u130 130),(R Z61 u130 130)⟩,Z876,Z1604,Z2573⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3981,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R (R Z996 u28 28) u148 148),Z1845,(R u101 Z2736 101)⟩,⟨⟨Z497,(R Z4065 u32 32),Z497,Z497⟩,(R u71 Z1175 71),Z2050,(R u121 Z2939 121)⟩,⟨(R u14 Z671 14),Z1388,(R u37 Z2291 37),Z3320⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3899,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z901,(R u37 (R u1 Z1672 1) 37),(R (R Z2615 u59 59) u179 179)⟩,⟨⟨(R u71 Z369 71),Z4001,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1028,(R u37 Z1874 37),(R u120 Z2792 120)⟩,⟨⟨Z535,Z4086,Z535,Z535⟩,(R u120 Z1224 120),(R u121 Z2109 121),(R u57 Z3117 57)⟩,⟨(R Z728 u143 143),(R Z1442 u124 124),(R u48 (R u14 Z2344 14) 48),Z3385⟩⟩,⟨⟨⟨Z181,Z3915,Z181,Z181⟩,Z917,Z1735,Z2645⟩,⟨⟨(R u65 Z431 65),Z4021,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1080,Z1905,(R u120 Z2837 120)⟩,⟨⟨Z576,Z4114,Z576,Z576⟩,(R u121 Z1268 121),Z2161,(R u126 (R Z3205 u122 122) 126)⟩,⟨(R u48 (R u14 Z771 14) 48),Z1505,(R Z2430 u112 112),Z3506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3661,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u65 Z853 65),Z1585,(R u121 Z2523 121)⟩,⟨⟨(R u7 Z314 7),(R Z3945 u32 32),(R u7 Z314 7),(R u7 Z314 7)⟩,Z968,Z1813,(R u120 Z2686 120)⟩,⟨⟨Z469,Z4049,Z469,Z469⟩,(R u7 Z1146 7),(R u37 (R u7 Z1973 7) 37),(R u120 Z2911 120)⟩,⟨(R Z625 u5 5),(R (R Z1340 u94 94) u122 122),Z2222,Z3261⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3756,(R u65 Z66 65),(R u65 Z66 65)⟩,Z880,Z1640,(R Z2588 u122 122)⟩,⟨⟨(R u7 Z338 7),Z3985,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1001,Z1852,Z2748⟩,⟨⟨Z512,(R Z4069 u32 32),Z512,Z512⟩,(R (R Z1206 u32 32) u56 56),Z2064,(R u121 Z2943 121)⟩,⟨(R (R u14 Z676 14) u142 142),Z1392,(R u101 Z2310 101),Z3324⟩⟩,⟨⟨⟨Z141,Z3903,Z141,Z141⟩,Z905,(R u101 (R u65 Z1698 65) 101),(R (R Z2620 u59 59) u179 179)⟩,⟨⟨(R u1 Z389 1),Z4005,(R u1 Z389 1),(R u1 Z389 1)⟩,(R Z1046 u5 5),(R u37 Z1882 37),(R u126 Z2797 126)⟩,⟨⟨Z544,Z4092,Z544,Z544⟩,(R u120 Z1228 120),Z2135,(R u126 (R u121 Z3132 121) 126)⟩,⟨(R u71 Z740 71),Z1447,(R (R Z2377 u78 78) u112 112),Z3412⟩⟩,⟨⟨⟨Z185,Z3920,Z185,Z185⟩,Z924,Z1751,Z2650⟩,⟨⟨Z443,Z4025,Z443,Z443⟩,(R Z1098 u150 150),(R u37 Z1910 37),Z2850⟩,⟨⟨Z585,Z4120,Z585,Z585⟩,(R u121 Z1276 121),(R Z2168 u122 122),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩,⟨Z801,(R (R Z1522 u32 32) u62 62),(R u48 Z2450 48),Z3545⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3609,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u1 Z817 1),Z1568,(R (R u48 (R Z2461 u44 44) 48) u176 176)⟩,⟨⟨Z190,Z3927,Z190,Z190⟩,Z944,Z1758,(R u60 Z2661 60)⟩,⟨⟨(R u14 Z451 14),Z4034,(R u14 Z451 14),(R u14 Z451 14)⟩,Z1109,(R u101 Z1933 101),(R u120 Z2889 120)⟩,⟨⟨Z593,Z4131,Z593,Z593⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2188,Z3231⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3670,(R u1 Z37 1),(R u1 Z37 1)⟩,Z865,Z1591,Z2541⟩,⟨⟨(R u71 Z320 71),Z3950,(R u71 Z320 71),(R u71 Z320 71)⟩,Z976,Z1822,(R u37 Z2703 37)⟩,⟨⟨Z482,Z4054,Z482,Z482⟩,(R u71 Z1163 71),(R u101 (R u71 Z2000 71) 101),(R u57 Z2927 57)⟩,⟨(R (R Z647 u69 69) u78 78),(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R Z2270 u112 112) u124 124),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3824,(R u65 Z71 65),(R u65 Z71 65)⟩,Z885,(R Z1654 u94 94),Z2594⟩,⟨⟨(R u7 Z343 7),Z3990,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1019,Z1865,(R u120 Z2780 120)⟩,⟨⟨Z522,(R Z4078 u32 32),Z522,Z522⟩,(R u120 Z1215 120),(R u57 Z2080 57),(R u121 Z3038 121)⟩,⟨(R u7 Z713 7),Z1425,Z2325,Z3352⟩⟩,⟨⟨⟨Z159,Z3908,Z159,Z159⟩,Z910,Z1724,Z2637⟩,⟨⟨(R Z410 u137 137),Z4011,(R Z410 u137 137),(R Z410 u137 137)⟩,Z1064,(R u101 Z1892 101),Z2819⟩,⟨⟨(R (R Z567 u28 28) u140 140),Z4103,(R (R Z567 u28 28) u140 140),(R (R Z567 u28 28) u140 140)⟩,(R u57 Z1245 57),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z3143 121)⟩,⟨(R u71 Z749 71),(R Z1473 u157 157),(R u48 Z2389 48),Z3430⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3633,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z833 u145 145),(R Z1574 u32 32),(R u57 Z2497 57)⟩,⟨⟨(R u14 Z267 14),Z3937,(R u14 Z267 14),(R u14 Z267 14)⟩,Z950,Z1763,(R u120 Z2674 120)⟩,⟨⟨Z455,Z4038,Z455,Z455⟩,(R Z1127 u94 94),(R u101 Z1937 101),(R u120 Z2901 120)⟩,⟨⟨Z597,Z4139,Z597,Z597⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R Z3236 u59 59) u191 191)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3696,(R u1 Z43 1),(R u1 Z43 1)⟩,Z871,Z1597,(R (R Z2563 u58 58) u178 178)⟩,⟨⟨(R u71 Z330 71),Z3955,(R u71 Z330 71),(R u71 Z330 71)⟩,(R (R Z992 u28 28) u148 148),(R (R Z1842 u44 44) u164 164),(R Z2722 u181 181)⟩,⟨⟨(R Z491 u78 78),Z4059,(R Z491 u78 78),(R Z491 u78 78)⟩,(R u71 Z1171 71),(R u48 Z2029 48),(R u121 Z2936 121)⟩,⟨(R u14 Z665 14),Z1374,Z2276,Z3317⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3868,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z895,(R Z1658 u94 94),Z2607⟩,⟨⟨(R u71 Z365 71),Z3998,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1023,Z1869,Z2786⟩,⟨⟨Z529,Z4083,Z529,Z529⟩,(R u120 Z1221 120),(R u121 Z2100 121),(R Z3050 u124 124)⟩,⟨(R u7 Z722 7),Z1432,(R u14 Z2336 14),Z3375⟩⟩,⟨⟨⟨Z163,Z3912,Z163,Z163⟩,Z914,Z1729,Z2642⟩,⟨⟨(R u65 Z422 65),Z4018,(R u65 Z422 65),(R u65 Z422 65)⟩,(R Z1073 u69 69),(R u101 Z1899 101),(R Z2830 u56 56)⟩,⟨⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z4108,(R (R (R Z572 u28 28) u44 44) u140 140),(R (R (R Z572 u28 28) u44 44) u140 140)⟩,(R u57 Z1253 57),Z2154,(R u126 Z3186 126)⟩,⟨(R u48 (R u14 Z762 14) 48),(R Z1497 u94 94),Z2408,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3647,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u65 Z847 65),Z1582,Z2511⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z3942,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,Z961,Z1788,(R u120 Z2680 120)⟩,⟨⟨(R u14 Z459 14),Z4042,(R u14 Z459 14),(R u14 Z459 14)⟩,(R u7 Z1137 7),(R u101 Z1941 101),(R u120 Z2908 120)⟩,⟨⟨(R u14 Z605 14),Z4153,(R u14 Z605 14),(R u14 Z605 14)⟩,(R (R Z1337 u94 94) u122 122),Z2219,Z3258⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3750,(R u65 Z63 65),(R u65 Z63 65)⟩,Z877,Z1605,Z2577⟩,⟨⟨Z334,Z3982,Z334,Z334⟩,Z997,Z1848,(R u101 Z2742 101)⟩,⟨⟨Z499,(R Z4066 u32 32),Z499,Z499⟩,Z1182,(R u120 Z2053 120),(R u121 Z2940 121)⟩,⟨(R (R u14 Z673 14) u142 142),Z1389,(R Z2299 u173 173),Z3321⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3900,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z902,(R u37 (R u1 Z1677 1) 37),(R (R Z2616 u59 59) u179 179)⟩,⟨⟨(R u71 Z370 71),(R Z4002 u32 32),(R u71 Z370 71),(R u71 Z370 71)⟩,Z1032,(R u37 Z1876 37),(R u126 (R u120 Z2793 120) 126)⟩,⟨⟨Z538,Z4087,Z538,Z538⟩,Z1225,Z2112,(R u57 Z3118 57)⟩,⟨(R u71 Z733 71),(R Z1444 u124 124),(R u14 Z2347 14),Z3386⟩⟩,⟨⟨⟨Z182,Z3916,Z182,Z182⟩,Z919,Z1737,Z2646⟩,⟨⟨Z436,Z4022,Z436,Z436⟩,Z1087,(R u37 Z1906 37),(R u120 Z2839 120)⟩,⟨⟨Z577,Z4115,Z577,Z577⟩,(R u121 Z1270 121),(R Z2164 u122 122),(R u126 (R (R Z3206 u94 94) u122 122) 126)⟩,⟨(R u48 (R u14 Z773 14) 48),(R u14 Z1506 14),(R Z2432 u112 112),Z3519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3663,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u65 Z854 65),Z1586,(R u121 Z2525 121)⟩,⟨⟨(R u7 Z315 7),Z3946,(R u7 Z315 7),(R u7 Z315 7)⟩,Z969,Z1814,Z2689⟩,⟨⟨Z470,(R Z4050 u32 32),Z470,Z470⟩,(R u7 Z1148 7),(R u37 (R u7 Z1974 7) 37),(R u57 Z2923 57)⟩,⟨Z637,Z1341,Z2251,Z3262⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3767,(R u65 Z67 65),(R u65 Z67 65)⟩,Z881,Z1642,(R Z2589 u122 122)⟩,⟨⟨(R u7 Z339 7),Z3986,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1004,Z1853,Z2753⟩,⟨⟨Z514,(R Z4070 u32 32),Z514,Z514⟩,(R (R Z1207 u32 32) u56 56),(R u57 Z2067 57),(R u121 Z2944 121)⟩,⟨(R (R u14 Z677 14) u142 142),Z1393,(R u101 Z2311 101),Z3325⟩⟩,⟨⟨⟨Z155,Z3904,Z155,Z155⟩,Z906,(R u101 (R u65 Z1703 65) 101),Z2630⟩,⟨⟨(R u1 Z392 1),Z4006,(R u1 Z392 1),(R u1 Z392 1)⟩,(R Z1049 u5 5),(R u37 (R Z1888 u5 5) 37),Z2798⟩,⟨⟨Z545,Z4093,Z545,Z545⟩,Z1235,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u126 (R u121 Z3136 121) 126)⟩,⟨(R u71 Z742 71),Z1449,Z2382,Z3413⟩⟩,⟨⟨⟨Z186,Z3921,Z186,Z186⟩,Z926,Z1752,Z2651⟩,⟨⟨Z444,Z4026,Z444,Z444⟩,(R Z1100 u150 150),(R u37 Z1911 37),Z2858⟩,⟨⟨Z587,Z4121,Z587,Z587⟩,(R u121 Z1277 121),(R Z2169 u122 122),Z3211⟩,⟨(R (R Z806 u78 78) u112 112),Z1553,(R (R u48 (R Z2456 u44 44) 48) u176 176),Z3550⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3610,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u1 Z819 1),Z1569,Z2488⟩,⟨⟨(R u14 Z258 14),Z3928,(R u14 Z258 14),(R u14 Z258 14)⟩,Z945,Z1759,(R u60 Z2662 60)⟩,⟨⟨(R u14 Z452 14),(R Z4035 u32 32),(R u14 Z452 14),(R u14 Z452 14)⟩,(R Z1124 u94 94),(R u101 Z1934 101),(R u120 Z2893 120)⟩,⟨⟨Z594,Z4132,Z594,Z594⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R Z3232 u59 59) u191 191)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3689,(R u1 Z38 1),(R u1 Z38 1)⟩,Z866,Z1592,Z2557⟩,⟨⟨(R u71 Z321 71),Z3951,(R u71 Z321 71),(R u71 Z321 71)⟩,Z982,Z1825,(R u37 Z2710 37)⟩,⟨⟨Z486,Z4055,Z486,Z486⟩,(R u71 Z1165 71),Z2011,(R u57 Z2928 57)⟩,⟨(R (R Z649 u69 69) u78 78),(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R Z2272 u112 112) u124 124),(R u126 Z3294 126)⟩⟩,⟨⟨⟨Z87,Z3825,Z87,Z87⟩,Z891,(R Z1655 u94 94),Z2601⟩,⟨⟨(R u7 Z344 7),Z3991,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1020,Z1866,(R u126 (R u120 Z2781 120) 126)⟩,⟨⟨Z523,Z4079,Z523,Z523⟩,(R u120 Z1217 120),Z2086,(R u121 Z3039 121)⟩,⟨(R u7 Z714 7),Z1426,Z2329,Z3353⟩⟩,⟨⟨⟨Z160,(R Z3909 u32 32),Z160,Z160⟩,Z911,Z1726,Z2639⟩,⟨⟨(R u65 Z415 65),Z4012,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1067,(R u101 Z1895 101),Z2821⟩,⟨⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z4104,(R (R (R Z569 u28 28) u44 44) u140 140),(R (R (R Z569 u28 28) u44 44) u140 140)⟩,(R u57 Z1248 57),Z2144,(R u121 Z3144 121)⟩,⟨(R u71 Z751 71),(R Z1494 u94 94),(R u48 Z2392 48),Z3443⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3635,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u65 Z840 65),(R Z1577 u32 32),(R u57 Z2499 57)⟩,⟨⟨(R Z270 u5 5),Z3938,(R Z270 u5 5),(R Z270 u5 5)⟩,Z952,Z1765,Z2676⟩,⟨⟨Z456,Z4039,Z456,Z456⟩,(R Z1128 u94 94),(R u101 Z1938 101),(R u120 Z2903 120)⟩,⟨⟨Z598,Z4141,Z598,Z598⟩,Z1322,Z2200,(R (R Z3237 u59 59) u191 191)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3701,(R u1 Z44 1),(R u1 Z44 1)⟩,Z873,Z1598,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨(R u71 Z331 71),Z3959,(R u71 Z331 71),(R u71 Z331 71)⟩,(R (R Z994 u28 28) u148 148),(R (R Z1843 u44 44) u164 164),(R u101 Z2729 101)⟩,⟨⟨Z493,Z4060,Z493,Z493⟩,(R u71 Z1172 71),(R Z2034 u56 56),(R u121 Z2937 121)⟩,⟨(R u14 Z667 14),Z1375,(R u37 Z2278 37),Z3318⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3895,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z897,Z1659,Z2610⟩,⟨⟨(R u71 Z367 71),Z3999,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1025,Z1870,(R u126 Z2788 126)⟩,⟨⟨Z531,Z4084,Z531,Z531⟩,Z1222,(R u121 Z2102 121),Z3105⟩,⟨(R u7 Z723 7),Z1434,(R u48 Z2340 48),Z3382⟩⟩,⟨⟨⟨Z164,Z3913,Z164,Z164⟩,Z915,Z1732,Z2643⟩,⟨⟨(R u65 Z424 65),(R Z4019 u32 32),(R u65 Z424 65),(R u65 Z424 65)⟩,(R Z1075 u69 69),(R u101 Z1901 101),(R u120 Z2833 120)⟩,⟨⟨Z573,Z4109,Z573,Z573⟩,(R u57 Z1254 57),Z2156,(R u126 Z3187 126)⟩,⟨(R u48 Z765 48),(R Z1498 u94 94),Z2420,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3649,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u65 Z849 65),Z1583,(R u121 Z2516 121)⟩,⟨⟨(R u7 Z304 7),Z3943,(R u7 Z304 7),(R u7 Z304 7)⟩,Z964,Z1791,Z2683⟩,⟨⟨Z460,Z4044,Z460,Z460⟩,(R u7 Z1139 7),(R u37 (R u7 Z1962 7) 37),(R u120 Z2909 120)⟩,⟨⟨(R u14 Z609 14),Z4157,(R u14 Z609 14),(R u14 Z609 14)⟩,(R Z1338 u122 122),Z2220,Z3259⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3752,(R u65 Z64 65),(R u65 Z64 65)⟩,Z878,Z1637,Z2580⟩,⟨⟨(R u7 Z335 7),Z3983,(R u7 Z335 7),(R u7 Z335 7)⟩,Z999,Z1849,(R u101 Z2745 101)⟩,⟨⟨Z503,(R Z4067 u32 32),Z503,Z503⟩,Z1183,(R u120 Z2056 120),(R u121 Z2941 121)⟩,⟨(R (R u14 Z674 14) u142 142),Z1390,(R u101 Z2304 101),Z3322⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3901,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z903,(R u37 (R u1 Z1678 1) 37),(R (R Z2618 u59 59) u179 179)⟩,⟨⟨Z386,Z4003,Z386,Z386⟩,Z1041,(R u37 Z1879 37),(R u126 (R u120 Z2794 120) 126)⟩,⟨⟨Z540,Z4088,Z540,Z540⟩,(R u120 Z1226 120),Z2117,(R u57 Z3123 57)⟩,⟨(R u71 Z736 71),(R Z1445 u124 124),(R u126 Z2361 126),Z3388⟩⟩,⟨⟨⟨Z183,Z3918,Z183,Z183⟩,Z921,Z1749,Z2647⟩,⟨⟨Z440,Z4023,Z440,Z440⟩,Z1090,(R u37 Z1907 37),(R u120 Z2841 120)⟩,⟨⟨Z581,Z4116,Z581,Z581⟩,(R u121 Z1271 121),(R Z2166 u122 122),(R u126 (R (R Z3207 u94 94) u122 122) 126)⟩,⟨(R u48 Z776 48),(R u14 Z1508 14),(R u48 Z2439 48),Z3521⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3665,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u65 Z856 65),Z1588,(R u121 Z2529 121)⟩,⟨⟨(R u7 Z316 7),Z3947,(R u7 Z316 7),(R u7 Z316 7)⟩,Z970,Z1817,(R u120 Z2692 120)⟩,⟨⟨Z476,Z4051,Z476,Z476⟩,(R u7 Z1149 7),(R u101 (R u71 Z1988 71) 101),(R u57 Z2924 57)⟩,⟨Z641,Z1353,Z2253,Z3263⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3816,(R u65 Z68 65),(R u65 Z68 65)⟩,Z882,Z1651,(R Z2591 u122 122)⟩,⟨⟨(R u7 Z340 7),Z3987,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1005,Z1858,Z2760⟩,⟨⟨Z515,(R Z4071 u32 32),Z515,Z515⟩,Z1210,(R u57 Z2070 57),(R (R u121 Z2945 121) u122 122)⟩,⟨(R (R u14 Z678 14) u142 142),Z1421,(R u101 Z2313 101),Z3327⟩⟩,⟨⟨⟨Z156,Z3905,Z156,Z156⟩,Z907,(R u101 (R u65 Z1704 65) 101),Z2632⟩,⟨⟨(R u1 Z396 1),Z4007,(R u1 Z396 1),(R u1 Z396 1)⟩,Z1051,(R u101 Z1889 101),(R u126 Z2799 126)⟩,⟨⟨Z546,Z4094,Z546,Z546⟩,(R u57 Z1239 57),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u126 (R u121 Z3137 121) 126)⟩,⟨(R u71 Z745 71),Z1461,(R u48 Z2383 48),Z3424⟩⟩,⟨⟨⟨Z187,Z3922,Z187,Z187⟩,Z932,Z1753,(R u60 Z2655 60)⟩,⟨⟨(R u14 Z446 14),Z4028,(R u14 Z446 14),(R u14 Z446 14)⟩,(R Z1101 u150 150),(R u37 Z1913 37),(R u120 Z2886 120)⟩,⟨⟨Z588,Z4122,Z588,Z588⟩,(R u121 Z1279 121),Z2170,Z3225⟩,⟨(R (R Z808 u78 78) u112 112),Z1564,(R (R u48 (R Z2457 u44 44) 48) u176 176),Z3551⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
