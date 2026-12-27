import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s2465584 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3359103) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 7449468967) (lf 909391) (lf 958563)) (node (node (lf 7748434236364146507923) (lf 102265050841116) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12617973908) (lf 14832853147) (lf 14020088513050675347516)) (node (node (lf 8117414157133615939724) (lf 13087752250) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 68723570745373) (lf 1013431976714698912) (lf 3227913)) (node (node (lf 30239724216359) (lf 15436734566) (lf 30239724216359) (lf 30239724216359)) (lf 106115691421873) (lf 62129722662957) (lf 3227973))) (node (node (node (lf 1237127) (lf 12482723847) (lf 1237127) (lf 1237127)) (lf 26941055115281) (lf 1728595) (lf 2056371)) (node (node (lf 954848893111279762) (lf 100066832859176) (lf 954848893111279762) (lf 954848893111279762)) (lf 9076653869361651826838) (lf 68725718491165) (lf 69826438225983)) (node (node (lf 14966579355) (lf 13893107776) (lf 14966579355) (lf 14966579355)) (lf 16980091053) (lf 1933541) (lf 3277083)) (node (node (lf 8486322024707295297670) (lf 131955757547606) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 1613893) (lf 139104396091597) (lf 3424597))) (node (node (node (lf 112711552966797) (lf 15301640199) (lf 112711552966797) (lf 112711552966797)) (lf 132503030833321) (lf 117112149942421) (lf 17114783975)) (node (node (lf 18143619768329) (lf 100067101294636) (lf 18143619768329) (lf 18143619768329)) (lf 12953526425) (lf 9298167940976811344076) (lf 9445881518900173848766)) (node (node (lf 87046200935750735069642768) (lf 14362894422) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 69823216705583) (lf 1108016365720617126) (lf 3506473)) (node (node (lf 32438613270563) (lf 139654083887216) (lf 32438613270563) (lf 32438613270563)) (lf 8486466157489704943750) (lf 62129856897071) (lf 3408231))) (node (node (node (lf 5436088337) (lf 10201096216) (lf 5436088337) (lf 5436088337)) (lf 1499315) (lf 5839167561) (lf 8389615675)) (node (node (lf 50031738707987) (lf 102266795671606) (lf 50031738707987) (lf 50031738707987)) (lf 7010609527555859234970) (lf 140202699612375) (lf 17248821441)) (node (node (lf 87650737709102135901454371) (lf 14362001480) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 140200551833759) (lf 7449960491) (lf 3522871)) (node (lf 90673421238059478307651620) (lf 1053962173398220994) (lf 62129722499121) (lf 3539313)))) (node (node (node (node (lf 1597587) (lf 3473791) (lf 1597587) (lf 1597587)) (lf 11745452199) (lf 1958095) (lf 974931)) (node (node (lf 46731190509587) (lf 10469572636) (lf 46731190509587) (lf 46731190509587)) (lf 93694038668630720082395158) (lf 1810525) (lf 141304224768237)) (node (node (lf 2214846491) (lf 116560715481146) (lf 2214846491) (lf 2214846491)) (lf 12685107373) (lf 6913040483) (lf 3211535)) (node (node (lf 56628540203047) (lf 17046683727) (lf 56628540203047) (lf 56628540203047)) (lf 9445602264933595545776) (lf 68726792429613) (lf 3457353))) (node (node (node (lf 40134925950981) (lf 1105987) (lf 40134925950981) (lf 40134925950981)) (lf 62125695672337) (lf 14430150867) (lf 8389566549)) (node (node (lf 47832447000599) (lf 13087604776) (lf 47832447000599) (lf 47832447000599)) (lf 31339772715033) (lf 139103053766869) (lf 14093884496544365527102)) (node (node (lf 1318945) (lf 125357211287616) (lf 1318945) (lf 1318945)) (lf 1564735) (lf 1892455) (lf 3178785)) (node (node (lf 89464347826477860678582308) (lf 126458870415456) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 55531042086981) (lf 139104127590573) (lf 3211615))) (node (node (node (lf 1302673) (lf 16107044871) (lf 1302673) (lf 1302673)) (lf 106114751733905) (lf 117112082825364) (lf 16577781943)) (node (node (lf 88520954929301) (lf 13087637548) (lf 88520954929301) (lf 88520954929301)) (lf 1515673) (lf 1826911) (lf 141304359002337)) (node (node (lf 123705863938201) (lf 15302418532) (lf 123705863938201) (lf 123705863938201)) (lf 96111964126363120197550110) (lf 62129454243913) (lf 3309867)) (node (lf 96218878664867) (lf 99135754491495030974873608) (lf 110620845065368920025317422) (lf 3359083))) (node (node (node (lf 11879587985) (lf 13892780056) (lf 11879587985) (lf 11879587985)) (lf 12550856883) (lf 5839069209) (lf 17114833147)) (node (node (lf 102814874558611) (lf 12214403126) (lf 102814874558611) (lf 102814874558611)) (lf 9224218816401005428890) (lf 1843297) (lf 3195139)) (node (node (lf 97867944738979) (lf 16107044936) (lf 97867944738979) (lf 97867944738979)) (lf 9371806279240076607646) (lf 15906726059) (lf 3522875)) (node (lf 130304007577771) (lf 5436448781) (lf 13577312604388730732592) (lf 3539315)))) (node (node (node (node (lf 2483101701) (lf 10469212167) (lf 2483101701) (lf 2483101701)) (lf 16040452263) (lf 62128917192777) (lf 811091)) (node (node (lf 117108257235091) (lf 117658213859356) (lf 117108257235091) (lf 117108257235091)) (lf 93696104730989123407757334) (lf 68725718605909) (lf 141304224522429)) (node (node (lf 2080595991) (lf 126456320278586) (lf 2080595991) (lf 2080595991)) (lf 139100906021037) (lf 1876069) (lf 3326223)) (node (node (lf 100616656707747) (lf 125358553464916) (lf 100616656707747) (lf 100616656707747)) (lf 1597507) (lf 139104396091627) (lf 3260747))) (node (node (node (lf 92919001391241) (lf 1695751) (lf 92919001391241) (lf 92919001391241)) (lf 62126769446929) (lf 14430134419) (lf 8523800663)) (node (node (lf 100615985504407) (lf 116559507521576) (lf 100615985504407) (lf 100615985504407)) (lf 12416639129) (lf 139103322218709) (lf 141304358985919)) (node (node (lf 53330676293663) (lf 139650862661696) (lf 53330676293663) (lf 53330676293663)) (lf 35738356211759) (lf 108203214755541699262988326) (lf 3309861)) (node (node (lf 101716705222823) (lf 126459138850916) (lf 101716705222823) (lf 101716705222823)) (lf 116561924366530) (lf 8855504637150434525356) (lf 3490145))) (node (node (node (lf 1433735) (lf 17046683655) (lf 1433735) (lf 1433735)) (lf 8855301943827497320592) (lf 52232641372183) (lf 17181884600)) (node (node (lf 828746454143238280) (lf 116559775957036) (lf 828746454143238280) (lf 828746454143238280)) (lf 12416524441) (lf 69825498701855) (lf 17249050865)) (node (node (lf 7084274890716363292816) (lf 16107724912) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 106115691372719) (lf 62129454227497) (lf 3457325)) (node (lf 129205167038635) (lf 1679555) (lf 140203773485287) (lf 3244399))) (node (node (node (lf 5570256915) (lf 125354526933016) (lf 5570256915) (lf 5570256915)) (lf 12550824083) (lf 6510157849) (lf 17114816747)) (node (node (lf 1286173) (lf 117659958689846) (lf 1286173) (lf 1286173)) (lf 35738222026781) (lf 53332689952801) (lf 3293443)) (node (node (lf 24741763391493) (lf 14228774996) (lf 24741763391493) (lf 24741763391493)) (lf 35738356228129) (lf 1941613) (lf 3408193)) (node (lf 1062952877965025450) (lf 15906513101) (lf 1153054011731837136) (lf 3219847)))) (node (node (node (node (lf 188423) (lf 11543085063) (lf 188423) (lf 188423)) (lf 62125695688749) (lf 132506252353741) (lf 2056439)) (node (node (lf 10537345173) (lf 131951865233436) (lf 10537345173) (lf 10537345173)) (lf 7010591510958326464662) (lf 68725987057741) (lf 1139548160517701820)) (node (node (lf 10805829783) (lf 12885450816) (lf 10805829783) (lf 10805829783)) (lf 16980123837) (lf 107598678058756990325784612) (lf 3211543)) (node (node (lf 127005338427555) (lf 139652204838996) (lf 127005338427555) (lf 127005338427555)) (lf 811075) (lf 139104127639725) (lf 3211601))) (node (node (node (lf 42334217805837) (lf 14362001415) (lf 42334217805837) (lf 42334217805837)) (lf 132503030849709) (lf 51132995625029) (lf 2089207)) (node (node (lf 6715326495144419672198) (lf 126455112319016) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 101717107875993) (lf 139103053717709) (lf 9445881521099734106334)) (node (node (lf 53330676293661) (lf 1695939) (lf 53330676293661) (lf 53330676293661)) (lf 69823350956063) (lf 135255904018598) (lf 3375401)) (node (node (lf 101166412513416) (lf 131956831289446) (lf 101166412513416) (lf 101166412513416)) (lf 98530627489893313900199942) (lf 62129856929895) (lf 3424613))) (node (node (node (lf 927837191354318982) (lf 94568200896536) (lf 927837191354318982) (lf 927837191354318982)) (lf 3691405347) (lf 1108003719927611542) (lf 2056315)) (node (node (lf 32437673631771) (lf 126455380754476) (lf 32437673631771) (lf 32437673631771)) (lf 94905178115550791936065562) (lf 105785658223678075989245982) (lf 141304224686273)) (node (node (lf 2617548835) (lf 17047249022) (lf 2617548835) (lf 2617548835)) (lf 140200551866551) (lf 7449976939) (lf 3408183)) (node (lf 1417261) (lf 1925327) (lf 1974385) (lf 3408241))) (node (node (node (lf 12013707411) (lf 139648178307096) (lf 12013707411) (lf 12013707411)) (lf 12617973938) (lf 104576584825608357357961242) (lf 16846119099)) (node (node (lf 121506572181645) (lf 131953610063926) (lf 121506572181645) (lf 121506572181645)) (lf 68723570860061) (lf 12986944728738600452128) (lf 3547567)) (node (node (lf 10773096719422698307588) (lf 15034081376) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 11806208975238779568160) (lf 59930565189677) (lf 3522881)) (node (lf 7449485359) (lf 15906611405) (lf 1153054011731607728) (lf 3441021))))) (node (node (node (node (node (lf 1204359) (lf 3383707) (lf 1204359) (lf 1204359)) (lf 7449600047) (lf 1712335) (lf 958515)) (node (node (lf 1220629) (lf 105563585773596) (lf 1220629) (lf 1220629)) (lf 1499191) (lf 16846151899) (lf 14020088513050675216444)) (node (node (lf 8117414155484147122316) (lf 12482838586) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 12953559227) (lf 1153045214564941984) (lf 3178765)) (node (node (lf 56628003282983) (lf 16107044943) (lf 56628003282983) (lf 56628003282983)) (lf 106115691389105) (lf 68727060930637) (lf 3227975))) (node (node (node (lf 1368199) (lf 12483354682) (lf 1368199) (lf 1368199)) (lf 62125695672361) (lf 5839167571) (lf 1728691)) (node (node (lf 1237015) (lf 102265856147496) (lf 1237015) (lf 1237015)) (lf 1515577) (lf 105180088500219139439820828) (lf 14093884496544902529118)) (node (node (lf 12819095703) (lf 116561118134336) (lf 12819095703) (lf 12819095703)) (lf 16980091037) (lf 15839568068) (lf 3326235)) (node (node (lf 1384489) (lf 138552827412566) (lf 1384489) (lf 1384489)) (lf 55530505183301) (lf 139104396091565) (lf 3359067))) (node (node (node (lf 112161729937549) (lf 15301927012) (lf 112161729937549) (lf 112161729937549)) (lf 106114751766673) (lf 121510330671253) (lf 17114783959)) (node (node (lf 2214797335) (lf 102266124582956) (lf 2214797335) (lf 2214797335)) (lf 1581241) (lf 9298167940976811344028) (lf 9408965512754617893054)) (node (node (lf 106113677910169) (lf 15033172035) (lf 106113677910169) (lf 106113677910169)) (lf 69823216705567) (lf 62129454243941) (lf 3522857)) (node (node (lf 58827831877675) (lf 139654889193596) (lf 58827831877675) (lf 58827831877675)) (lf 44535120453701) (lf 69826572574767) (lf 3424615))) (node (node (node (lf 10805715085) (lf 13087473688) (lf 10805715085) (lf 10805715085)) (lf 1532083) (lf 5839167513) (lf 8523833435)) (node (node (lf 10404368998033204142098) (lf 105565330604086) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 9224227824150620029098) (lf 140202699612319) (lf 9482770506746634698944)) (node (node (lf 11476983971) (lf 15033172040) (lf 11476983971) (lf 11476983971)) (lf 7084410014100092207262) (lf 109412288176133265261609002) (lf 3359035)) (node (lf 90673421238059478307602444) (lf 1679437) (lf 13577312605488510992464) (lf 3359091)))) (node (node (node (node (lf 1597603) (lf 3539327) (lf 1597603) (lf 1597603)) (lf 12819226795) (lf 1712209) (lf 974899)) (node (node (lf 46731190542357) (lf 10469629980) (lf 46731190542357) (lf 46731190542357)) (lf 93696104730989123407855654) (lf 53332555817045) (lf 141304224768221)) (node (node (lf 2214846487) (lf 117660227125306) (lf 2214846487) (lf 2214846487)) (lf 12685107357) (lf 7181475939) (lf 3244303)) (node (node (lf 88858040197222780681601030) (lf 17047347326) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 9445602264933595545760) (lf 59930162339885) (lf 3490121))) (node (node (node (lf 22541666230281) (lf 1597575) (lf 22541666230281) (lf 22541666230281)) (lf 35737416572945) (lf 14698586323) (lf 7852564565)) (node (node (lf 84023517438318590189256710) (lf 11274879016) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 35737953443865) (lf 121510733455517) (lf 14093884494345342271550)) (node (node (lf 18144022470681) (lf 126456722931776) (lf 18144022470681) (lf 18144022470681)) (lf 35738356244535) (lf 61029808365639) (lf 3244321)) (node (node (lf 89464347826474012186542088) (lf 131956428636256) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 55531042021381) (lf 130307497500845) (lf 3277151))) (node (node (node (lf 1433745) (lf 16107233392) (lf 1433745) (lf 1433745)) (lf 132504104607913) (lf 990909030104334484) (lf 16577650871)) (node (node (lf 84122774184073) (lf 11543314476) (lf 84122774184073) (lf 84122774184073)) (lf 106115288604825) (lf 69825498701915) (lf 17249067249)) (node (node (lf 106113677861009) (lf 15435874371) (lf 106113677861009) (lf 106113677861009)) (lf 96114251527134608856825886) (lf 62129454243881) (lf 3326251)) (node (lf 102816082665643) (lf 745539) (lf 110621361574202983892762670) (lf 3457387))) (node (node (node (lf 14027071633) (lf 116558433779736) (lf 14027071633) (lf 14027071633)) (lf 12282388643) (lf 6510256201) (lf 16980599019)) (node (node (lf 120409073885339) (lf 12214460470) (lf 120409073885339) (lf 120409073885339)) (lf 9224227823600260169882) (lf 6510338141) (lf 3227907)) (node (node (lf 24741763391523) (lf 16912449608) (lf 24741763391523) (lf 24741763391523)) (lf 1581121) (lf 16040943787) (lf 3277119)) (node (lf 130304812884139) (lf 5167947789) (lf 141303419363565) (lf 3252619)))) (node (node (node (node (lf 4630618117) (lf 10470088732) (lf 4630618117) (lf 4630618117)) (lf 16040583343) (lf 62127843385361) (lf 811059)) (node (node (lf 10537312403) (lf 123155772080156) (lf 10537312403) (lf 10537312403)) (lf 93696104730988573316399126) (lf 68725718605853) (lf 1153060609606910172)) (node (node (lf 6375596059) (lf 131953878499386) (lf 6375596059) (lf 6375596059)) (lf 139100906021021) (lf 107598678076773038304280644) (lf 3358995)) (node (node (lf 127004935774371) (lf 126458065109076) (lf 127004935774371) (lf 127004935774371)) (lf 565315) (lf 132507057873069) (lf 3293515))) (node (node (node (lf 83572548509830) (lf 1695879) (lf 83572548509830) (lf 83572548509830)) (lf 91882494582086001678942224) (lf 14698569875) (lf 8523800631)) (node (node (lf 118209782161559) (lf 117659019165736) (lf 118209782161559) (lf 118209782161559)) (lf 1515703) (lf 123709890928797) (lf 141304358756543)) (node (node (lf 35736342732825) (lf 589891) (lf 35736342732825) (lf 35736342732825)) (lf 35738356211743) (lf 108203214782563847118569510) (lf 3227943)) (node (node (lf 97318121824393) (lf 131956697071716) (lf 97318121824393) (lf 97318121824393)) (lf 125358017388738) (lf 9298240007368015970476) (lf 3514795))) (node (node (node (lf 1433759) (lf 17046757502) (lf 1433759) (lf 1433759)) (lf 8855301943827497287824) (lf 1108007568553951430) (lf 17181884600)) (node (node (lf 828750302635278472) (lf 117659287601196) (lf 828750302635278472) (lf 828750302635278472)) (lf 1531963) (lf 69825364451415) (lf 17249050849)) (node (node (lf 8265006124671624773784) (lf 16912449603) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 106115691372703) (lf 57731139051561) (lf 3522861)) (node (lf 1053937981860438178) (lf 1794253) (lf 8855513644349823500462) (lf 3285391))) (node (node (node (lf 82814444134824463330082835) (lf 126454038577176) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 12685090995) (lf 1794139) (lf 17114816731)) (node (node (lf 85837127663781805736280084) (lf 123157516910646) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 68723839311931) (lf 6510321745) (lf 3326211)) (node (node (lf 55528357437477) (lf 14362001487) (lf 55528357437477) (lf 55528357437477)) (lf 35738222010417) (lf 62129722712165) (lf 3440961)) (node (lf 1062952877763674252) (lf 14832738501) (lf 1153054011731837104) (lf 3375485)))) (node (node (node (node (lf 319495) (lf 11543830572) (lf 319495) (lf 319495)) (lf 35737416622121) (lf 132505178579089) (lf 2023635)) (node (node (lf 117108525703317) (lf 138548935098396) (lf 117108525703317) (lf 117108525703317)) (lf 9076653869361651925158) (lf 68725987057693) (lf 1153060608667254972)) (node (node (lf 12819112095) (lf 13087801408) (lf 12819112095) (lf 12819112095)) (lf 106115557073053) (lf 107598678076771388835266596) (lf 3227927)) (node (node (lf 127005875298467) (lf 123159664394326) (lf 127005875298467) (lf 127005875298467)) (lf 1614019) (lf 139104396091621) (lf 3244369))) (node (node (node (lf 9887797112474236461060) (lf 14362402902) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 106114751783081) (lf 102762974726246480931749908) (lf 2023655)) (node (node (lf 7895918115861830975622) (lf 131952670539816) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12416639145) (lf 121510330736797) (lf 9445881521099734106302)) (node (node (lf 35736342700049) (lf 14227767363) (lf 35736342700049) (lf 35736342700049)) (lf 34638576148527) (lf 130857387475110) (lf 3408169)) (node (node (lf 101166882300040) (lf 138553901154406) (lf 101166882300040) (lf 101166882300040)) (lf 98531217821735768159698950) (lf 69826572574827) (lf 3457381))) (node (node (node (lf 1187857) (lf 100065759117336) (lf 1187857) (lf 1187857)) (lf 3691405331) (lf 1108007568553853078) (lf 8523849851)) (node (node (lf 32437539397651) (lf 131952938975276) (lf 32437539397651) (lf 32437539397651)) (lf 94905178124557991190806554) (lf 123710025195735) (lf 141304224555201)) (node (node (lf 2885984291) (lf 647240) (lf 2885984291) (lf 2885984291)) (lf 140200551866543) (lf 7315742819) (lf 3424567)) (node (lf 26941055131685) (lf 1794243) (lf 62129856946257) (lf 3441009))) (node (node (node (lf 14161191059) (lf 92369446043676) (lf 14161191059) (lf 14161191059)) (lf 103366442500244) (lf 14967087323) (lf 9372081034554964132026)) (node (node (lf 6936696433977169445004) (lf 138550679928886) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 35738221912093) (lf 141302345490653) (lf 3383707)) (node (node (lf 10773348923200854310916) (lf 15301640271) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 11806208975238779502624) (lf 68726792478765) (lf 3547567)) (node (lf 3154468903) (lf 663631) (lf 1153054011597390000) (lf 3473789))))) (node (node (node (node (node (lf 1335431) (lf 3408255) (lf 1335431) (lf 1335431)) (lf 11879702695) (lf 1695943) (lf 1007735)) (node (node (lf 15944596496403) (lf 10469531676) (lf 15944596496403) (lf 15944596496403)) (lf 34638441930803) (lf 14967070875) (lf 14020088513050138345532)) (node (node (lf 8117414157133615890572) (lf 12482895930) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 106115557187757) (lf 1153045214564843680) (lf 3244301)) (node (node (lf 56628540153895) (lf 16107823216) (lf 56628540153895) (lf 56628540153895)) (lf 141300197744817) (lf 68727060930605) (lf 3342663))) (node (node (node (lf 1630343) (lf 12885426183) (lf 1630343) (lf 1630343)) (lf 35737416605713) (lf 6107603027) (lf 137455463973042)) (node (node (lf 30238247673875) (lf 105564391079976) (lf 30238247673875) (lf 30238247673875)) (lf 35737953558569) (lf 123709890978005) (lf 14093884496544902529086)) (node (node (lf 14966579351) (lf 117660629778496) (lf 14966579351) (lf 14966579351)) (lf 139100905906333) (lf 1876164) (lf 3391773)) (node (node (lf 26940786663461) (lf 139652339056726) (lf 26940786663461) (lf 26940786663461)) (lf 55531042054213) (lf 132507057627309) (lf 3490139))) (node (node (node (lf 9961593105864873607174) (lf 15435874311) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 132504104607917) (lf 120960574963908) (lf 17114783927)) (node (node (lf 2214797321) (lf 105564659515436) (lf 2214797321) (lf 2214797321)) (lf 12416524441) (lf 9298167940976811278492) (lf 17249067261)) (node (node (lf 123708011454623) (lf 15033983072) (lf 123708011454623) (lf 123708011454623)) (lf 69823216672815) (lf 57731273498697) (lf 3162411)) (node (lf 10994736874783114616866) (lf 44535120437257) (lf 69826438324327) (lf 3457383))) (node (node (node (lf 11879456905) (lf 10201137176) (lf 11879456905) (lf 11879456905)) (lf 1466531) (lf 6510272585) (lf 8523833403)) (node (node (lf 102815008792731) (lf 12214362166) (lf 102815008792731) (lf 102815008792731)) (lf 9224227824150620029082) (lf 8265145767599913156766) (lf 3162371)) (node (node (lf 12013854883) (lf 15301640264) (lf 12013854883) (lf 12013854883)) (lf 9371810785588751483038) (lf 16040960235) (lf 3391803)) (node (lf 103915728511147) (lf 5436448837) (lf 13577312605488510992432) (lf 3391859)))) (node (node (node (node (lf 106663500726406) (lf 10200743943) (lf 106663500726406) (lf 106663500726406)) (lf 16040452267) (lf 62127843418185) (lf 1007715)) (node (node (lf 46731190509573) (lf 13892812828) (lf 46731190509573) (lf 46731190509573)) (lf 93696104730989123407855638) (lf 68725987057755) (lf 141304224653533)) (node (node (lf 4228128799) (lf 123157785346106) (lf 4228128799) (lf 4228128799)) (lf 16980091067) (lf 6778806307) (lf 3260687)) (node (node (lf 88859811084653856798556166) (lf 117661971955796) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 9445602264933327044768) (lf 110016382146554406048989228) (lf 3195211))) (node (node (node (lf 40134926082057) (lf 589831) (lf 40134926082057) (lf 40134926082057)) (lf 62126769446953) (lf 14295916691) (lf 2023543)) (node (node (lf 100615582834835) (lf 11274936360) (lf 100615582834835) (lf 100615582834835)) (lf 12953526455) (lf 139103053766813) (lf 141304358985967)) (node (node (lf 35736342749213) (lf 131954281152576) (lf 35736342749213) (lf 35736342749213)) (lf 35738356244511) (lf 108203214782563847118798918) (lf 3326241)) (node (node (lf 89464347826477860678582280) (lf 138553498501216) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 97926090784102505085681668) (lf 139104127393965) (lf 3318163))) (node (node (node (lf 1695889) (lf 16912449543) (lf 1695889) (lf 1695889)) (lf 7084346957107568115856) (lf 120960574849172) (lf 17249001657)) (node (node (lf 88520954929289) (lf 11543371820) (lf 88520954929289) (lf 88520954929289)) (lf 12953526441) (lf 53332690034719) (lf 17249067233)) (node (node (lf 123705863905425) (lf 15436636262) (lf 123705863905425) (lf 123705863905425)) (lf 106115691405487) (lf 57731273269289) (lf 3391789)) (node (lf 102815948431523) (lf 12175328519692063703106) (lf 132507192090855) (lf 3309933))) (node (node (node (lf 1812127763) (lf 117657945423896) (lf 1812127763) (lf 1812127763)) (lf 12282388627) (lf 6510256153) (lf 16980599003)) (node (node (lf 120409073868947) (lf 13893025846) (lf 120409073868947) (lf 120409073868947)) (lf 1548349) (lf 53332690051153) (lf 3252619)) (node (node (lf 55528088969251) (lf 17046683720) (lf 55528088969251) (lf 55528088969251)) (lf 35738356260921) (lf 16846250155) (lf 3350935)) (node (lf 130304812916909) (lf 7315628109) (lf 132507192107217) (lf 3449251)))) (node (node (node (node (lf 4630814725) (lf 11274616839) (lf 4630814725) (lf 4630814725)) (lf 1450033) (lf 62128917192721) (lf 679987)) (node (node (lf 117108525670547) (lf 125354795368476) (lf 117108525670547) (lf 117108525670547)) (lf 105015777091751) (lf 68725987057749) (lf 1153060609606910140)) (node (node (lf 6375596055) (lf 138550948364346) (lf 6375596055) (lf 6375596055)) (lf 12953559213) (lf 107598678076773038304280612) (lf 3424531)) (node (node (lf 100617059377319) (lf 131955623329876) (lf 100617059377319) (lf 100617059377319)) (lf 581699) (lf 139104127639781) (lf 3342667))) (node (node (node (lf 24740957921293) (lf 14227767303) (lf 24740957921293) (lf 24740957921293)) (lf 97318524526761) (lf 8043744303020015894674) (lf 7986798647)) (node (node (lf 118209782145171) (lf 123156577386536) (lf 118209782145171) (lf 118209782145171)) (lf 106115288719529) (lf 139103322218701) (lf 140204310257855)) (node (node (lf 53328528777241) (lf 1597512) (lf 53328528777241) (lf 53328528777241)) (lf 69823350956087) (lf 108203214782563297027211302) (lf 3309863)) (node (node (lf 828759099802173576) (lf 138553766936676) (lf 828759099802173576) (lf 828759099802173576)) (lf 1630279) (lf 9298226494919463764140) (lf 3375461))) (node (node (node (lf 1695903) (lf 85772107743256) (lf 1695903) (lf 1695903)) (lf 1466419) (lf 999917328870719638) (lf 2015416)) (node (node (lf 828750302635262088) (lf 123156845821996) (lf 828750302635262088) (lf 828750302635262088)) (lf 94905178124558541550665770) (lf 69825364418591) (lf 17249050817)) (node (node (lf 8265006124671490523280) (lf 16913031292) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 105015911309487) (lf 62129453998121) (lf 3178801)) (node (lf 1053944579064430763) (lf 1925325) (lf 9372026984762365821102) (lf 3342703))) (node (node (node (lf 10134659219) (lf 131951596797976) (lf 10134659219) (lf 10134659219)) (lf 12416606357) (lf 6376104027) (lf 17114816699)) (node (node (lf 85837127663781805736230924) (lf 125356540198966) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 33539064438813) (lf 53332555735073) (lf 3350935)) (node (node (lf 55528088969221) (lf 14362992726) (lf 55528088969221) (lf 55528088969221)) (lf 96716463925156082222497824) (lf 68727060930667) (lf 3473729)) (node (lf 1062952877965025420) (lf 15906480325) (lf 1085498367919390896) (lf 3391869)))) (node (node (node (node (lf 581639) (lf 12214255623) (lf 581639) (lf 581639)) (lf 62126769446959) (lf 132506252353681) (lf 2023603)) (node (node (lf 14295441557) (lf 139648446742556) (lf 14295441557) (lf 14295441557)) (lf 9076653869361651925142) (lf 68725718556749) (lf 2089087)) (node (node (lf 10671579287) (lf 12885491776) (lf 10671579287) (lf 10671579287)) (lf 139101174472877) (lf 107598678076773038304034852) (lf 3277079)) (node (node (lf 6715398561535624495238) (lf 125358687682646) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 1630403) (lf 132507057823949) (lf 3342673))) (node (node (node (lf 9887797121270329483268) (lf 15033171975) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 106114751766697) (lf 121510330785989) (lf 2023639)) (node (node (lf 7896026205551422750854) (lf 138549740404776) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 12416639129) (lf 139103053717661) (lf 9445881521099733975230)) (node (node (lf 53330676293657) (lf 14228676692) (lf 53330676293657) (lf 53330676293657)) (lf 34638576148511) (lf 135255433986214) (lf 3424553)) (node (node (lf 1400875) (lf 139653412798566) (lf 1400875) (lf 1400875)) (lf 963883583311200390) (lf 62129856929839) (lf 3539301))) (node (node (node (lf 1140957193) (lf 102264782405656) (lf 1140957193) (lf 1140957193)) (lf 3959840803) (lf 9076798001593970114710) (lf 8389615723)) (node (node (lf 50029725442067) (lf 138550008840236) (lf 50029725442067) (lf 50029725442067)) (lf 105016045559979) (lf 140202833862875) (lf 17248952545)) (node (node (lf 3422855203) (lf 1695816) (lf 3422855203) (lf 3422855203)) (lf 140200551866527) (lf 7315742763) (lf 3473719)) (node (lf 33538393350181) (lf 1925315) (lf 62129856946225) (lf 3457393))) (node (node (node (lf 10403111059) (lf 94568469331996) (lf 10403111059) (lf 10403111059)) (lf 12349489300) (lf 14832853203) (lf 2072701)) (node (node (lf 8117288054694580748428) (lf 139650191573046) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 68723839311917) (lf 123710025212065) (lf 3178761)) (node (node (lf 1368103) (lf 15302516836) (lf 1368103) (lf 1368103)) (lf 11806208975238511067168) (lf 68727060930661) (lf 3178821)) (node (lf 7449468971) (lf 647239) (lf 974965) (lf 3506557))))) (node (node (node (node (node (lf 1335443) (lf 3441023) (lf 1335443) (lf 1335443)) (lf 12819243183) (lf 1827023) (lf 974947)) (node (node (lf 46730922074131) (lf 13087506460) (lf 46730922074131) (lf 46730922074131)) (lf 30239992635415) (lf 9224371956933029675162) (lf 14020088509751603462204)) (node (node (lf 1302559) (lf 13893058618) (lf 1302559) (lf 1302559)) (lf 139101174472891) (lf 1153045214430625952) (lf 3162383)) (node (node (lf 56628540137507) (lf 16913129596) (lf 56628540137507) (lf 56628540137507)) (lf 7121298999747529801888) (lf 68726792429645) (lf 3375433))) (node (node (node (lf 22541666164741) (lf 12886007872) (lf 22541666164741) (lf 22541666164741)) (lf 62126769446957) (lf 5704933395) (lf 8389566565)) (node (node (lf 30238650343447) (lf 11274838056) (lf 30238650343447) (lf 30238650343447)) (lf 35737953558553) (lf 139103322218715) (lf 14093884496544902398014)) (node (node (lf 14966841503) (lf 123158187999296) (lf 14966841503) (lf 14966841503)) (lf 9298023808194401632412) (lf 15839568068) (lf 3522845)) (node (node (lf 57727649128487) (lf 125359358771296) (lf 57727649128487) (lf 57727649128487)) (lf 55530236715013) (lf 139104127590605) (lf 3277149))) (node (node (node (lf 1187975) (lf 15436144742) (lf 1187975) (lf 1187975)) (lf 132503030833297) (lf 120960574963860) (lf 16577781975)) (node (node (lf 84626873552489231146975240) (lf 11543273516) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 1515689) (lf 9298167940976408625308) (lf 141304359002353)) (node (node (lf 106113677893785) (lf 15301640259) (lf 106113677893785) (lf 106113677893785)) (lf 69823216672799) (lf 57731273498665) (lf 3195179)) (node (lf 10994736881380318601250) (lf 5436416009) (lf 69826438291503) (lf 3539303))) (node (node (node (lf 14026940553) (lf 10201194520) (lf 14026940553) (lf 14026940553)) (lf 1466515) (lf 6510272537) (lf 8255135803)) (node (node (lf 120407194837147) (lf 13087719478) (lf 120407194837147) (lf 120407194837147)) (lf 9224227824150619963546) (lf 9371954918371161129118) (lf 3187075)) (node (node (lf 12013887651) (lf 15435874376) (lf 12013887651) (lf 12013887651)) (lf 9371810785588483047582) (lf 16846266603) (lf 3440955)) (node (lf 97318390292621) (lf 6241787981) (lf 13577312605488242360368) (lf 3424627)))) (node (node (node (node (lf 872488965) (lf 10201653272) (lf 872488965) (lf 872488965)) (lf 12819226791) (lf 62128917192781) (lf 1007667)) (node (node (lf 10268876947) (lf 116558702215196) (lf 10268876947) (lf 10268876947)) (lf 93696104703966975552176150) (lf 53332555816989) (lf 141304224653501)) (node (node (lf 6375612447) (lf 125356808634426) (lf 6375612447) (lf 6375612447)) (lf 103916399599773) (lf 7181492323) (lf 3293455)) (node (node (lf 88859811120685952352403462) (lf 123159530176596) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 9445602263833815416992) (lf 132507057873125) (lf 3244363))) (node (node (node (lf 79791760533807327459983364) (lf 1105992) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 62125695639569) (lf 14698602707) (lf 8523800679)) (node (node (lf 118207768879251) (lf 13892911144) (lf 118207768879251) (lf 118207768879251)) (lf 12416639145) (lf 123709890928845) (lf 141304358985951)) (node (node (lf 35736342749209) (lf 138551351017536) (lf 35736342749209) (lf 35736342749209)) (lf 69823350956091) (lf 108203214782563847118798886) (lf 3359011)) (node (node (lf 89464347826477860678565896) (lf 139653010145376) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 125908377247941) (lf 9298240007368016167116) (lf 3342687))) (node (node (node (lf 1302663) (lf 16912539772) (lf 1302663) (lf 1302663)) (lf 8855234388183685070992) (lf 1761367) (lf 2097398)) (node (node (lf 828750302635278484) (lf 13892943916) (lf 828750302635278484) (lf 828750302635278484)) (lf 12953526425) (lf 69825498701911) (lf 17249067201)) (node (node (lf 123708011454617) (lf 16107044931) (lf 123708011454617) (lf 123708011454617)) (lf 106115691405471) (lf 62129454227529) (lf 3440941)) (node (lf 129204227498147) (lf 1695949) (lf 140203907735783) (lf 3211631))) (node (node (node (lf 3422773267) (lf 123155503644696) (lf 3422773267) (lf 3422773267)) (lf 12550824099) (lf 5704851481) (lf 16980598971)) (node (node (lf 981871590655615122) (lf 116560447045686) (lf 981871590655615122) (lf 981871590655615122)) (lf 35738222026797) (lf 6510338129) (lf 3285391)) (node (node (lf 55528357404707) (lf 14227767375) (lf 55528357404707) (lf 55528357404707)) (lf 35738356228145) (lf 1126030764565946538) (lf 3375425)) (node (lf 846773498580123788) (lf 14027432133) (lf 141303419347121) (lf 3187075)))) (node (node (node (node (lf 73735) (lf 11275395112) (lf 73735) (lf 73735)) (lf 35737416622125) (lf 101553310987325458780586000) (lf 111830139851395718072385586)) (node (node (lf 14295408787) (lf 126454307012636) (lf 14295408787) (lf 14295408787)) (lf 105015642742935) (lf 53332555767837) (lf 1153060609606779068)) (node (node (lf 6375858207) (lf 139650460008506) (lf 6375858207) (lf 6375858207)) (lf 12953559197) (lf 107598382910851810972958756) (lf 3490067)) (node (node (lf 127005875314855) (lf 138552693194836) (lf 127005875314855) (lf 127005875314855)) (lf 680003) (lf 130307900350637) (lf 3178833))) (node (node (node (lf 24740957888517) (lf 14228185172) (lf 24740957888517) (lf 24740957888517)) (lf 106114751783085) (lf 1744981) (lf 7986667575)) (node (node (lf 118209782210711) (lf 125355600674856) (lf 118209782210711) (lf 118209782210711)) (lf 12953526455) (lf 139103322218653) (lf 140203773386943)) (node (node (lf 35736342732817) (lf 1695811) (lf 35736342732817) (lf 35736342732817)) (lf 69823350956079) (lf 135255904018630) (lf 3326247)) (node (node (lf 101166882300070) (lf 139653278580836) (lf 101166882300070) (lf 101166882300070)) (lf 56630687899719) (lf 1957999) (lf 3391845))) (node (node (node (lf 1695919) (lf 92369177608216) (lf 1695919) (lf 1695919)) (lf 3959873587) (lf 1108007568553951382) (lf 2097336)) (node (node (lf 1269787) (lf 125355869110316) (lf 1269787) (lf 1269787)) (lf 94905178124558541550665754) (lf 105784551419033653416149022) (lf 141304224686305)) (node (node (lf 1335331) (lf 17046683715) (lf 1335331) (lf 1335331)) (lf 105015911309471) (lf 1925227) (lf 3359031)) (node (lf 1053944579064422562) (lf 1794255) (lf 9372022478413690945710) (lf 3375473))) (node (node (node (lf 10403094675) (lf 138548666662936) (lf 10403094675) (lf 10403094675)) (lf 12685090965) (lf 6376087579) (lf 16846250171)) (node (node (lf 121506572230805) (lf 126456051843126) (lf 121506572230805) (lf 121506572230805)) (lf 68723570860077) (lf 6510223393) (lf 3482023)) (node (node (lf 55528357404677) (lf 15033172047) (lf 55528357404677) (lf 55528357404677)) (lf 11806208975238779568176) (lf 68726792478821) (lf 3506497)) (node (lf 3288719399) (lf 13758931085) (lf 9445818464107209818288) (lf 3416479)))) (node (node (node (node (lf 1122439) (lf 12214919222) (lf 1122439) (lf 1122439)) (lf 35737416605737) (lf 1008921229322190992) (lf 2056403)) (node (node (lf 14295474325) (lf 94569274638376) (lf 14295474325) (lf 14295474325)) (lf 9076626847213796245654) (lf 68725718556701) (lf 69827243663455)) (node (node (lf 12819095707) (lf 12885549120) (lf 12819095707) (lf 12819095707)) (lf 12684992669) (lf 15839568068) (lf 3424537)) (node (node (lf 8486322024707362447494) (lf 126458199326806) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 1728707) (lf 132507057823917) (lf 3391829))) (node (node (node (lf 95118293082253) (lf 15033491552) (lf 95118293082253) (lf 95118293082253)) (lf 97318390276241) (lf 121510330785941) (lf 2023607)) (node (node (lf 1253401) (lf 139649252048936) (lf 1253401) (lf 1253401)) (lf 12953526441) (lf 139103053652125) (lf 9445881521099197104318)) (node (node (lf 53330676293649) (lf 14362001475) (lf 53330676293649) (lf 53330676293649)) (lf 69823216705591) (lf 1108016365720617126) (lf 3457321)) (node (node (lf 32438747504683) (lf 138554572243056) (lf 32438747504683) (lf 32438747504683)) (lf 1035941177349128326) (lf 69826572574823) (lf 3359079))) (node (node (node (lf 5435957261) (lf 105563317338136) (lf 5435957261) (lf 5435957261)) (lf 3959840787) (lf 6510272597) (lf 8389615707)) (node (node (lf 50031738724379) (lf 139649520484396) (lf 50031738724379) (lf 50031738724379)) (lf 138001394393243) (lf 140202833862871) (lf 17248952513)) (node (node (lf 2886000675) (lf 14227767368) (lf 2886000675) (lf 2886000675)) (lf 140200551833775) (lf 7449960547) (lf 3506487)) (node (lf 59927477723173) (lf 1925339) (lf 62129856716849) (lf 3482023))) (node (node (node (lf 12013723795) (lf 100066027552796) (lf 12013723795) (lf 12013723795)) (lf 12617924756) (lf 16846135515) (lf 14020088513050675347548)) (node (node (lf 8117414157133615939732) (lf 105565599039546) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 68723839311901) (lf 1153045214564942032) (lf 3211529)) (node (node (lf 30239321546787) (lf 15435874383) (lf 30239321546787) (lf 30239321546787)) (lf 11806208974138999439392) (lf 62129722662989) (lf 3195205)) (node (lf 4228243495) (lf 778319) (lf 1007733) (lf 3539325))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6260c485c10a5d 0xa9429786130515 0xb1c32a49c5830a 0x19c433983e0938f) (w 0x272e18a82789393 0x8cc38387ef0ea9 0x1bd43794233808a 0x198434046f38002)) (q (w 0x27362b885208eab 0x1a4a4e7c3190d29 0x1fac3c749d18962 0x274e00083cd0dd6) (w 0x2756024804b06c5 0xa324ebc59b0a41 0x12e41f049d98146 0x1be43bc49db8952))) (q (q (w 0x27763ef87ba8ef3 0x1bae00086ed0dd5 0x3cc01e80db0e0a 0x1fc4384403d81ea) (w 0x1bb600080450dd2 0x9f2382c7ed0ee5 0x200c3ab49df8562 0xa2c4f1c76f13c3)) (q (w 0x87c0c2837513cb 0x1efa4f3c635054a 0x27ae3da89e99006 0xe224f6c2c70ca1) (w 0x27413e49ef857e 0x27ce13082b113e3 0x1dc44fac7f70fe9 0x27e61bc868313ef)))) (q (q (q (w 0xde24fdc7f70ee1 0x12bc1f049fd93ee 0x167c29049ff894a 0x280e31c864e9403) (w 0x1c42502c2c30ca1 0x1e14388c0450dea 0x282604f827e940f 0x185a505c2ed04fd)) (q (w 0xb243284a0d8fc6 0x284624f8682941f 0x246048842d088d 0x1f8c509c8030fe5) (w 0x114a3f1c6170d06 0x200c3b74a158852 0x17f40c2852e942f 0x10ac3124a198c02))) (q (q (w 0x1d6e3f6875a9437 0x1a9c1468a1d900e 0x287e15383350152 0x99c510c2650019) (w 0x148434782791447 0x115a512c82f126a 0x2a426489610852 0x200414686a70146)) (q (w 0x289e3b786fb0eae 0x6142db853912cd 0x200414586a502fa 0x180c2ff85fd0eae) (w 0x28ae099837e9453 0x28b608e807d0171 0x89c1be8a171451 0x21944558335027a))))) (q (q (q (q (w 0xb1c4b68963123a 0x1b4c36a864d0592 0x16a44b488cb0d8a 0xacc47482a30b36) (w 0x27413f4a2f8a42 0x4f4513837c9463 0x22ac474822d066a 0x25b44b1891d10ca)) (q (w 0xb2416382b312d2 0x1b1436986d50c9a 0x2594315895f0da2 0x17fc2fe82a3145e) (w 0x28be32a8a278c06 0xa72519c66f0c49 0x98413c4a3584c2 0x1f0c3f68806946f))) (q (q (w 0x112425c83b29473 0x258251dc09d088e 0x28bc31e8a3d88ce 0x257c49a8a3b10ca) (w 0x259436989630c56 0x17fc2fe8a1e945f 0xaac1be4a1f8c06 0x28fe40188009477)) (q (w 0x10a451e89f110c9 0x1b4c4b18a2f0c46 0x289c4b2862b12be 0x1a463488280945f) (w 0x28965178a271449 0x19523b0c6f90ec1 0x188c13e4a278c7a 0x1f0a520c447145f)))) (q (q (q (w 0x285c40047c38fda 0x23a42678a1e942f 0x290e31e863f12c2 0x9ea522ca170d49) (w 0x9e2523c267012e 0x28fc3eb4a219442 0x292e2f286a31493 0x1892526c9f50fb1)) (q (w 0x1b844b146af8d5e 0x1a8c19a84cf123a 0x25b42ff85fd0d4a 0x23a431e89610c72) (w 0xcd41bc4a4f8c7e 0x1b8448e8133054e 0x1fcc342849b12c6 0x290c4b14a518ede))) (q (q (w 0x25a436f86dd123a 0x1bec4008a4f0b7e 0x25b44b388e914a2 0x195431c863b0c7e) (w 0x219444485210ae2 0x9e404e809f05da 0x257c51185ff04fa 0x25ac31389650c52)) (q (w 0x200649a882f144a 0xbfc13f809f1111 0x1b744b14a4f85da 0xde4116813d12d2) (w 0x28a437d876f06ee 0x219432682a3066a 0x23a416388ab0592 0xb0c48e8a4f0566)))))) (q (q (q (q (q (w 0x24d44178a231002 0x28944b5862912be 0x10a435784569453 0xa3405180a912c2) (w 0x23a432686030bfa 0x1dbc37d87570566 0x1b2c4b4822d06fe 0x293c15182c71156)) (q (w 0x257c49a882f1446 0x1b344b1813d0c52 0xb244328a2912da 0x25ac40082c3123a) (w 0x159429b4a51944a 0x10ac1de83e114a7 0x149431283f50852 0x20bc4ae89350a42))) (q (q (w 0x295e214845894ab 0xa3c05180a912c2 0x29541df8967030a 0x294419589030cea) (w 0xdfc3b786fb0eae 0x258c4b4813d045a 0x28a44b686cd0d96 0x219445588e9149e)) (q (w 0xb2416382b3123a 0x2004151864d0586 0x20bc4ae89351446 0x189c4b286030bfa) (w 0x28944b5862912be 0x288e16486549003 0xdfa3d8c7b30f61 0x18ec3284a2593ee)))) (q (q (q (w 0x294625884469453 0x259252cc13912c6 0x20252dc96b0c4e 0x194252ec0d70146) (w 0x99c13e4a5f8c72 0x19a434a4a61812e 0x18e4521896c94c7 0xa3452e82d69487)) (q (w 0x1bec3ab876314bb 0x296419583750ede 0x232c4448903043e 0x17f41908323061a) (w 0xa8c21686030bfe 0xb1c45582c3123a 0xbb453082b311d2 0x296604b826704fe))) (q (q (w 0x17fc2fe832b14b9 0x29763b187570c06 0x18ec52a82df0101 0x279c14689670146) (w 0x240c3ab86030bfa 0x20621682ed14ba 0x25b431c86750c49 0x29744818081066a)) (q (w 0xdfa040c2ed085a 0xbb404086fb0ede 0x20610f862712ca 0x258c16fc4b3088d) (w 0x2956099813d1112 0x1bec532c76f06f1 0xc24481832b14ba 0x25ac52a80811196))))) (q (q (q (q (w 0x23a413f82ed14b2 0xacc48e88651156 0xa8c16182c9058e 0x99c04b842d14c2) (w 0x29662cb85208103 0x257449a844713fe 0x193a4ffc62712ca 0x299e4008a5d8c36)) (q (w 0x131423f8a430c49 0x11244ff83f312c6 0x21944b58a67088e 0xc8418f827d0592) (w 0x290e31d864e93ff 0x200430189e712ce 0xcd4501896c94cf 0x9f416388ab14ce))) (q (q (w 0x27fc46582ed1002 0x219452e8a5493ff 0x20044ff827d0592 0x1874139865093ff) (w 0x9f2139c80113fe 0x48c05d49ff8c3a 0x9f252ac29b053e 0x23a4533c2610566)) (q (w 0x1874328427384e6 0x2474161827d14d3 0x1e32139c80104e6 0xf343848a6b8fe2) (w 0x17042dc8a6d808a 0x29c619f86a694df 0x195a539c8030fad 0x9ce400827304ee)))) (q (q (q (w 0x9e253ac21f1195 0x24d45104a7784ca 0x2041398a21905e 0x29e631e86528103) (w 0x110c258852514b5 0x25ac527837894b7 0x119c4b18a5b0d2e 0x9fc04f88890266)) (q (w 0xa343ab86fb0ede 0x25b44b083350152 0x186430e86390c7a 0x9cc40086030bfa) (w 0x2194161891d0546 0x20415988e90592 0x9ce400864e8103 0x9ca37dc12101dd))) (q (q (w 0x19ac31240818102 0x1d5e4f0873884e7 0x279a527c26504fd 0x285c1bd49e78656) (w 0x14942d383b094b7 0x18ac4b289350a42 0x2044af862912d6 0x29ee16386568103)) (q (w 0x29f6159863f0ca5 0x17f4522ca4506ed 0x92c2fc4a7f8bfe 0x263c36689989503) (w 0x2404411800c9507 0x1ee63f687b8950b 0x25c402c474f8e9e 0x1b5432b4a87906e))))))) (q (q (q (q (q (q (w 0x2a2e36986569513 0x9e249ec93d0019 0x1fc43a34a8d84c6 0x2a3e2d486948e8f) (w 0x9ea4fdc9fb0f6d 0x2a4e1338a91811e 0x1d3254ac63b0ca9 0x190c22b474d8fee)) (q (w 0x1a6c33589da952f 0x10ac2234a998d2a 0x2a762d186949537 0x147254fc31904f1) (w 0x1d3e2c481e30e9e 0x1f64550c7f70f6d 0x2a962f4851d1547 0x1d42553c23b00b1))) (q (q (w 0x1f623a8c7fb0fbe 0x1e7e2f4879f0fee 0xa6237cc6f90e4d 0x46c02c472786a2) (w 0x18741504aa9840e 0x65439383510543 0xd3e1a780588e4f 0x2aae0c8826b053d)) (q (w 0x1a02556c7df0ff5 0xb923a8c1e30ea2 0x1b4432b4aaf8c32 0x18ec31e83c09563) (w 0x27ae4f585308783 0x2ace32d85890d01 0x27c255ac32b06e9 0xf0432a4ab7858a)))) (q (q (q (w 0x2aee19082789573 0x2af61fa83f30d25 0x1482392c7f70e49 0xc8413f4abf8b52) (w 0x2ae60128ab89583 0x7c2561c20b00b1 0x18fc32a4ac5839a 0x18e4362864e958f)) (q (w 0x2b2e0ca80589593 0x1fca3dfca730f7d 0x19b41f04a73947e 0xc4c34b4acd8cd6) (w 0x8d611a80588627 0xb94174811b1585 0x2b3e26786a69587 0x1e521a6c34d069d))) (q (q (w 0x10a4223434f8dea 0xba2568c4bd0deb 0xcfc4984ad3839a 0x137c32186bc95ab) (w 0x2b660be816895af 0xd6e1ad835d00b1 0x2b6e4d682fd11a9 0x1a5a56ec2ef1229)) (q (w 0xd541714adf8d8a 0x2b8618482e486ab 0x17a2571c78d0799 0x16fc2f14ae59546) (w 0xd560e5835495cf 0x164072835705c9 0x183c341435586aa 0x1b5e36b8a9c86af))))) (q (q (q (q (w 0x2ba6319833f0519 0xdea3d0c7ed0f41 0x1984195868313ee 0x182c30786a695d7) (w 0x2bbe33282d495db 0x1aa635586050d51 0x1aae090848509cd 0x157e2ac855f0a25)) (q (w 0x54e0a9804902a9 0xcd42df854b1389 0x196c34041558c66 0x2bc620a85e8938b) (w 0x27843f94af38462 0x2bde215844495eb 0xdda509ca130ec5 0xebc2224af9866a))) (q (q (w 0x1c343e9876a95f7 0x50401684168ed7 0x1c1c37387290f2e 0x6a40d781ff008a) (w 0x5740bd406180c2 0x5ee1818a8c82bb 0x52c12482cb0719 0x1dc24080ee8dcf)) (q (w 0x2bfe258844c95fb 0x2c0609e8a250d01 0x6aa581c6df0ca1 0x2912582c1850a9a) (w 0x6a2522c60f0c16 0x2aca583c547030a 0x18343404ab38c4e 0x1edc3fa8b098a2a)))) (q (q (q (w 0x11041d847b78c4e 0x2c2e4fb83768feb 0x2c36330832b0d02 0xa2a587c2270b0a) (w 0xa7a588c635030a 0xcec1454b138166 0x1040fa433b8302 0xf343778790962b)) (q (w 0xbbc1bb46ef8f4e 0x5c60b881ae8f23 0x14823d3c1910535 0x3340da4b178b4e) (w 0x2c66059829c819b 0x2c6e1d2854f0a39 0x144a58ec0b308b1 0x2a8439d4b1f8a12))) (q (q (w 0x2c8e09983789643 0x2c8a3c7c78f0799 0x1c1439e4b2385e2 0x6bc592c37d0e0b) (w 0x2ca636989ae964f 0x19a430c846b0c9e 0x2c443ab81ac9657 0x2cb612b832b030a)) (q (w 0x1cf2597c09904fd 0x1c140d7473d8fda 0x2cce15182789663 0x2cae3348b2b12d9) (w 0x1c1a59ac1970535 0x1e5e02287970fde 0x2c4237bc6f70e7d 0x111239fc7730eb6)))))) (q (q (q (q (q (w 0x2a6654c8b3787ea 0x111a59cc09f04f5 0x26644ed861f013a 0x262c33589591656) (w 0x14242964b3b8cd2 0x194259fc3b7167b 0x11c44b64b4184ee 0x2cec5a2c8791687)) (q (w 0xb0c13c4b3b8cd2 0x1c263848044968f 0x187c30c8b4114a1 0x2cec4d78b2b1332) (w 0x2b3430f8a990cd2 0x2564595899913b6 0x276e334898b0cd6 0x26ba38fc7ed0e3d))) (q (q (w 0x21e44ed86d31686 0x2a665958999013a 0x189c566c57d0d01 0x1eee55687ba9677) (w 0x8dc02c4aad8cfe 0xedc2984b498486 0x2a431b828c9697 0x2d3e0c88a54969b)) (q (w 0x1a045a8ca4d0bd1 0x2d560be81ac96a7 0x9e25abc6e10ca5 0xe9458f4b59863e) (w 0x2c361798b0c963f 0x2d6e05380a50dd9 0x95c1ba89e31699 0x9e25aec2a70656)))) (q (q (q (w 0xc5c1404b5f8616 0x9f4311844896c3 0x1d56179875496c7 0x11245b2c62304fd) (w 0x2da625e844696cf 0x14523dbc7f70f6d 0x14242a38b071642 0x28d61598a3496d7)) (q (w 0x2db6131830904fd 0x2dbe5a689e306f1 0xf321abc60306ad 0xafc14047958f2a) (w 0x2dce24d868296e3 0x18dc47e4b758cc2 0xb1c1404b77934a 0x26f431a88fc96f3))) (q (q (w 0x1c9e15a872696f7 0x14da5bec6410c49 0x1c025bfc6410b9e 0x1fac3c047018fd6) (w 0x1fbc37280008f03 0x2e0632d86a68dcb 0x7ba5c1c1cd02d1 0x15ac0e94b85839a)) (q (w 0x28c26484568ad7 0x19d448089c8970f 0x272605184569203 0x130e26383d30985) (w 0x131e32085cf0a71 0x26ca5c4c4110bd1 0x17e25c5c5890b0a 0x1afa5c6c4090806))))) (q (q (q (q (w 0x16235fc6c10c32 0x2a9a1b0c35f06c2 0xd4402c42498492 0x11ec229435186a6) (w 0x65414d447d88fa 0xa6c0588aca8d83 0x16942fb4aa7853a 0x3ee01f80fa9597)) (q (w 0x243448b84cf1215 0x2e462db853e971f 0xb86173862105c1 0x112173c7d30e19) (w 0xd2e1a5870d8ed6 0x1a0a3b5c17d0515 0x186c22d47d38cb6 0x16fc299445588aa))) (q (q (w 0x100c282445b830a 0x1fbc3944b93880e 0x29b2394c0450e0e 0x1af2269c4d509a6) (w 0xa7226ac47f08f6 0x114a5cac64b016e 0xd3c3a54b978992 0x1f3a1a7c1c5079a)) (q (w 0xf342e4878d0fe2 0x1d2e33b82e28b93 0x1623c6c1cd05c5 0x283211cc2470472) (w 0x1a45544a0d9006 0x1d8e40187629553 0x7c23b4c77b0ed1 0x1ba40004b99839e)))) (q (q (q (w 0xf3453587a88dd3 0x1c341a44a6b89ae 0x191433a86c28693 0xb9e17380448e1b) (w 0x137c2814b9b8e3a 0x2e76284852e8a07 0x845164b9f8b7e 0x1aae20386aa945b)) (q (w 0x2a6207bc0f715f9 0x8342b54a998cd2 0xefe1ce83be841b 0xef22b5c4090bad) (w 0x101c27243bd873a 0x175620485d489cb 0x10d21d9c39b0765 0x101c2734435873e))) (q (q (w 0x68601181a089cf 0x174a0cec0230339 0x8c0cf45d38812 0x2e601080b8833f) (w 0x2ea05ec0210179 0x100c20f40bb8042 0x7e00f8032883f 0xf02019c39b0761)) (q (w 0x99455d43b1873a 0x175e31f8a348783 0x2aa386c3590e19 0xfec20b40ab8032) (w 0xee600e83b8882f 0xba1ddc01d0775 0xe4c1d6402f802e 0x135e1ff84d6875b)))))))) (q (q (q (q (q (q (q (w 0x172a26cc3ff09b1 0x6c0c645cb8802 0x62e00d818a831b 0x2ba20c7c01b031d) (w 0x9945604a3584ae 0x1fd61cd87f49583 0x622574c63d08ad 0xe7455c41898c6a)) (q (w 0x2bf63158b1a9573 0x2c3a4f3c2ef13cd 0xa945964b0f85fa 0x172620085c89637) (w 0xd523a7c6270e9d 0xbcc575435584d2 0x2cb600c8b5a95d7 0x182553c2b9154d))) (q (q (w 0x1bc4000406187f6 0x1bc638580448003 0x112383c7070089 0x1c5c03940458e1e) (w 0x1c3e38a80728e17 0x582039c71300e5 0x1e4c1e641618e5e 0x1c4e3d28478879b)) (q (w 0x158a23cc7a308f1 0x1f242b147158f96 0x1c5e3f286168ac7 0x185a397c7e70c2d) (w 0x200c03946178fd2 0x586401816080e7 0x158a23cc80308f1 0x1f7c3c445639006)))) (q (q (q (w 0x1e4e3ef87c48f13 0x1c523d1c7df0fb9 0x1ecc3c547158fbe 0x1c2e3d9870a8f17) (w 0x1d92389c7b30e25 0x1fdc38b47658fee 0x1c3e3f6870e8e2f 0x1d4a397c7ed0e5d)) (q (w 0x1dec3a147538ef6 0x1d163f787448e87 0x1dfa383c7ef0e0d 0x1fc4374477b8fe2) (w 0x1dfe3f88ae28dd3 0x1c6a3c1c7eb0f05 0x1fac399471b8fd6 0x63d680008e67))) (q (q (w 0xf32022c7ad0089 0x1db439143cd8f5a 0x1cb63b6872c8e47 0x3239bc76d0e6d) (w 0xf44006439b8736 0xe7e1cf800c87a3 0x321eec3dd0019 0xe7400643918722)) (q (w 0xf6e1ed800c873b 0x323b6c9390019 0x232400647a5926a 0x1ece454800c8f5b) (w 0x323e2c9590019 0x221c00647c99292 0x1f764a6800c8f97 0x323efc9410019))))) (q (q (q (q (w 0x239c00647e59236 0x1fa6431800c8fcf 0x323f5c9550019 0x254400647ed928a) (w 0x2600483e0801b 0xf82005c00b07c1 0xe541dc43e19056 0xeee1ca83ba8773)) (q (w 0xeea1dcc3fd0771 0x20cc3b643bb87fa 0xefe20283be8edb 0xec21dec4050779) (w 0x20a41c843b1880a 0xe76012839c8723 0x1e921f0c83307c1 0x206c3d647a5905e))) (q (q (w 0x1ece40b87b28f5b 0x1f223e2c8530f89 0x204c3e547c99086 0x1f7642387dc8f97) (w 0x24f23efc83b0fbd 0x209c3f247ef906e 0x1f9e40f87e68fcb 0x1faa3f4c80f0fd1)) (q (w 0x20fc3f647eb909e 0x36425800c8fdb 0x279a3f8c4051571 0xc3c1aa47f784ae) (w 0x186086806086ab 0x162401c0090fc9 0x72e0e581cd0eda 0x167c2c9800b0f91)))) (q (q (q (w 0x206e00487ee9027 0xba2413c0ed07b5 0x19e41ed882704e2 0x20ae13782e89053) (w 0x20a624086791052 0xd3402c80e505c1 0x22dc2be88ba905f 0x20ee30e8aae906f)) (q (w 0xc1411b8243105d 0xd6433a82e2846f 0x209c172424384d2 0xfd422543058cf2) (w 0x9bc1ed444b87f2 0x191c1df482784e2 0x2a417c45508ae 0xe1a429c1cd0e96))) (q (q (w 0x111a1c3c23d0596 0x1f405e48638c3e 0x174429b407d823a 0xb0c13d411d8c82) (w 0x18cc14545d18632 0x22a60b981ae910f 0x194a464c6d30c9d 0xb0c36a86970c32)) (q (w 0x12412748e78632 0x246e368864e849f 0xbec46149358c76 0xfd4019493985e2) (w 0x267a49ec5250a42 0x22024a0c63b0c7a 0x24e649c887d05de 0x251615282a710ad)))))) (q (q (q (q (q (w 0x21bc4a4c46b10c9 0x254611385e8929b 0x215c4aac46f1155 0x216c23788e892b3) (w 0xff450383ba93cf 0x2abe39e87da8777 0x88c2f44ab98bd2 0x23fc473891495c7)) (q (w 0x2d6e0bf8b2c91cf 0x29e2376c1bf0dd9 0x1b4c4934ba18586 0x6045ad4ba38daa) (w 0x206e005881a96b7 0x258a5d2c47112bd 0x243e54ba788da 0x245424ba98016))) (q (q (w 0x19b42d68bab8016 0x2eb634b869b0cd6 0x1fa25d7c4711205 0x25aa5d8c00b0012) (w 0xb0c32b4bb388de 0x2ede51f86a4976b 0x193a3c8c21f0f21 0x27845884bb98c32)) (q (w 0x2ef613286249777 0x1a945dfc5b70a71 0x1eb25e0c76f147e 0x7123d6c0090016) (w 0xe7a5e1c0010e92 0x9421784310016 0x29b25e2c45508ae 0x11bc4b14bc7881e)))) (q (q (q (w 0x9ea5e5c46d1793 0x21da5e6c2670126 0x29dc3f54bcf9766 0x2f4e2c08afc97a3) (w 0x1a925d6c9071759 0x6042e1828b143a 0x2c4014bd58c66 0x155448e48039242)) (q (w 0x2f66237891c97af 0x78a5edc0090f91 0x1ca110c221006a 0x1892039c427014a) (w 0x15540d74bdd885e 0x13445364bdf805a 0x38c16d4be18996 0xb9c3a48721038a))) (q (q (w 0x168c34d42db808a 0x1d2618c86968e43 0x2f8e0c285090a61 0x2f9631785bf0d49) (w 0x1952567c631159d 0x216c5f3c63f0566 0xddc50b8be497d3 0x2fb6332832f17d7)) (q (w 0x2fbe2b885b70bc9 0x88c2c084111549 0x14f410885d4954b 0xacc51b4bf18a6e) (w 0x2f925fac2ed17e7 0x1c0504bf78cca 0x26740b988d297f3 0x2ff63328ace97f7))))) (q (q (q (q (w 0x114a5ffc02d1239 0x179205bc0b709ce 0x243f34c019546 0x224a601c8ed0016) (w 0x2ea602c13d0266 0xa6c14f812300ea 0x301e0b985148177 0x3026332832f159d)) (q (w 0x302e19b83390de1 0x3205bc0b708b1 0x1942606c0090016 0x2474474863f056e) (w 0xe2c1a98b48981f 0x1a5a15bc2b7071e 0xcbc5914c118646 0x1a3e34785209827))) (q (q (w 0x305633585950d31 0x94a60bca490bc9 0x292a60cc0530092 0x9e2525c54b0b7e) (w 0xd0c3534c1b855a 0x16ec2b985e4983b 0x179c27886a8983f 0x15cc285851489e3)) (q (w 0x16fc31786a28ae7 0x308e399818e9843 0x2fda612c5551711 0x243d94c27865e) (w 0x11b445a4c298016 0x30b639788069857 0x193a614c8af1851 0xea43bf4c2f8c7a)))) (q (q (q (w 0x1a92618c5730a3a 0xd0633283410b86 0x30ce20083ff0d45 0x436086810f0d4d) (w 0x307633281151839 0x109424584cb08f1 0x1ba43d484d68917 0x306e1308c1a8f53)) (q (w 0x179a61ac39f0c49 0x1e4261bc3fb0802 0x16f43c74c39865e 0x16f637486eb0e12) (w 0x6b261dc0930fd1 0xde2008c1a90022 0x2ec261ec2f10272 0x2ec6434866b0cda))) (q (q (w 0x1c2261fc16d0a29 0x2312620c347068a 0x1aea621c223045a 0x2c5ed4c458652) (w 0x2f6e4d9897d0b42 0x169c606c9851819 0x16b46064c478b36 0x311c5ed4c0d8b46)) (q (w 0x206e4b8881a97b7 0x1faa623c13d06f1 0x31264c3800b0012 0x172a3cbc797082d) (w 0x15fc3bf4c4b8f9e 0xa32618c5731862 0x63c0d6433d867a 0x5640d64c4d8056))))))) (q (q (q (q (q (q (w 0x5d40d74c4f835e 0xcc2934c51804e 0x315609d86f098a7 0x2d6e1458b5b0519) (w 0x315e0b5817f0351 0x1bac013c02702e1 0x16e4296417198ae 0x3166113889e8b73)) (q (w 0x25ec4a3884114d9 0x20644638a6c98b7 0x143461f48cd919a 0x12742c1867e987f) (w 0x317e08882d698bb 0x236a251c6ef0945 0xdfa377c899063e 0x29b2630c22b0276))) (q (q (w 0x1f32631c83d1286 0x1a921e6c58d079a 0x95c588458d867e 0x319613387e88f9b) (w 0x99c633c2651509 0xdda635c27918d3 0xdfa636c21b066e 0x31c610f8c6f827a)) (q (w 0x31ce408888514d9 0xcf612b80a70679 0x144a19dc2570675 0x7e42e44c758a16) (w 0x42608482d698ef 0x31e633082f91421 0x31ee12f84270e2d 0xde263ec0930fdd)))) (q (q (q (w 0x301a084c32d0212 0x135c3534c7f8a16 0x225c04987dc9903 0x321610f8b009907) (w 0x1892631c97718c5 0x2c02219c43304ce 0x321e33082f3045a 0xcfc5888a1d17ed)) (q (w 0xaac6434c8984ae 0x322e3678a5e990f 0x95c5fe8a1d1699 0x103c5374bfd867e) (w 0x29be2f485e5082a 0x4ae06c812b01e5 0x323615482ab11c5 0x2fca515c22d1455))) (q (q (w 0x24c13f4c8f863e 0x2d5c4d44c91863e 0x16141118b5296af 0x325636685029927) (w 0x157407187230f29 0x1b4071c2d505ae 0x8440ce472385ae 0x325e31d853d0a6e)) (q (w 0x2ff264cc589180d 0x15f46434bfd8552 0x29342f14c878c4e 0x1fec3404c9b8d02) (w 0x32642c489dd93ba 0x31ae1768c6a993b 0x17923cfc4110f3d 0x32864e28c9f949a))))) (q (q (q (q (w 0x14bc2db8c450515 0x31161548635030a 0x328e3518a490bc5 0x1a1a652c3171101) (w 0x197c3ca4a25944a 0x2b2a653c67f0cba 0x2eea123c2470836 0x2c1c5b587390c06)) (q (w 0x96c374441b82e6 0x16045b54acb84b2 0xe6a5b5c1730446 0x31fa5ddc26b04da) (w 0x183c3524c7f8af2 0x12bc20c85069953 0x32ae1d984448833 0x2e2656c7930eb9))) (q (q (w 0x281c1dc4caf8232 0x281e297852d0306 0x1e0e1dc87830f1d 0xdf429787930ee9) (w 0x32c63178185066a 0x32ce131830904f1 0x74a65ac6dd0c9d 0x3a41724cb782c6)) (q (w 0x9bc3c64cb984e2 0x32de1048cb68f1b 0x285265dc2c71965 0x323c4624cbd8c7a) (w 0x23fc17c82f71106 0x33064fb8680997f 0x330e113858506f6 0x9e2662c7a30ee9)))) (q (q (q (w 0xbcc6354cc785da 0xccc098837898d7 0x1cbe39787f89993 0x332e470866111f5) (w 0x20ba598cb3106fd 0xe6a666c0a30992 0x2d8c667c26704ca 0x2ebc42e4cd184fa)) (q (w 0x24346688baf8592 0x1c140d64cd39046 0xc9c52c8baa99ab 0x111c52882df094a) (w 0x148266bc3af120e 0x11a44854a5394a6 0x240c66b842919b3 0x2174634827f0586))) (q (q (w 0x208c6698cd10592 0xc9c2cb8baa99af 0x12cc25284af0a4e 0x9fc66b8aff089a) (w 0x334c6688c690586 0xeca57fc9071046 0x2af41d943d387a6 0x111c1f983b2957b)) (q (w 0xaac1168bde98d3 0x335e57f8c6899a7 0x112266dc6c50ca5 0x33765178cd799ae) (w 0x186c23388c91219 0xb2442e84291216 0x3374313891519ae 0x1a5a464caff121e)))))) (q (q (q (q (q (w 0xdd257fc4b10da6 0x16fc6584cd78ee6 0xdf2658c54b045a 0x243a66ecb1113c6) (w 0x337e484862b127a 0x28fc56748c99192 0x232403c8c6699c3 0x240c31e8cd898cf)) (q (w 0x242404e885d0caa 0x9e434789150c52 0xb1c32b88c918ce 0x2e3c50f890a8d1f) (w 0x18e431e88e1122e 0x23fc32a8be71516 0x2a1413282790632 0xb1c04e809710ba))) (q (q (w 0x189c31589151212 0x1a3e464868f121e 0x287e13282af169d 0x2ba25a7c4290c49) (w 0x1dbc26d89e113b2 0x159c19a8af90cf6 0x1894470852105fe 0x27c1328be71102)) (q (w 0xa8c313822d121e 0x245448b88ff1226 0x1b3437086dd0caa 0x30bc31e84290da6) (w 0x11a4484890d1216 0x180c2fe846f08e2 0x136e34788a31192 0x240a347c6d3185d)))) (q (q (q (w 0x32b429744db89b6 0x152c0c285bf051e 0x217404e8cde971f 0x179226dc8c909b6) (w 0x25c5424c67998a 0x136e66f84db1192 0x8b419a873f15f1 0x30bc230890a9193)) (q (w 0x1a4a542c9030da6 0x2a1448484b11772 0x319c57c4cc58da6 0x24e466fc2270b7e) (w 0x16442cc89131186 0x12d425b84a71756 0x106a671c571120e 0xc8445188c3043e))) (q (q (w 0x230a672c2a3058e 0x166c2d4891319be 0x1a5c1768ce5121e 0xa8c662857119c6) (w 0x238419a86190cae 0x18e448b88ff0c7e 0x228a66fc6d30c9e 0x166c489854b058e)) (q (w 0x129c2c88baa8b37 0x150c34b8913096a 0x33142b8890719ca 0x238419a86190cae) (w 0x18e448b88ff0c7e 0x338e66f86d30c9e 0x337c671859b121d 0x166e66286d30cae))))) (q (q (q (q (w 0x2442662c4371279 0x166e369859b1486 0x19f41b584b111cd 0x2a14484459b8b36) (w 0x1efc296459b8b36 0x28ee09e8a3a91cf 0x1792542cbad1185 0x15542f34bad8b02)) (q (w 0xb245584cdf8822 0x339650b8a3a99c7 0x18f448584651205 0x10545e34ce7921a) (w 0x33a633186a2978f 0x1952675c4a9088d 0x1152673c59b19ce 0x10a42224ced8146))) (q (q (w 0x33c6290890e99df 0x2432679c32304f5 0x1c0c01d4cf588ca 0x1654290403b8e0e) (w 0x1194485470397e2 0x49403a80b899ef 0x339a67cc45908a6 0x166e2cd890d175e)) (q (w 0xdda5d7c63b0a71 0xacc6354ce785fa 0x33f604e8b6299f7 0x33fe4e2833513f9) (w 0x33c62b8857d19e1 0x280a680c09f088d 0x1acc54b4d038d9e 0x18c42df8b3e8d67)))) (q (q (q (w 0x341604e8cd0967f 0x2cf25cfc543173d 0x2cf62a1862f0b7e 0x341e5f28a390a65) (w 0x34262be854f16a5 0x342e208854915cd 0x29b2686ca3f1701 0x1a02687c5c30b76)) (q (w 0x19fa688c5750cba 0x2d443434d138c1a 0x18fc15d865096a3 0x345e30685129a2b) (w 0x194a68cc6e10cad 0x346467a4d1b8d9e 0x16fc1168a449a3b 0x232619a82a51192))) (q (q (w 0x244c522c6dd0cad 0x2f9c4708cf51192 0x245468e88ff18d6 0x1b3467a4d1d8b36) (w 0x347448b86390ca6 0x341e2df8d0699eb 0x3476115813f06fd 0x33d667a8a951221)) (q (w 0x3324198813f14d9 0x2b9a09fc37706fe 0x347e32d867f149a 0x33d667a8a271215) (w 0x126432e8779027d 0x2d445a987e1091a 0xb2467a4d218bd2 0x197c3414cf590ba))))))))) (q (q (q (q (q (q (q (q (w 0x51c04d80ce9a47 0x349e36f86569a4b 0x34a631c86cd141d 0x34ae31c86cb13d9) (w 0x33de1688a2719ed 0x34b631c86cb0ca1 0x2f92697c2d10ca9 0x33c4488868114e6)) (q (w 0x31ac19a86550c76 0x245c47f89130cb6 0x195c36686e10dba 0x23842cd891509b6) (w 0xb4467b890d17ce 0x33c642e8cf51146 0x240a67ac9f50e75 0x16fc60b4cf199e2))) (q (q (w 0x20c0634cf797ca 0x34c626f8454818f 0x2cb43848acb051d 0x6b40ba816d0456) (w 0xaa43b087430356 0xb7a0d5c3330662 0xc7c699c09f16ca 0x34de2488a6c9a6b)) (q (w 0xa4269cc6cd0c9d 0x144a69dc1ad0eae 0x1a9269ec8051542 0x13245744c17982e) (w 0x28fc4858b810852 0x34ec39c80a30152 0xaa42cd8915035a 0x34fe6788be711c2)))) (q (q (q (w 0x166c48a865b1781 0x2f9c47083350c66 0xb7e04f82de9783 0x2f041bb82ff1102) (w 0x34fc0be81851222 0x1b3448b8633066a 0x243431e8429185e 0x11a423889091216)) (q (w 0xaa42cd891508de 0x33c40168be711c2 0x34fe051882e9783 0x193c36e84711219) (w 0x30ba486c63d19e2 0x1b2c3274c2f8dba 0x28741484d418c72 0x196c19a8d438d4a))) (q (q (w 0x14dc48b817d0b6e 0x18dc0548b7f0a7a 0x2454411890b077a 0x33c45f388e10b36) (w 0x1534488890d0c76 0xaa45e085551226 0x2f066788be711c2 0x111c6a2c47b09cd)) (q (w 0x32f452b8cf9024a 0x244a6a3c4290c7a 0x33645e0822d121a 0x1af2486c90319e2) (w 0x187c21880b90246 0x2f0626f845308aa 0x242266cccad0a61 0x28c6a4c46f14ae))))) (q (q (q (q (w 0xefc31a828f1a97 0x242c31e85291046 0x6143e3876108d2 0x33c45f388e10552) (w 0x2c0c4894d4d9206 0x9e418a88c30446 0x6b46a682550586 0x243447f87c70e86)) (q (w 0x11a4485863d005a 0xaa40c289030a9a 0x35365f388e119e2 0xa3c58880a70695) (w 0xd2e0c286350552 0xe842378cef1211 0x1e2433f83c90912 0xd2c3ac875d13ea))) (q (q (w 0x177c11785bf0bba 0x245426d8821120a 0x242c016890d0b36 0x2384678854d08d2) (w 0x2c0a117c1f917ce 0x8bc489834b8586 0x242c31e890d11fe 0xd2a117ccf108d2)) (q (w 0x187c22c44db8c7a 0x16fc48b86cf0d76 0x28c19484db1226 0x1ce44f0828f1622) (w 0x18342db822f035a 0x353429885330c26 0xefc31a890d11fe 0x18f401685291046)))) (q (q (q (w 0x240c2a684691216 0x238467882a9030a 0x352c678422f97ce 0x18f46a444db8c7a) (w 0x208c1df84691216 0x166e67889030a52 0x245a2eec46f19e1 0x1fc31289010d46)) (q (w 0x49422480b9075e 0x10a450a8cf90992 0x201c2cd85dd1212 0x241c26d828f0eb6) (w 0x243c31e8635017e 0x1834117852b0a12 0x614234890b0c26 0x208c1df89030552))) (q (q (w 0x2f9c4708cf10a52 0x245c3678a04845f 0x23fc4f4852f0b7e 0x242c31e8635121a) (w 0x614481854d08d2 0x8bc5f388e119e2 0x2e3c681891689b7 0x8bc31a890d11fe)) (q (w 0x33c45f388e10552 0x14ae16189ca845f 0x23fc05184590c46 0x14aa2cdc63d121a) (w 0x230c2cd822f04aa 0x136c39c81ad0446 0x208c1df890d11fe 0x11a4485802d0a52)))))) (q (q (q (q (q (w 0xaa40c289030a9a 0x8be5f388e119e2 0x18f4486834b11fd 0x33c448184691216) (w 0x1952117c22f1226 0x18ec48688ff0586 0x2e2117c22f1222 0xb3468c434b824a)) (q (w 0x166e234890289b7 0x27b22eec6391a71 0x27123c4c6390d9a 0x271c45148218f76) (w 0x31aa117c63d045e 0x150c67b4823858e 0x240616686569147 0x33c226cc7ab09b1))) (q (q (w 0x8bc485459b8b36 0x15ec340422f8b36 0xb1c513457b8cba 0x241631d89ec8b37) (w 0x14ba485c2a30cad 0x243658881850c26 0x1aea073c0e7090d 0x173c32086b9024e)) (q (w 0x243e68b8680890f 0x244e25f85a10d31 0xeb2581c7330de1 0x348a5c7c6e50efa) (w 0x15dc3404cf18926 0xc7c5044d178cba 0x2e662c98b989a33 0x2a4613382c11521)))) (q (q (q (w 0x2f76339864317b9 0x83e105820f02d1 0x348e33786791891 0x32aa6a4c2a715f1) (w 0x2a02655c4290962 0xa8414c4a818db2 0xa862b285208533 0x294e31d8a5317e1)) (q (w 0x2b825d4c88d1751 0x1940dc4ae184c6 0x9ac1ce4065836e 0x1fcc1b78bb69a97) (w 0x18bc2df89c51942 0x13bc351436f8cb6 0x28fc2a185bf15ce 0x13be3fd87a30fe6))) (q (q (w 0xbcc5888af50d05 0x177c2b14ae784ae 0xa9c4364563978e 0x177e31f863d11e2) (w 0x14ba57ac4671319 0xa4a5dbc5090a86 0x2eda5e3c257067e 0x35362df87f313d2)) (q (w 0x17e410885650ad5 0x101c35c4d4f8bf6 0xc7c1404d518812 0x35363178d4c9aa7) (w 0x18a463c4d558cfe 0x248c36f899498f3 0x249c36f89aa9aaf 0x1b3c36f89c09ab3))))) (q (q (q (q (w 0x35763178b9e9ab7 0x35562be865b1aa9 0x357e28485430a29 0x310438484d10d4d) (w 0x15f46af4c418c66 0x15f44384d618c4e 0x359610581d29ac7 0x111c22280970735)) (q (w 0x35a619f8bf69acf 0x35ae49186d5132d 0x35b649286df1341 0x35be36e86e11259) (w 0x356c49886cb1259 0x15f44108d609ab7 0x24a411388d69043 0x24ac11388d89ae3))) (q (q (w 0x248c11388d09ae7 0x26fc36289c09aeb 0x35e617e8ab29aef 0x1f9a616c2571859) (w 0x35f613c8d7b84ca 0xc341724d7f979a 0x22526c0c66f04c6 0x296a6c1c7c90126)) (q (w 0xc341178c09065e 0xc2c13d4d8585da 0x208631388209b0f 0x3626313857d1941) (w 0x8ba6c5c661045d 0x2a346354d8d9966 0x15f44514d8f85da 0x171c35248a38cb6)))) (q (q (q (w 0x19fa6c8c62f066e 0x5f45db4d93949a 0xca43eb829b13d2 0x15f42a188a30bca) (w 0x27126cac62f0b7e 0x1efc2f24d978b0a 0x1a1c2ff86849b33 0x1a1613587a68bff)) (q (w 0x1a1e2be89dd1ac1 0xd7e0ca835f0535 0x9460db806504a1 0x1e9e48e82a711d1) (w 0x366e47d82a7125d 0x3676133809304f9 0x220a6bdc2671af5 0xa8c32a4d9f85f2))) (q (q (w 0xa7a6d1c6391b43 0x11226d2c0210046 0x1eec2ff4c6998d2 0x362e6c586808f77) (w 0xa4a58fc62b163d 0x1892149c63519b2 0xa9c4914cd9886a 0xa9c4934da791de)) (q (w 0xa9c4784da991e6 0xc2c6c54dab924a 0xd6435d4d8b85da 0x7c0dd4dad8cea) (w 0x6dc1258d4f083a 0x353c0db441d8496 0x19c0dd45ed8bda 0x15ac1ea8067883e))))))) (q (q (q (q (q (q (w 0x107c10881b6883f 0x19a20fc5ed0bf6 0x107c2f985f907e2 0x1b7c1258a29083a) (w 0xa6a033cda30546 0x6e2125c29f0246 0xa9c476441d803e 0x195220fc92110d2)) (q (w 0x21bc43284650bbe 0x217c151890b0dba 0x17bc290456b80ce 0x119443641bb8376) (w 0x17b654a88728bbf 0x17ee2a285091695 0x2d2e18780e90205 0x117621880b508b9))) (q (q (w 0x25aa032c0650839 0x11c44c7441d88e2 0x36be13382789a9f 0x2f9c3d384711b51) (w 0x19c48586dd0ad6 0x15ae54a88f680cf 0xa8c51384691b55 0x64c29c47a78f4e)) (q (w 0x36a65398bf69217 0x2e561a88b9500b1 0x29521dec0250779 0x201c5fb4a559b4a) (w 0x165434a4dab8f86 0x133c26587829b63 0xc146b282e88f07 0x3b4138800707be)))) (q (q (q (w 0xc942cc869a81db 0x28ae1558a2a860b 0x1f122b1c5e10ac5 0x17864c5800b0012) (w 0x26946b2c46912d9 0x1294257800a9b67 0x35966b288789b6b 0x18e431e89a50592)) (q (w 0x36e604e8c689b6f 0x36dc13e809d1ac9 0x18e431e89a50c3a 0x19841958ae69acb) (w 0x36de2cc869495cf 0x27c6ddc2c713fd 0x36fe0e882e89b7b 0x1f126e0c2c904f9))) (q (q (w 0x1d0c0d44dc3811e 0x2664230896c9b8b 0x18e431e89a51aca 0x28c09480ce9acb) (w 0x37263688a9c9b8f 0x16e230bc7610c2d 0x1bcc3c287950772 0xefa2dcc425084e)) (q (w 0x941d843bf804a 0x348e33b8d228763 0x1eb25d5c9071755 0x166460647ad919e) (w 0x30ee04c8c3a981b 0x322a63ec09f18f9 0x35bc6ac4dcb859e 0x1176325845c9ab3))))) (q (q (q (q (w 0x122a1ddc01d0775 0x99c648448b8cc6 0x324667d8cbe8cc7 0x2c7229fc63b0a7d) (w 0x19141af4b1d8c96 0x2f1e3198bc686bf 0x345a2a2c545163d 0x19e40764b1f8c4e)) (q (w 0x1ce12d807281db 0x3172630c2ab18c1 0x189c64c4c5d8c52 0x2cfe2a18b3e9933) (w 0x214a5bac2f916e9 0x1694409485384de 0x2de32580b69027 0x2d5a639c88b18e5))) (q (q (w 0x1c50f4b579282 0x2e3e1c98b8e943f 0x1a1a65fc6271aa9 0xffc3c146878c4e) (w 0x2f861ff8be08f07 0x337264ec6271939 0xffc2694cdd854a 0x292e3178a4a89a7)) (q (w 0x243a486c6351219 0x189c684490f8c4e 0x34262008d0e99f7 0x2a92573c2a515cd) (w 0x18ac6184aa58aaa 0x2d6e1548b5a9863 0x5c22dec4010b79 0x30dc53741718552)))) (q (q (q (w 0x158e1fd856294df 0x343e20284090a75 0x8e01180250a75 0x19d433886731755) (w 0x345e2148a508a77 0x1ca076c00301d9 0xec465a4073810e 0xec60028a1e810f)) (q (w 0x330a3c1c3950f05 0xa946584a1f85fa 0x2a960b98aa49963 0x35ea277c62f09dd) (w 0x35943274cc384c2 0x35be1688a449aab 0x7442c985cd0add 0x16942c98c4883a3))) (q (q (w 0x17360be8bbe8adf 0x5d4115821b1659 0xa4458281ad04b2 0xb43b087431622) (w 0x31a25dfc1850c6a 0x2efa6bdc42919f2 0x61431a802d0356 0x2c9659281ac8357)) (q (w 0x2e0a454c5531151 0x2bb45884bbf84de 0x1f0c3b0880715db 0x6142a385310f8e) (w 0x2f426e6c5090c66 0x1cf466b4bd1979a 0x1ca6394814099af 0x163e2ce858f1891)))))) (q (q (q (q (q (w 0xa6c0b4820b06c9 0x1234536424b8496 0x2c7c4e286830b0e 0x12642ff459d8cb6) (w 0x34343b74c498b0e 0x23d26e7cc471a1b 0x28226e8c9b7066a 0x1a526e9c30b04c6)) (q (w 0x15a43a54dd58b22 0x19e407582e48e97 0x376604987e69baf 0x23a2415c6771055) (w 0x2d1a6edc8f108d2 0xb3c32b4ddd84ca 0x37862c8869a9bbf 0x189c2c481730ea1))) (q (q (w 0xfbe1f7844c8ea3 0x2a9631583a51549 0x2b4a600c5bf1801 0xc3c0758679104e) (w 0x12a425c8c02904f 0x378e131827a95a7 0x26ca443c33f110d 0x23ca6f2c9b70d96)) (q (w 0x249a6f3c8fd0d9a 0x1a026f4c9310d9a 0x1a5a6f5c5fd0c0a 0x19a46f6c69507f2) (w 0x176c1e44def8d8a 0x1d04550878b0a3a 0xa41d381af0e76 0x15f428e402982ea)))) (q (q (q (w 0x26cc2a989688bb7 0x15442aa89648f17 0x8dc1b3478b8f16 0x9bc002820f03de) (w 0x22e26f8c1cd061e 0x37ce45b88bb0a86 0x37d62a385511371 0x37d44d8854b1365)) (q (w 0x11944594df39be6 0x37de45a8df59156 0x2a6fcc5ab0015 0x24726fdc5ad0b32) (w 0x83c1b34dfd88ca 0x20ac33b811f06aa 0xfc005834d06b6 0x209c187826f0082))) (q (q (w 0x37e21a6c1cd000a 0x153c45b43558b2e 0x2b3a6fcc5d90f16 0x104467d4dff8cb6) (w 0x380e1aa81f29c03 0x22ec45f88a31171 0x8fc11a48a3916e 0x362211ac005170a)) (q (w 0x64c5df423f8b7e 0x1041a68852977f 0xd360028827061e 0x346226bc0a909ad) (w 0x8dc0f74e0584de 0x140e6834d1c0f 0x1e6420b4e09861e 0x308e6118c0a9c17))))) (q (q (q (q (w 0xc3c0e6834d03e5 0x1f6c278837c9c1b 0x11b44d344f18ee6 0x2e5a707c8711322) (w 0x28fc59e8c21076a 0x181c1454e1193d2 0x2645e74e138c26 0x40270ac99716da)) (q (w 0x37ec70a410187f2 0x144138e051c1a 0x7340cd81689c2b 0x32547074e1784de) (w 0x2df404c80f7086a 0x14413800716da 0x734187867505d2 0x1c4c3a04e0f84de))) (q (q (w 0x34240d684c90922 0x259460b802d15d2 0x29c054899d0f16 0xa944c88841128e) (w 0x21c4319865b1366 0x12440868d088e83 0x201c33f837d0d4a 0x27843ad89f50ede)) (q (w 0x2ba632d86290eb2 0xa2c14886150e81 0x2db404c80b915d2 0x18cc30f83e301ae) (w 0x37443c6885305c2 0x1a47078df1136e 0x26cc60c825300b6 0x15c4409817d040a)))) (q (q (q (w 0x7bc0f98169042a 0x21044c888f5054a 0x380c1378007128e 0x1441381cd069a) (w 0x2efc70a8e05061e 0xdf230ace171c12 0x1d0608581151a1a 0x2b2c6538cf50021)) (q (w 0x342438487110922 0x305c20085c30e82 0x204e00c82a5045a 0x21e4574c46f12d9) (w 0x11b46404c198132 0x1ed44308a3f0152 0xb9c28980990f56 0x10042e183930796))) (q (q (w 0x306460b87411026 0x189c14582910032 0x384c2be822d0aa2 0x18cc60c43cb854a) (w 0xa44af43cb8796 0x1d040548b2d0776 0x26414885c310d6 0x26644b78633182e)) (q (w 0x189c29483cb1276 0xa942be822d0aa2 0x1c041e3802e8053 0x30408581410e56) (w 0x96c213870a8777 0x124443c812f0b7a 0x20c4ab89990132 0x11d42808c62878f)))))))) (q (q (q (q (q (q (q (w 0x170c353810d0992 0xeec1e38c1f0c66 0x17941be84f5002e 0x19fc0d680110bd2) (w 0x1bdc3d1876f100e 0x1d7c4f0875b13ea 0xa9401487590eba 0x8b42a8862701e2)) (q (w 0x2644f340298afa 0x4140be802911de 0x16c0ab806902d2 0xfe41f880d703de) (w 0x214c170865907c6 0x12c02483670f1a 0x185470b8e0904de 0x7341a68e051c2a))) (q (q (w 0xa61878005104e 0x7bc0b4820504a5 0x734187826f0052 0xa67048bbf069a) (w 0x1c6be82c913cd 0xc3c7028e1711de 0xbc05282888093 0x1e6438086eb1596)) (q (w 0x502025c0170f36 0xbc08587010e56 0x43612d80730e1e 0xa26148860b0511) (w 0x1b9437e802f0182 0x17a43eb87db021a 0x144c21c804b082e 0x1de43b0837d1c26)))) (q (q (q (w 0x29438540c1802e 0x2b2c3af802f084e 0x1e6402587010dd6 0x1f842f484170f36) (w 0x176a060c0170182 0x154431381750756 0x1cc3968140821b 0x42c20b85bd0f3a)) (q (w 0xa242f485e50032 0x1ce439e89e10fb6 0x4340608b25035a 0x15f411685510c4e) (w 0x1254248849d054a 0x17a4025841680e7 0x1d0c3ed81ad0022 0x1ed43de87b913c2))) (q (q (w 0x15f4116855100e6 0x24cc24a849d054a 0x7bc03481050106 0x16c0ab80f102fa) (w 0x11bc437404b8912 0x2645be8435192a 0x12c0828073800e 0x2192025c489092a)) (q (w 0x10ea060c95f174e 0x12c1d280730f3e 0x15f411685510c4e 0x12e0418b7d0842) (w 0x12c4c7847110d5 0x3dc04c8c950182 0x1c5be8b6d086a 0xba406b835d1c0a))))) (q (q (q (q (w 0x1240f7806902d2 0xd3430a88271c2a 0xc3c33a82e306b6 0x14014826f039a) (w 0xc3c42983290053 0x14413800b0b26 0x67c14a82788093 0xc3c1378169041e)) (q (w 0x39411a8853039a 0xc3c1a681cd1056 0x12400288270016 0x67c12188a28093) (w 0x7bc0b4820f042a 0x12e19481cd04de 0x189421a8c951855 0x1c07b809910ae))) (q (q (w 0x2aa413f86411162 0x12c70b81ef1be2 0x381470a826f0092 0x8d442986771c06) (w 0xd340e6882b01ca 0x209c0058593061e 0xb45924049800a 0x32544d58969027a)) (q (w 0x1e2c3208625086a 0x9fc07b809910ea 0x38140038df1033e 0x12445d83290cee) (w 0x2aa410a820f1c06 0x5a40be885303de 0x20ac07282350b26 0xd3400288270016)))) (q (q (q (w 0x323c137830f039a 0x126187826f1666 0xb24034cbd910bd 0x12470282791246) (w 0x7bc11b826f061e 0xd340e6830f000a 0x1ce3ab8b068093 0x7341a6804903e5)) (q (w 0x8140cf4049861e 0x35e234891c8183 0x9bc0f780c102d1 0x68c18781cd069a) (w 0x85411c88a2820b 0x228445f833503de 0x19d40728235114a 0xd34701878d05c2))) (q (q (w 0xc3c0028827039a 0x12a0a0c1051c2a 0x16940f9404b861e 0x385402481050096) (w 0xd3441381cd1c06 0x12e0028141061e 0x8d40f980e50201 0x5045c28aa90096)) (q (w 0xc3c00281cd069a 0x7341a68e070092 0x357a025c30f000a 0x189c4c840e59802) (w 0x2fcc02541018c52 0x2ba44cc404b861e 0xcd43c6867510f2 0xb2470280290652)))))) (q (q (q (q (q (w 0xc3c13785a504f2 0xa6024804b1c1a 0x21d4082c46f12d1 0x16947028029132a) (w 0x9e416480491c1a 0x23ba014c26f061e 0x381470b802913ce 0xc3c13c82c90096)) (q (w 0x1a4491402984de 0x382413c82c90052 0xa61878e0504de 0x22c413c82c912b1) (w 0x38140258bbf0052 0x29da014c26f061e 0x27c2264049858e 0x339c4fb8ab28283))) (q (q (w 0x1b1435c41ef85fa 0x359420484071316 0x153c2088ae4840b 0x1b4c25b8696841f) (w 0x8de15f8a76846b 0x90e25f84ad0015 0x2c4416a87650eb1 0x2ccc476832b04ae)) (q (w 0x26040248bf3115e 0x241c33082f31a1e 0xa5622f89748523 0x7ac1488b471241) (w 0x75c0ea816702c6 0x261c0de805707b2 0xd3631d85368523 0x26041aec4050812)))) (q (q (q (w 0xf1e047876c8777 0xa3e12d80a5051d 0xf2e13f80970ed9 0x1fe43dc854512b9) (w 0x262c24a865b0cfe 0x189c36e86cb12f2 0x15c44c3897112fa 0x98c1e543e38b3e)) (q (w 0x7ac14881cd07c6 0xeec4c281e9171a 0x7ae1818ddc83d3 0x2be41e5c9f71389) (w 0xfc615d81b687c7 0xb1c0db85ef14f5 0x23b431f829a886b 0x1ffc3bc837f054a))) (q (q (w 0x2ea409c849b0bfe 0xf3c53b830b05ba 0xb760b383d707b2 0xf8c09e860319b9) (w 0xb244768869066a 0x262c16e82a30566 0x17e436e86cb12f2 0x10d4457824d043e)) (q (w 0x15c402684030812 0x32dc0f5892105fa 0x233c1ec805703a6 0x261c14883bb03d2) (w 0xc3402441e9930a 0xa461678a7883d7 0x9e45c682c30499 0xc3402b804d0da2))))) (q (q (q (q (w 0x7540e9816703d6 0x15c1ec81e9181a 0xd9a0b3c98507ae 0x3dc15786970d8e) (w 0x15c02a827f04f2 0x19bc13182e905c6 0xafc07b827a83a7 0xba40e986d90e92)) (q (w 0x154337830d04c6 0x7a60998b5c83a7 0x35bc4bc81391b09 0x8544ba81e910d2) (w 0x27b45c688ed0c7a 0xc8c5d482051a2a 0x7ae1e783d707b2 0x1c22102c2af146d))) (q (q (w 0x85e3bf8217044a 0xca4195853b0d85 0x10d621a898485bb 0x117c4b8809d003d) (w 0x6cc2fc86dd12f2 0x25d402684030812 0x6ec53d44398c7a 0x99413e86550872)) (q (w 0xd7402b8ac70342 0xf641e7867d0b6a 0x7ac13c41bb858e 0x18640e9890705de) (w 0x24840d886510c3a 0x261c3688a81171a 0x261420184090376 0x59e21a88cf02ce)))) (q (q (q (w 0x98413285370341 0x68620280570812 0x5ea0b3c167115d 0x1c344c541b1857e) (w 0x1024330865b1756 0xf5c1ec8407079e 0x74e0b4876c8377 0x9e40db861d0341)) (q (w 0x25d20d0c241058e 0x241c60481eb944e 0x1b744bc8cbb058e 0x1b7c49086cb1316) (w 0x257221ac241171a 0x10d221cc62f0bf6 0xbb44e287f3147e 0x2e34365898b0342))) (q (q (w 0x15bc120897d0c4e 0x22bc0b3859f181a 0x59e2b8898507ae 0x25d40d0c2a3144d) (w 0x4e41978c0906f2 0xc7c1848ba9120e 0xbb41eb83d9079e 0x1de45c686df1242)) (q (w 0x27143f987ff147e 0x17e221ac2ed0c4e 0x102421a89790dba 0x54428244358806) (w 0x101c18f8315141e 0x141602a804d0806 0x10d44c586cb0bf1 0x15c4201840903da))))))) (q (q (q (q (q (q (w 0xd8a21ac3d70ade 0x15c02a8bf3168e 0x188420384090d7e 0x1b2c6b28d510cea) (w 0x2ab42a2453b9316 0x17e22f7c627092a 0x100c20482450dbe 0x283c2378868848b)) (q (w 0x17be2f789790dba 0x13fc5c984b302a1 0x100c20386dd141e 0x25e2305c055009a) (w 0x32f44ba860b08ca 0x101420385ef12e2 0x257429d82450cb6 0xedc4f58544848b))) (q (q (w 0x15c44b8895d0a12 0x21a22f7c63d12ea 0x17bc4ae84691462 0x18f44768975030a) (w 0x18bc122861d0c7e 0x9162b8853b0a8e 0x10d4122834d1301 0xf5c2048c0d0ade)) (q (w 0x9160b38985080a 0xb0c328861d153d 0x10242fc824d086b 0x68c02b804d0806) (w 0xf641e785b50da2 0x2a842a2453b8a22 0x2614122853a8adf 0x180c4f2424582ce)))) (q (q (q (w 0xa9419a83e315f2 0x2ed229dc21f05fa 0x14ec49085b58dbe 0xd744c08635030a) (w 0x17e41c1824c8bdf 0x102436586bf1a5a 0x15c0268403080e 0xe0c2f7898a8707)) (q (w 0x163c4678be711da 0x9144be8bdb0b3e 0x15c44c283d707b2 0x2e4a0b3c1670346) (w 0x12c427f4245829e 0x163e3218bc08707 0x221a2cfc9f50d01 0x61414445ef84ae))) (q (q (w 0x182e0e581f08bf3 0x2cba363c30d04f5 0x3dc13f46d984c6 0x98c02a82e50dcb) (w 0x1c061958c3c8def 0x2ea2385c64b1631 0xf3c46782fb0db2 0x1c3e49083d707b2)) (q (w 0xb72395c5371301 0xb7620383cf0812 0x343a396c26113bd 0x59c2904741832e) (w 0x1d7e19a8dce8eaf 0x23b23cecce10edd 0x1eae152879f97ce 0xcd4511863f11d9))))) (q (q (q (q (w 0x28fc0f5865b159e 0x19c4678d790fe6 0x25f43d588af0482 0x1b444c385f50eae) (w 0x1b2c4c586dd12f2 0x102420181670be2 0xbf464e41eb930a 0x204e31f8a0e8f57)) (q (w 0x32f4413c46512e9 0x1b744bc846b12e2 0x261420284071026 0x126c09c89f89057) (w 0xc7c2828ba912f2 0x1c341948c9117e6 0x101c1e784090d7e 0x6ec31f83d707b2))) (q (q (w 0x13402b836b049a 0xddc0be8cd48a0b 0x241c1b2832f0536 0x262c1b5805700aa) (w 0x214e1848bf286cb 0x20ac434802d06ca 0x22bc4c0854704c2 0x15c1b5824d042a)) (q (w 0x17dc282863f009a 0x100c0b38409130a 0x7ac3ab897d0c4e 0x331a126c261198e) (w 0xcbc6e7436584c2 0x25d418484cf120e 0x21a44b88cbd17e6 0x18bc1b2882b08d6)))) (q (q (q (w 0x1eac4bc898b119e 0x101c12686dd0d96 0x6ec0f58985080a 0x22bc4c085470a12) (w 0x31ba0ddc75712fa 0x288c434802d19aa 0x85436e836512f2 0x343c2fa85f102fa)) (q (w 0x10244ae85530376 0x25f40b389850806 0x18fc45781eb0eae 0x354433a83628377) (w 0x15420384090d7e 0x10242f8424d80ae 0xd8e0b389850806 0xd9626783b71b99))) (q (q (w 0x11ac4ba8cbd12e1 0x25f4202840706ca 0xcd40f5895d0eae 0x25e44c5835d1302) (w 0x23b41b186dd0d96 0x6ee45789850376 0x6ec4c386d10be1 0x59c4c284030812)) (q (w 0x2cc21c89748377 0x260414d829d02fa 0x21a431f874104d2 0x2c04476822f13d2) (w 0xf8c194832f0fe6 0x7bc6bc86270cb6 0x25e44c582fd0b12 0x1b7436588cf130e)))))) (q (q (q (q (q (w 0x17c410a82410da2 0x10240f581bb0bea 0x25f40b389850806 0x1b7c2f841bb8eae) (w 0x100c0b381bb1242 0xb0c0ddc9850812 0xcd43ce8a3a83d7 0x7ac49082b311da)) (q (w 0x261c32d86dd12f2 0x854365898b0da2 0x10240dd83630bea 0xd960b389850806) (w 0x23b4467833503dd 0x1d5c4be82bb0482 0x261c0f589210546 0x854365898b0da2))) (q (q (w 0x100c20481bb0bea 0x2e20b3c167130a 0x114c0f5c4550862 0x22bc1b289750566) (w 0x2fc1b1864d02ce 0x6ec2028055080e 0x59c164886882cf 0x359412641678376)) (q (w 0x101c0f541bb9316 0x6720f5c40500aa 0xa44413419d82c6 0x2484434824d92ba) (w 0x29f447682a50552 0x18fc15288ec86c7 0x25e41228a0f1242 0x29f4476436386c6)))) (q (q (q (w 0xd8e1b188690552 0x916122824d12f1 0x25d4126c46912b9 0x91443482c314f2) (w 0x5241268868848b 0x29e44ba81499726 0x18f40f58452849b 0xacc164814912ea)) (q (w 0x5262028407049a 0x114c15982c903d5 0x18f420284070ca6 0x936232895c83d7) (w 0x25e40f5836592ea 0x2e4a0a4c14903d7 0x1540268a0f02a2 0x7ae0f582450292))) (q (q (w 0x261c41d86e50d2d 0x322417682ff045e 0x186431d89811192 0x1a741b381eb0c3a) (w 0x2ea453e88ed0376 0xd8c12289210292 0x15c02a83d9079e 0x23220a4c16707ae)) (q (w 0x359430e8167198e 0x18ec4c081490c9a 0x25e20f5c63f11da 0x7ac49086e1049a) (w 0x7ae0a4863d12ea 0x32842f287bf1431 0x16fc2a582230b0a 0x91429588ce848b))))) (q (q (q (q (w 0x262c36a898702ce 0xd8e1dd81490d9e 0x10e613282670ed9 0xaa461d436386c6) (w 0xbe464482811752 0xf3c1318265120e 0xbb40b383d707b2 0x1b544c382c3168e)) (q (w 0xbb40a486cf1316 0xd8e3cf83bb06c6 0xe845d4814112e1 0x243c244849b092a) (w 0x1dc455089f50bfe 0xb74366837712f2 0xf641e783e31316 0x189c0b3857d07ae))) (q (q (w 0x2ea4331860a8283 0x2c34117814105fe 0x16bc2a8857d0c4e 0x1541ec83cf12fa) (w 0x94c0f5883307ae 0x1340d185d900ae 0xa9433e8167045a 0x24840a48bf311da)) (q (w 0x72c0b4414186c6 0x8bc33182630eda 0xf3c17f82f31752 0xf5c02a804d07b2) (w 0x439841cb9066 0x4412c825b02ba 0x278439e8b110352 0xb741bb876f0ee6)))) (q (q (q (w 0x6140e588c91316 0xd744c0819f0a96 0x23b415281410a22 0x24dc418805717e6) (w 0x248411681eb0346 0x5060ec816706c6 0x2edc3e1880709e1 0x6142df8abf12fa)) (q (w 0x18cc1ae89810a96 0x8b447682a5066a 0x25e40b383631242 0x261c362898b0da6) (w 0x5065f981490282 0x15c4658860d19ed 0x1bdc4348699027a 0x2324117870f0cde))) (q (q (w 0xd9c15283351912 0x8b402b805511da 0x25e40a083631242 0x524362898b0da6) (w 0x59c1ae89810a96 0x13d450f405597e6 0x17fc2f486030c1e 0x27844fa87a31622)) (q (w 0x25e43b787710eea 0x262c16e86cd06ee 0x1614116854b048a 0x2fcc47682a502ce) (w 0x1544c388cf05fa 0x24840a481eb0282 0x2ac3bb06c6 0x0))))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14942159955973048942596),(4,1053962173398220947),(5,1053962173398220963),(6,131952268165232),(8,89464347826477860678582277),(15,10201727113),(17,15973802119),(19,732891937394506636878170759173),(20,927844339186688157),(23,9740205143287027277828),(25,14228750533),(29,1582216129874555527191914881269764),(30,212522434562944746281378621978594027842483066687766532),(34,14942214005766452543494),(36,12617851043),(37,8486430118245580431517),(42,13893074985),(48,27038940060053916451888348754959870716608491257862),(50,101166412513432),(51,132502493790265),(52,105563317510208),(57,770029838001856142396757450788),(62,117659959255191),(64,958536),(67,16175079623),(72,120960574496915),(85,10256777031044749778962),(91,76775054668776904834203831),(92,819742003801809042),(93,609131183648982553635815882901),(94,963870386419851410),(96,1035927981732987047),(99,84630304754977180672507912),(102,55617081717386495095152791),(107,105558955261977),(113,234973840395912376422046390803157348393671558875545618),(114,2576153255909015721329265832493092),(115,75566055071195379098968221),(118,986391685037916307),(123,121506639339669),(125,56825896815999337094086801),(128,125358553669749),(130,131948912222233),(132,6491148536387841599699946125541407),(134,107599010140682712871411717),(142,140203505017030),(149,703177749821822150881258446868),(159,29231214818158094249593038095229667756634238484486),(164,17181564969),(169,1008911880453062808),(170,886458764565334368698143006761),(176,124825206662251983023669283),(179,1695856),(184,540417582215828345356596821566431277760518),(189,12953542840),(196,108203030288100962167349295),(197,10846928735012546469922),(198,10847144907794660253730),(199,10847144912193109418018),(206,819750801170038951),(208,1761337),(213,39553047839231002073372720432780646951064478883846),(216,12953542825),(221,1153035316946714750),(232,9224457533573092040877),(233,932342990810431634),(244,215421214094099937019488870425),(245,16577585193),(247,314474552636884617939814580269),(258,12617965737),(262,131403183644834),(263,107900798851210603804565552),(267,17614096554156082120668578286408024070),(272,742796666782169733297973993489),(279,1523770),(281,2271823009066154195719340926566406),(282,1139548159779242141),(283,106115489931427),(284,8892258482369632387206),(287,314474553079782138637319634992),(289,9335106465119698444445),(291,9445818464105129156753),(292,7600927850414539522182),(293,5152341163862155053838421231714467),(294,13892329559),(295,8855234388183685071007),(296,72542633555360055442088102),(313,1139545961427255474),(324,11437260579666835849238),(327,93696104703966974746763283),(328,140751918342297),(329,2109625644049131916409294293352470),(330,117661636501589),(332,855785096552431766),(336,16040943845),(347,633887566915114843949606633606),(365,15768827496442123310264593983873584913044992463107832351424518),(366,9408947476904020533303),(367,123709354033309),(368,855787295844155546),(371,14794640053176776130566),(386,9445872505652396794013),(393,9445872513898734117021),(413,93696104717478324525719593),(414,93696104717478324525588505),(416,14093884494345543311407),(420,1582186424452580546205703156662278),(421,1004402782663532690),(422,15973802182),(423,2150158270771006118235230364327970),(424,7600927858112060326022),(426,8744788135113588580515),(427,1711436584052031539),(429,9408767324131020636294),(430,1892559),(431,9408668240540568248489),(432,9408767324130752200838),(433,13893115945),(434,14362992737),(439,21104030021522241194728418450864570425),(449,9445872500154973200592),(451,58337681405925716353351833),(456,10872832067),(461,108312768168070),(462,13355991186),(463,116009349562502),(470,11953868503918762827780),(472,9076761955202013356184),(473,15302492357),(476,179226167279687),(478,1753287),(479,1884359),(480,139100570362019),(483,113810326364309),(485,11843381721201470439484),(486,2271899778577775274351287710793772),(488,112710814679174),(489,15302615237),(493,120407396073606),(494,129203489095814),(496,128657491853447),(497,2576175539736417047221157910470704),(503,990909030037299348),(504,100617126486182),(523,12396644407632368042000),(524,9445818456958840709280),(525,2190755283370137787889277928316969),(526,138546787393561),(527,932350688197017657),(537,137455464046739),(538,17181941953),(540,1695923),(549,1067470223769706644),(554,122060220711062),(557,7261417110544757609586150143877161),(558,999917328065290387),(572,124826092304153396034289690),(574,1108007019066613958),(579,9445881521099398504607),(581,15237582615369187237914),(593,2150173130585465956269840052797468),(609,1135030266232471708),(611,140203907670182),(617,2576128491667288936085706539925510),(618,9445881518899032973502),(619,866587045224723671739441291287),(620,14757962764753532796958),(621,15101075625),(626,1008928926708973726),(627,1144037465621479582),(631,943348697831747054072993980513),(641,9445881507354093740192),(661,12953469101),(669,2576175540340879957025722980442150),(671,130857387475110),(674,13134568225872584286281),(687,107598678090285486655184964),(689,37726371512884956802973384372658518878577282498566),(693,101167284404278),(695,15385071002865149583433),(697,107598678099292685909925924),(701,14020088509751536091181),(710,115457101795695841518247991),(711,77380661308241985999913112),(717,1761449),(718,34712080154089510317078669219895243342311999012870),(719,15385147574505182167100),(730,1974465),(732,17978342792608882045847998855509549887244278937122912692387844),(734,153826074712310752356334116195437035700228),(740,277332120402588647808542720046),(741,13503584176538450182190),(742,135255433273383),(744,139101174382740),(745,1080995317913796782),(746,1144046262788374702),(747,12752183446),(749,881451091183207301929778053156),(750,2089185),(751,963853889651154968),(752,1144042962843959422),(758,101165271138328),(759,11437553315291949621286),(764,93695551328666912121233430),(765,108203214751036999385817126),(767,1711436585126035516),(778,4685746706263386819211548544213033),(779,93998484012079937745469490),(817,11611119763),(834,9076653869361651851427),(835,37783433377474536360345636),(839,16980386007),(840,1157564207287697556),(852,1720444884026638398),(853,139653010940059),(855,9482775007046586220722),(857,9482774990003283419286),(864,74355948497810652570968233),(867,1139513522411421844),(875,9335178533710127923373),(876,103366643654809),(883,9445602264932320223377),(884,14499438098204019703812),(885,14647012050793696116740),(886,106179065807071620372715647736749119029252),(887,1080967821934297116),(888,14610172612439680614406),(889,15089733908562725355524),(890,120960709206164),(892,3547421),(893,1004422574141300882),(896,96717644530287048760156189),(897,76776124706047714859458758),(898,2629929),(899,14351918195407746891782),(900,14462598659850004201478),(901,7932955736791659724953),(902,1148548761762881719),(904,15089787958356128956422),(905,129661795582611912733114394),(906,128452869835063674763231274),(907,126035018231867610875183154),(909,3252503),(911,3449113),(912,9445872508950931800237),(913,234973840395912376422046390803157348393671558875545623),(914,3416349),(915,869295345141883030),(916,1947304454500553425822304321011718),(917,1108016364110004326),(918,12282175636),(919,115154685855335948302827570),(921,3252519),(923,3350823),(926,3449129),(927,97020097332607142351749161),(929,3547433),(930,3186987),(931,3219755),(932,1153060609606779073),(933,8744815141316982169778),(934,3416365),(935,2535558722512516134796365530431500),(936,309521885785355860172880551948),(937,3547437),(938,14020088509751603241019),(941,3449143),(943,21104030026469165131906982944323330073),(944,3547447),(945,3383611),(946,3416379),(948,3547451),(949,93697912764113224678694962),(950,13892862098),(956,3547457),(957,3219781),(959,14499618272979467206722),(960,3252549),(961,38387305919409498479984711),(964,17114603689),(965,131956697014313),(966,9224227824150619988131),(967,14610298737421724516418),(968,96716463925155532466659369),(969,3481959),(970,15053020595190753755202),(971,1947311891813782304172406491709446),(975,1695798),(976,3449173),(977,3481969),(978,10872832072),(979,105565330546713),(980,15952663001186538795149480332208685060),(981,309521885896220999688992956457),(982,1053962173263740972),(984,3514721),(985,92369849565224),(987,126035128867289459990167588),(988,3449189),(989,1607853793696514108),(994,139648849559678),(996,125355198398564),(997,89070912028700),(998,93695551328668561455898665),(1001,14020097521899197399100),(1006,126454710026342),(1007,117658617004118),(1009,2535603293493636200440489587474482),(1010,105563989098560),(1011,100066430959670),(1012,89070643593240),(1013,138549337931900),(1014,123156175143008),(1015,116559105376340),(1016,1630392),(1018,116012168552597),(1019,31132238197548901095252000),(1024,17247936584),(1025,1053962173263904832),(1033,17181368473),(1037,1053962173800874068),(1040,38388006967746293205008420),(1041,837762447812599869),(1044,8154447272264659714182),(1047,999917328870326406),(1051,8855464068462991482920),(1065,12550856877),(1073,138003474981012),(1108,732891031327367254858969456648),(1124,38387564200831634429632553),(1126,425883413369146834369548369936),(1139,111527760786504077349240902),(1152,17181450409),(1154,17181761705),(1157,1108016365720379555),(1158,7261870194180952373618037546737705),(1161,9335178533708785746077),(1165,16980558065),(1178,16980517095),(1180,837764099160416317),(1182,1876180),(1184,16576725078),(1186,756688304644497463),(1188,83569393967128),(1190,123155503554584),(1192,111225344855152482161532973),(1194,92364681314329),(1250,14020097521899197530172),(1251,2015401),(1252,1108007568553951255),(1253,106115221569709),(1254,1876077),(1255,1153060609606910145),(1256,9445872513899808170197),(1257,2150158270771006118228631549427716),(1258,864796144299327633),(1259,16980517093),(1260,93697322468302865973043250),(1261,140754468954238),(1262,13171538285660035973180),(1264,3383607),(1265,2629943),(1268,3383655),(1270,17181884585),(1271,9445602264933595480233),(1272,117110337847449),(1273,14295687321),(1274,3416445),(1275,3121473),(1277,2924865),(1278,14056711752231344865312),(1279,16577396884),(1280,16175112365),(1281,2097407),(1282,17181884609),(1283,32702415028987189600061777988242621852080230498310),(1284,117110606282909),(1285,11946590269),(1286,124826092412252981700476978),(1287,17181884569),(1288,114852565098911130903347229),(1289,3121467),(1290,1108007568553976006),(1291,3137857),(1292,108203177889075699699343401),(1293,1126035161471426738),(1294,3137847),(1295,309521886338996882511407456288),(1296,103366442238024),(1297,2015385),(1298,2535588435189964634488698168541216),(1299,1761464),(1300,17181761720),(1301,96718234826097956214775833),(1302,100065961246871),(1303,14161477780),(1305,1139545959749345458),(1306,11437553315291949621270),(1307,12617973943),(1308,3137895),(1309,96717644530288697490612249),(1310,117654254321689),(1311,3383679),(1312,120960574750868),(1313,2097383),(1314,16175079608),(1315,117110606332051),(1316,3137905),(1317,314473646385435442063478226985),(1318,3121521),(1319,12617801876),(1320,1139534415078768788),(1321,1144046262251462854),(1322,609131183648982553635815882898),(1323,1108003720128938134),(1324,15772459181),(1325,14130498728526183006240),(1326,2097363),(1327,17181958328),(1328,14295695507),(1329,1153061709319864508),(1330,15200409884801337065504),(1331,1499284),(1332,17181376691),(1333,2150173131189928875084353894891550),(1334,2150158270771006118235229424582662),(1335,500914421643819640010762882085025894088710),(1336,115457101795695840444506167),(1337,3137917),(1338,774658722688802857),(1339,12617973923),(1340,17181630648),(1341,2097321),(1342,2097335),(1343,314472135117286782008505598000),(1345,1157541660923265108),(1346,77380587498732848811556908),(1347,954858789118541908),(1348,16980123832),(1349,16980385976),(1350,12617998520),(1351,9445872513899338105005),(1352,106115489800339),(1353,103366442295443),(1354,1892536),(1355,1148539965200285846),(1356,139105066459262),(1357,120960977641620),(1358,9445872513900143411373),(1360,3416421),(1361,3023205),(1362,34155881083312061513310249),(1363,4989982851225225242723798423306374),(1364,927846538478362758),(1365,9076626847213192241302),(1367,3023145),(1368,16980517048),(1370,792301272401087145672706490400),(1371,117109935120537),(1372,10957874945921974403120),(1373,139100570402989),(1374,1153060609606844613),(1375,16980418733),(1376,139099832082580),(1377,5071112489035516588560464538108038),(1378,8707709982337003790499),(1379,1507511),(1380,2089213),(1381,14499438109751106387972),(1382,114852565098911132782731324),(1384,1139528917520195732),(1385,9335106465120168362038),(1386,9371810715761507786807),(1387,9445881521098324631742),(1388,97867944714279),(1389,9298167914030587977789),(1390,9297996750854388424749),(1391,1148557009979408572),(1392,1126004372998037658),(1393,111225344855152482161369129),(1395,309520072470557539058821029929),(1396,139646433140761),(1397,309520072064607568948468514848),(1398,7748648029806490263134401504665641),(1399,94905362591999278646181930),(1400,111225344855152483302244369),(1401,111225344855152483302383633),(1402,963886875000078361),(1403,120960977641668),(1404,96718751334932021089067056),(1405,1031445275242807501),(1406,107598567396306945705582628),(1407,1139548159779446972),(1408,20771662175345689708212642910390583321),(1409,10883930309550351187974),(1410,732891635790277066021579030536),(1411,732891636823294734149783724068),(1412,7708197100478817945883887129821220),(1413,14056711752231344865328),(1414,309520072654903379307241332784),(1415,309520072839370820044336848941),(1416,93695551328666912121307177),(1417,74356870835014338048475289),(1418,8707786544080424902813),(1419,16980418765),(1421,257522660409556646080314417160),(1422,968389381894627481),(1423,1711436585059000380),(1424,2924841),(1425,96716463925155532466528281),(1427,2109531549725297279084583215955976),(1428,1157564759190519904),(1429,139105066270805),(1432,2109531549120834369277268628602888),(1433,12617924665),(1434,74357461157846844609806505),(1435,1067474072261771469),(1436,959370087072415901),(1437,14020088513050473963580),(1438,13208440776058035019846),(1439,108203546837467422882717769),(1440,140753998684309),(1441,139646433239065),(1442,139648178307169),(1443,12953551026),(1444,7600927850414807957638),(1445,66497819940297229112336524),(1446,93694961032856553415655449),(1447,1126035161202991282),(1448,2535588436701712380475322606780464),(1449,2535603292889062655211325952065584),(1450,89466672332408328712167432),(1451,8486371569796391895126),(1452,101167016550557),(1453,421969742677092898114105378711087295365124),(1454,215421214094099937019488895001),(1455,102816686686365),(1456,106115221397652),(1457,117111143202964),(1458,14161510548),(1459,117111143235732),(1460,1139527817807241364),(1461,287236245069096510587331256361),(1462,12550774932),(1463,1764730586463366491866564160389145),(1464,106115489931412),(1465,114852565098911131708653597),(1466,14020088509750864994333),(1467,1144031965311123575),(1468,12617851028),(1469,1144040761404145783),(1471,140203907670214),(1472,14093884498194169839678),(1473,842270998464348323),(1475,1108003719926767639),(1476,111225344855152483302449200),(1477,1080989263283986477),(1479,207996898847158477818741964804),(1480,1108012515215065199),(1482,4361228154418754740303500282036358),(1483,1108003719927611487),(1484,8892389092806341533859),(1485,10293634499191645536262),(1486,108203214782563847118823462),(1487,108203546859990918712041510),(1488,17181630657),(1489,141304223498304),(1490,116554742792217),(1491,123151007154201),(1492,1053962173263609884),(1493,1053962173263855674),(1494,111225344864159682825420845),(1495,15973802150),(1496,1139548708125474840),(1497,138546787295257),(1498,2097345),(1499,108203214796077944535818278),(1500,2097403),(1501,108314177724550),(1502,137455463973027),(1505,2150098839976533167854894152990724),(1506,74357571982443518916919446),(1507,11437553315291882373142),(1508,123151745458201),(1509,15033081881),(1510,103366442328211),(1511,138548666662997),(1512,1135010472539693180),(1513,107598567364772951415431204),(1514,2576168111187789829238609527824425),(1515,864753257909059625),(1518,140202431144114),(1519,732894658104826098746225098777),(1520,2576128492272046993798200480104454),(1521,886400735277397602011667947561),(1522,14093884496544566927422),(1523,183),(1524,10200989720),(1525,2576168111189302502788899319250992),(1526,314470925933212749247818432560),(1527,13577880128860883583024),(1528,9372054006909886062790),(1529,1540279),(1530,1499197),(1531,14093884491596093177915),(1532,954852741670437013),(1533,8412679162495584509989),(1534,38386973832960382815510553),(1535,864726315578892297),(1537,1053962173263822902),(1538,1008892082800304153),(1539,881448370804924729788666847273),(1540,14093884482798926438459),(1541,119688341966159519812812806),(1543,140742320717878),(1544,1153060609606779037),(1545,96718751334931471333040153),(1546,1139539913710731452),(1547,2576168112700828914875934930616368),(1549,12953551031),(1550,14093884494341919203351),(1551,111225861386506195044180016),(1552,14093884496544566927454),(1553,172880391634971897449285331096375063085062),(1554,111225344855148633400934441),(1555,14093884491596093202491),(1556,1053962173263708200),(1558,948298946684053609596360024119),(1559,16175079639),(1560,65305546110558776927524043133746167844),(1561,1720444884832141391),(1562,9224480020230516654214),(1563,1657386792259280944),(1564,96718751334931471333171241),(1565,89070979162136),(1566,96717644530288698228932637),(1567,107598678076773038303813667),(1568,65139919988403118505392991128179048454),(1569,864785694038827049),(1570,32704556099276242982012515796421293645621310595097),(1571,96717644530288698296041497),(1572,14020088501504527933500),(1573,14462814868371346866222),(1574,3300910478728064138229404720645039149384146961),(1575,89464347826477860678557704),(1576,732891939054749633958316810245),(1577,129757741744332),(1578,980472087565787576298069237766),(1579,732891937394538163725098360867),(1580,6346436628220253446184),(1581,564532698138107373520033136656),(1582,14020088513050473832525),(1583,777463219196383572383053897751),(1584,11806208974137992618001),(1586,98417163567128),(1587,11843318662559813140528),(1588,125358621474964),(1589,837770694149808189),(1590,96718751334932021089001513),(1591,96717644530287598515912729),(1592,792310943992116007042155880473),(1593,386269332112014665571836854288),(1594,107598678076774687773073476),(1595,277332120402588647808542720049),(1596,1711436583582261277),(1597,1032478869355459468289701797907),(1598,89070979162196),(1599,107598678072269438676475945),(1601,1035916984737120284),(1602,170161456540431890089677970721919457370137),(1603,309519165702428369790238531609),(1604,38387564200828335626313769),(1605,17114341560),(1606,864791187838803993),(1607,12282339485),(1609,2535603292889062637183731960750121),(1611,1040440377788924066),(1612,107599010100150317097525289),(1613,2535603292889062664220725840838716),(1614,309521885896220999688657412137),(1615,14056927951404959334448),(1616,2576175539736601717350269737992240),(1617,2576168112700828914875934930878544),(1618,869298644414054428),(1620,14093884494345342009395),(1621,9335079445721561866444),(1622,2941239),(1623,819743653069250706),(1625,12550865069),(1626,16510755041),(1628,9224227824150619857043),(1629,12550774953),(1630,122060220833990),(1631,38388006967746293205270566),(1632,11843372712352948256828),(1633,1466422),(1634,1876053),(1635,12349489213),(1636,96717644530287598515970079),(1637,1135009372893569078),(1638,968389377598939159),(1639,13221912710),(1640,117110337601670),(1641,89464679944441726964629529),(1643,89765140462371964467937312),(1644,75566940505900969258008722),(1645,140204713099448),(1647,111225344864155832655675433),(1649,16980517017),(1650,115758226189219106992234521),(1651,96718677547956825762431021),(1652,14093884494345342271579),(1653,1139531116543885460),(1654,122060220710935),(1655,120960709206212),(1656,14020088509750462349341),(1657,1139511872741154964),(1658,3121449),(1659,314473646385435442613838135344),(1660,74356870952116174965637269),(1661,309521886228262383120697229360),(1662,117111143202969),(1663,2576175539736417047221157910470688),(1664,120960574963869),(1665,2089153),(1666,117110337642630),(1667,2576168112700828887851586105622566),(1668,2576145827663652890332513010057222),(1669,111225861386506744732852297),(1672,14020088509751939129404),(1673,14020088509751603519580),(1674,17181368489),(1675,1139534415213011092),(1676,117109935153309),(1677,140204242903224),(1678,96717644530287598515855377),(1679,2576175539736601708340871393149008),(1680,766334582261248481629097131633106130795264012695864999942),(1681,138002401026172),(1682,7859182271293958594710),(1683,16174817464),(1684,17114603673),(1685,17114734761),(1686,17114734776),(1687,16510165145),(1688,1148541614467629206),(1689,123709353853085),(1690,123709353730205),(1691,170158797617887948390144828080598986915846),(1692,17114775777),(1693,19608222461947780761275046981909266440),(1694,115758927359171785233547332),(1695,999917328870195223),(1696,2089201),(1697,2576168112700718018210119968669718),(1698,1144037465621504158),(1699,76775054655265005635027096),(1700,96718751334932021021900825),(1701,109413689352338),(1702,14056991003448674394150),(1703,1008922870401277977),(1705,101166680875156),(1706,2097278),(1707,1157541659983642688),(1708,141294761148480),(1709,141295700803648),(1710,13208440776058035019814),(1712,13134644792563942072356),(1713,8412399913481976782872),(1714,2023550),(1715,990909030104055942),(1716,14093884491596093153335),(1717,1157541660788949056),(1718,1157542759495286848),(1719,132506252026009),(1720,8412580083305594781745),(1721,8486367059600433004593),(1722,7822284272946888998961),(1723,1157557054086283376),(1724,14020097521898190544941),(1725,74357350589988336962027672),(1727,846777897230508086),(1728,139100973129882),(1729,1026909785482362908),(1731,842274297334702228),(1732,314474553079809160784839671856),(1733,14020376762668884590700),(1734,12349448250),(1735,101163458895933),(1736,14093884496543895527471),(1737,13614260143429065211996),(1738,40877493286893091262608111814178545712),(1739,114852638899398226502713389),(1740,13245271212161739063344),(1741,9298023804341949243417),(1742,12349317267),(1743,7084252354570109820987),(1744,2015289),(1745,2089017),(1746,1107986675685277831),(1747,7822284278442500759577),(1748,14056991003448674074683),(1749,13245334264205453803579),(1750,9445881518900173562039),(1751,12617973907),(1752,9445872513899741094076),(1753,139652339056665),(1754,8634089657922559262883),(1755,9445872513899740758189),(1756,125358621474969),(1757,16577274004),(1758,135803981602973),(1759,75566534542408513138040986),(1760,11946631316),(1761,1144003376062832766),(1762,130870057148278909912268836),(1763,828746454008078359),(1764,1139548160852983981),(1765,17114341529),(1766,2576121065840700180619236724891689),(1767,21104030026469165131906984044103401497),(1768,9371972910221762240575),(1769,14295720093),(1770,9445872513900143796412),(1771,8080529691580627828893),(1772,819744203160592438),(1773,117659958427673),(1775,17181450393),(1776,9445872508951938695356),(1777,103366643875988),(1778,1157550457016418404),(1779,1157525168248848438),(1780,1157530665806987328),(1781,1711436585864364092),(1782,1153060609606656188),(1783,140204712763580),(1785,1080990369708310633),(1786,117659019255848),(1787,123159664984104),(1788,1026913081601368137),(1789,9335119974269313196195),(1790,105559626539072),(1791,14093884498192760496190),(1792,309521886228262392466546065456),(1797,14462679743887837822992),(1800,8377244297794979301006971771871333),(1801,11437427216151650689062)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2465584,get4 s2465584 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2465584 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x175c4b880b30529 0xdec4348329013a 0x23b43bc8a671456 0x4e45ba8ae70ffe) (w 0xf3c18f8ba90936 0x248411683d707b2 0x154176816706c6 0x25720a0c35d1302)) (q (w 0x233c649815d8822 0x152c02a82ed0282 0x19840b3835d1302 0x262c464879e8283) (w 0x5240a089790d9a 0x15417683631242 0x241c0b3835d1302 0xaac68288688283))) (q (q (w 0x1b344c58bed0546 0x248411681491066 0x154176816706c6 0x21a20cfc35d1302) (w 0x101c65e897508ce 0x25c40cf8979080a 0x67e48381410c52 0x67c0e5c2c91a09)) (q (w 0x50431489711066 0x25e4366898a8283 0x17fc2f2849b0b7e 0x1dc43ba89f50f46) (w 0x288c434419f82ce 0x233c2c2819f1456 0x50418583091752 0x5241eb83d9079e)))) (q (q (q (w 0xd8c490822d03d6 0x26042a5805505da 0x2fda0a0c16706ba 0x4e4197819f94b6) (w 0x2ea44bc898b120e 0xc8c36986c5061a 0xd744c08141130e 0x2484116805505da)) (q (w 0xf5c1ec83cf06c6 0x2e7a02ac14902ce 0xbfc5154141830a 0x7ae2c286808293) (w 0x2d82122c2c10501 0x17fa14ac0990582 0xdda1b1c5830942 0x16cc2904367845a))) (q (q (w 0x13c6290897c8777 0xa7c0f280cb0369 0xc9c3b6819102d2 0x9f413c8099011e) (w 0x98402a88af055e 0x79400f81b48197 0x9e4026876d02d2 0x98402a88af055e)) (q (w 0xabc13c836b064e 0x7e1308055115e 0x7c18f81d503a5 0x15c1ec829f00ea) (w 0x22bc157827d04f2 0xdac065826100aa 0x25c42318974803f 0x1014203809708ba))))) (q (q (q (q (w 0x9f400f81910eda 0x98402a88af055e 0xdac16980cb10d2 0x328200fc63f0cfa) (w 0x13c2026c2270b0a 0x1c344c582611b2a 0x16cc31f8409080e 0x233c113867d0bb2)) (q (w 0xf3c00f8bab1966 0x22bc15783d907ae 0x150200fc16700aa 0x102400f8981032e) (w 0x154457863f080a 0xb1c21c827c803f 0x22ba02bc055115e 0xb744c540cb80aa))) (q (q (w 0x233a0e9caf906ee 0x32c41182fd1976 0xf641e783ba83ab 0x32a0f2c1670bb2) (w 0x27420f429f938e 0x95c0be89710516 0x241c44681b718f2 0xc7c0f6876113ea)) (q (w 0x9e440588051966 0x196c19a8be503ca 0x359416385211302 0xdac33e835d1b76) (w 0xa7c316861d02ce 0x796065801f11da 0x18ec6b28be51301 0x1cc40bc41ed82ce)))) (q (q (q (w 0x56c03880018002 0x18d42898a0d002a 0x20c428485431ac2 0x1ee40ec8055126e) (w 0x1d8c16a82d70ff2 0x59c2be86810fe6 0x95c0f2897d0c4e 0x32ec483832b0cc2)) (q (w 0x75400f88ed0196 0x1fcc51f81ed0e56 0x241c19586610d02 0x15f420284091976) (w 0x7944be862702ce 0x754065801f11da 0x74c1e3841e802b 0x14fc31d819300ae))) (q (q (w 0xdac06584050812 0x89c0ea801f11da 0x1560b38015119e 0x6ec366815d12f1) (w 0x150c11f8b531316 0x1ffc3bc80551302 0x25f4313857d0d02 0xdac0ea801f03ca)) (q (w 0x59c00a88cf044e 0x7e6b28654802b 0x32c16380150cb6 0x1561668654802b) (w 0x152424a86291a3d 0xb3451340578822 0xd9406580151242 0x1c426d897880e3)))))) (q (q (q (q (q (w 0x5600a89210196 0x1c52038c147070d 0x1ccc605415b8b76 0x59e1868a8c82bb) (w 0x1a520bcc6d30ca5 0x25720c9c6d5060e 0x101c65e897108de 0x6ee4ba8869080a)) (q (w 0x74e2a28aa30bc5 0x25d431e8d2f0375 0xaec56340cb8196 0x75612680ca8377) (w 0x25720f2c63b1a5d 0x25c2065c0cb08c2 0x25e436980cb0706 0x261c201840703aa))) (q (q (w 0x1bd44ce4015802a 0x75659085188197 0x301a0f6cb2119a5 0x145211fc5810aa2) (w 0x17f411f424d8aa2 0x19dc0e8423f8c0e 0xa7e55e844483a3 0x7d216ec3a10899)) (q (w 0x5402c435d8b56 0xd9600a8ac280b3 0x2a9a11cc0150471 0x541ad4383802a) (w 0xd8600a836086b7 0xd421c3c0151551 0x540054351802a 0xeee00a8bc48017)))) (q (q (q (w 0x221e3c0151691 0x5415b4009802a 0xf3e00a8b94856f 0xd521ebc0151b69) (w 0x546fd4355802a 0x92600a824887b3 0x12a201c0150c29 0x54014404b802a)) (q (w 0x5600a82428053 0x90e30285fd16e5 0x2a6434588631331 0xd2c22944059656) (w 0x101e24486f48697 0x267a204cad90359 0xf3220fc96708d2 0x19c400443cd8aba))) (q (q (w 0x89c63744398c4a 0x2664362899688bb 0x1b1436689ac89b7 0x13c459489c289e3) (w 0x1b8436789ae89e3 0x2a3c46544f59bd2 0x2a74465450592d6 0x12dc447453f92d6)) (q (w 0x18dc4774541931e 0x17f456645af931a 0x9422c45f18c0a 0x2c3d245f58042) (w 0x18560cd8a548c17 0x148e1d785ab0a45 0xf84004800b0735 0x2c3f6468b875e))))) (q (q (q (q (w 0x2eec67746bf8012 0x2c3ef46e58c4a 0xfbc28346f78012 0x241ce8a1487df) (w 0x352a283c4af07ae 0x10c4312470d84da 0x1c5625485e08e1f 0x19cc395c68b0a49)) (q (w 0x1d0633886248e63 0x33e422447578d16 0x141e25285068edb 0x1e7643c862f10e5) (w 0x216a28fc68b0a3d 0x23c23cfc8790c66 0x1efe5bb86330c62 0x1f0e498863311c5))) (q (q (w 0x2dec317863311ed 0x20ae64f8680904f 0x20c64c6846512bd 0x20c422f846b12c1) (w 0x6e60c881b89063 0xd866d283610705 0x1a521c1c3bd16fd 0x1b344d543118622)) (q (w 0x8741bb48338d96 0x243f443318662 0x270c31889a29077 0x270c31789ba90c7) (w 0x270431889a090d3 0x270c31988fa910f 0x1a6c2d68bb0911b 0x52c0a180589147)))) (q (q (q (w 0x22be2cb85268287 0x233e33886730015 0x12e441dc00b1075 0x241e04b8c3491db) (w 0x2242487c6d114f9 0x2582490c89d0c62 0x185249bc96d0c62 0x18c44c64615800e)) (q (w 0x27c56849579332 0x92e130824a92b3 0x3022391cc5f0e45 0xcbc4aecc3d142e) (w 0x22cc22f88b092e3 0x17ae2f5852092eb 0xeca4bcc2ed0501 0x4dc378497d87ee))) (q (q (w 0xc2c1404981825a 0x87c09c887c930b 0xbb4184837706f2 0xde41158728930f) (w 0x19bc188498b86ee 0x183434f852e8623 0x188c3868b1c8d3f 0x14242a38c988e1b)) (q (w 0x279661c88d293bf 0x232a4f3c1bd02d1 0x2fb24f5c8d308ca 0x8b470049f9845a) (w 0x28562328888941b 0x285e4cf89f91341 0x257a518c30d17e5 0x142464e4a5b8822))))))) (q (q (q (q (q (q (w 0x22cc4cf899d11a6 0x2a064d1865b1346 0x2da2547c4650f49 0x2b40684a998136) (w 0x8ac00840d1811e 0xcbc470401185ce 0x28fc57648e1866a 0xeac28c4a9d93c2)) (q (w 0x2a8e00487a4953f 0x443744aa78b32 0x171c05587190e3a 0x243412c825b022a) (w 0x6145888a9d0bf2 0x464f489e1066a 0x34222e3c21f19cd 0xa0238cc65b18ba))) (q (q (w 0x2644c2471d8646 0x2ab613186c69553 0x171a559c0990e39 0x234c55ec7ff0ef2) (w 0xa04176831f0d06 0x268c32d84950c52 0x24f44d34ac3931a 0x6400d8288959f)) (q (w 0x1dae3b5853895a3 0x2b6617f89fd0fa5 0xb245564ae58c52 0x87c17d8376955b) (w 0x2c664f185ee95db 0x5cc5e989fb15d9 0x17ee0c285fa93f7 0x95431189c90519)))) (q (q (q (w 0x2a7e0ba8a9e9393 0x2722590c665045d 0x9943ef49c98c3a 0x2ca6654828a964b) (w 0x2e72595c1850bdd 0xb2438e4b2d830a 0x1b64117471d8132 0x27d43e982ed05e6)) (q (w 0x261236ccb81100a 0x23a23e9c0990592 0x288a4c2cbe708d6 0x26144774b2f8c7a) (w 0x36fc004498597ce 0x552074c27101d2 0x202c40487610f26 0x55619a85bf0d52))) (q (q (w 0x2f925a4c06d1785 0x1e4c0c2854b0d3e 0x1a7e3ad88070eba 0x2d4e04c82c919e5) (w 0x8ba5b0c9411445 0x28743534b698fa6 0x2da450ec6650bde 0xa9419a8b69830a)) (q (w 0x125431486d896ef 0x2dee31d8a228db3 0x2ddc36c8b7d9376 0x1b6638e8985066a) (w 0x2f9434f8a391219 0x2b0a5bbc5bf0a96 0x133c59780990592 0x261415283350db2))))) (q (q (q (q (w 0xb246a946d98e3a 0x23445bfc0991587 0xcd440587790b8e 0x26325c2c997054a) (w 0x265c5c28dff165e 0x261419a871d0db2 0x223c23588888db3 0x183c58846d98db2)) (q (w 0x3ba34fc69f16ee 0xb2432b411f823e 0xf04047800c8e3b 0xb2413188db0d8e) (w 0x28743b7822f15da 0xcd40c28a9d02aa 0xb240b346c7854a 0x28fc3538665045e))) (q (q (w 0x4e4116837d0ede 0x26e2576c2a5066a 0x338c3638aed16f6 0x8bc58c8c3c8d8f) (w 0xcd40c282c902ce 0x1b1c2678b61054a 0x2b94235896a8d8f 0x4e419a82a5092e)) (q (w 0x2bb654a8992892f 0x27844fa83571622 0xde43b787710592 0x125c4cb82ff0936) (w 0x261419a82a50d8e 0x25d224bc6d90272 0x125e24b82c9144e 0x248c597845f1249)))) (q (q (q (w 0x18ec3814497892e 0x99c13287c88d8f 0x1c0e13287b28db3 0x1f2646e82f31185) (w 0x230e09c849b15b1 0x28fc1468ccd1701 0xbfc1bc497593c2 0x9bc51949858272)) (q (w 0x2a745c385f895b3 0x1a4437a4b1993c2 0x18f404e82c9141e 0xba25bbc4970d23) (w 0x2ab208fc2e3023e 0x2acc43f4aad813a 0x2e16478895d0592 0x2784267876f13c9))) (q (q (w 0x95c0c28b11143a 0x2a643118b5293cb 0x21f43bc8c389533 0x2d84604895d1016) (w 0xc841404b5393ca 0x2d4c04e82c916c3 0x8bc4708b851532 0x2ddc24b8be7155a)) (q (w 0x2e1630c8a0e96a7 0x23e419086d11b92 0xdec10f822d1182 0x202c09c82f10ef2) (w 0x23845598c0910fe 0xa944788aad045e 0x2f9c5bb8b530546 0x2a6443d4ab3892e)))))) (q (q (q (q (q (w 0x22cc556822f12ba 0x228419a84970d22 0x22ea5a9cbe71566 0x227a5bbc2271562) (w 0xbc41bd8b7716c2 0x1de454c887b0272 0x22cc1178c091016 0xa8c04e8691155a)) (q (w 0x2acc450833516a6 0x167254cc49717ce 0x207c0e5459d8c4e 0x2df42678b68955b) (w 0x2dec46c4ab39346 0x8bc561833513ca 0x2acc04d85c70fa6 0x125c5568335165e))) (q (q (w 0x19524f2ca9917ce 0x8bc12b8b111282 0x28fc6ff82c90fa6 0x2acc4f2876f13c2) (w 0x2f9c5568335165e 0x23c24f2ca99092e 0x289c556c8e908ca 0x378a561c2c91567)) (q (w 0xb241178987930e 0x268c44d895d013a 0x28d46e3837892bb 0x202c1178c6b0ec2) (w 0x2741648dff130e 0xcd44ae89851122 0x2df42678a9c92bb 0x2a544cf49879346)))) (q (q (q (w 0xbfc16483571622 0x261c6ff88910936 0x1dc44f08a3f13ea 0xcd4597895d0ede) (w 0x125c5f389e51586 0xa9455944979532 0x125e5f384970546 0x125e24b8b2f1be9)) (q (w 0x199451a8ccd0d4d 0x145c300851c92bb 0x11640928d448a2f 0x18f437a83bf197a) (w 0x261e04e8a2e8a3b 0x1fcc3b083571621 0x133c6ff8a9d1016 0x2cbc6fe892493cb))) (q (q (w 0x1d0c0084497892e 0x55634f81549533 0x258a34fc71b0155 0xcd40aa471b88c2) (w 0x1c6c4cd4155854a 0x125c4c78b2f0e37 0x8b42be83e29567 0x2aca561c627054a)) (q (w 0x72e24b883f0396 0x125e09c82fb06f1 0x1604113820f17a5 0x10041ff86a8841f) (w 0x100654987ee87ff 0x20fe16286a994ee 0x2542055cb9b0155 0x25462a785810822))))) (q (q (q (q (w 0x33da50aca151121 0x2a4c3f54ab38b02 0x2d86168804916a7 0xb440248a930fbd) (w 0x2dde31e8d2e96d3 0x3412418c8310396 0x378c6354b7d903e 0x27fc5114b8d85da)) (q (w 0x20c40e5809d058a 0x2e4e2158cea9063 0x2e56133808f04f9 0x9943f64b9b8fda) (w 0xb144f88b9d84ce 0xd362db834c9757 0x1c6a5ddc49f1125 0x20c40e5898f16ee))) (q (q (w 0x2efe2c48cfe8e37 0x72c4188bab0e35 0x1ce0398b108e37 0x20c653b8a930f89) (w 0x288a5d5c09d0501 0x1c6e38d8bc19aca 0x354a09fc217027d 0x332409f42178132)) (q (w 0x12b42c8883a827f 0x1b4448986970d2a 0x2f1624f8ae49227 0x1bca189c66f0625) (w 0x7fc2974bd3814a 0x12043a5883a8a5f 0x360434a86971bda 0x2174134866f061a)))) (q (q (q (w 0xca419a832f10b6 0x253638d894c8e97 0xc841bb821f10b1 0x168434d4bd985da) (w 0x1b444898bb1097e 0x87c45444bf8646 0xe4c28d89469227 0x19bc5424bdb8732)) (q (w 0x3c01d4a858d2e 0x30065658b5a801f 0x227c01480930f65 0x24c1c847b390f6) (w 0x24c0064391910a 0x30660cb83be981b 0x2532615c46d1299 0x23ca4a6cc2b1792))) (q (q (w 0x28c41174bc997e6 0x317e13380a09857 0x2e3442c80291875 0xbfc42a82fd18d6) (w 0x32061858bf298c7 0x7de0fb81f91a85 0x2db20fcc26316bd 0x2d7e11780291876)) (q (w 0xa4648c6630fcd 0x226a64ac8c110fe 0x73c0f94bd197a2 0x3e4256801507b2) (w 0x12b61b5894c802b 0x1b42b0847705b5 0xb5c5c086a518c2 0x28d419d833d15de)))))))) (q (q (q (q (q (q (q (w 0x27843b18a3f0ef2 0x196c15587f30ffe 0x28d216dc25705e6 0x5fc2f747238e46) (w 0xaac3f982db13c2 0x1c8e12b872285b7 0xf8a4a6cbd30f29 0x17343524bd3939a)) (q (w 0x17364f08a3f0bde 0x230251bc2a3146d 0xa8c51b88e11966 0xc244604a37866a) (w 0xcd451b8be711c2 0x23840b388fa946f 0x2fa619a8be8993f 0x301a59ac6491669))) (q (q (w 0x15aa653c5090a8e 0x1bc53687e30a1e 0x302c375842701ba 0xdc01c803502ae) (w 0x23c07980f50fce 0x207419c83370106 0x1ffc37c88e511d6 0x1f4c43f849f0d06)) (q (w 0x18a432d833511c2 0xa8c470826304fa 0x2fa45f3836d06e2 0x16040724035946e) (w 0xa8c563403982e6 0xcd41518035193e 0x1be2df8ca0806b 0x150c6c440f38b0a)))) (q (q (q (w 0x1b7432943398b7e 0xdc636e8a7c86db 0x12b4213c6d314f9 0xe541cc852c8ad7) (w 0xdbc1b98cf6872b 0xbfc508436f8cb6 0xbf46cb43738c52 0x225410b88d68fc7)) (q (w 0x150c2be836e9423 0x28de2c384d286df 0x22246bc82171195 0x2a4c5104ac792ca) (w 0x176a549c903061a 0x18a41d2857d13ba 0x2fa623088b293bb 0x2682605c17912d5))) (q (q (w 0x327e4d1899d06de 0x352654c2271759 0x251442d40d58062 0x23c415288b29963) (w 0x32de1518461144e 0x32dc47482a51155 0x11844364cb797ce 0x21946d0863d199b)) (q (w 0x327c55d88d299ab 0xa8c4ce862b1952 0x8ba66ec9a10b7e 0x327c51f830d17ee) (w 0x267466e862b0fae 0x15246d0861d127a 0x10dc5b489a1133e 0x1f8c5084c9f9ade))))) (q (q (q (q (w 0xa8c314836f06e6 0xdbe5f2880513ea 0x32a42c0856f0fb1 0x1fe43dc85448adf) (w 0x33866bc858919bb 0x2de21b7c65b06dd 0x118464f4ce3863e 0x2fda0d0c4ad0342)) (q (w 0x2a4c2848665185a 0x23a44b5808112ca 0x18f4549c9610846 0x12b4151836f1816) (w 0x24f44b389690342 0x12b46b784370342 0x335465b8be7006a 0x287a01ac2a3152a))) (q (q (w 0x22400086eb1302 0x1844286843b011a 0x27743d087b90a26 0xdcc24f82ff0ff2) (w 0x62a7857d074a 0x19e658806710e9 0x2672044c2ab12a9 0x6ec044408d88c2)) (q (w 0xd61b580350f4e 0x22619782f1033d 0x62a0cfc22d17d5 0x27dc1b9415d82ba) (w 0x1320d0c2ff1456 0x14243d5404d85fa 0x2f121b7cdf31366 0x27dc3f149dd8266)))) (q (q (q (w 0x8bc46c832f0f22 0x225c5f9830b063e 0x27e46c64a1f8342 0x16fc02688c11b1e) (w 0x225a5e2c1550a96 0x2fae17f8c6b0fa6 0x23641b98217112d 0xf8c3b8858513ea)) (q (w 0x196c3148beb15f2 0x29dc6414c0b845a 0x30b644b831f0502 0x236417e858507c5) (w 0x302c43981a1185a 0xd41168bc511ee 0x425e2c65b0c52 0x1cf42fc8be308a2))) (q (q (w 0x1dcc4f089e9153a 0x262a228c3350ede 0x262e6368379021e 0x226446d8abd06e5) (w 0x262a55ec7d31966 0x278424f876f18d6 0x8bc50e85ef15ce 0x12b42748875157a)) (q (w 0x212432d8629006a 0x2af60c283351306 0x196c4e2810901c5 0x1d9463d876f18d6) (w 0x1d644f0849d0922 0x17bc573825705b6 0x14243778a8d045e 0x196c31489b306de)))))) (q (q (q (q (q (w 0x6144a789831092 0xcd44dc8abd13ba 0xf344e240e3806a 0x171c635865b05aa) (w 0x12443b289f50ede 0x95c3ac89e1093a 0x7e411785ef15ce 0x277444c80e30a22)) (q (w 0x23e419a8185157a 0x2f144c1894f1372 0x38e5f38629006a 0xc7c5e6870304f1) (w 0x1f8c1b9887b113e 0xcd45f2880513ea 0x38c45088bb1172 0x38e5f386290cb6))) (q (q (w 0x26fc4dd815511f5 0x38e5f380e3117a 0x8bc0258dd916d9 0x21fa084c87f13f2) (w 0xbcc117804b1922 0x684460887f0212 0x152c2df885b009a 0x196c314803502aa)) (q (w 0x12c6418b6c8213 0x8ba16dc89703f3 0x124416d836f8e46 0x1d8c4fa88d90d06) (w 0x1dc42c1858513c2 0x18a457c83e30ede 0x252c4bf822d0cb6 0x19dc00442db866a)))) (q (q (q (w 0x7e411740e981d2 0xb6c17e82f311b2 0x23dc43981a1112e 0xd416482b30212) (w 0x292461b41098cb6 0xb43cb42db9866 0x42407143cd8056 0x12742488a6a8213)) (q (w 0x1a0c05480a70b8a 0x2a744fa85f90d4a 0x1dbc3b889e1147e 0x17e2053c65b0c52) (w 0x1a0c3f989e10186 0x17e2061c6290922 0x135e4f08a9d09ae 0x14d4054854d0771))) (q (q (w 0x1d843c985f9121a 0x156c352880b1012 0x1a0c24e8a6d0ab2 0x30c26b87f3138a) (w 0x4bc38887850f5e 0x29c636837918c2 0x18a401a84ad09d2 0x29e0c283350cb6)) (q (w 0x8bc0258c0d16d9 0x29c17e82f311b6 0x23e419a89dd1132 0xd416482b310ea) (w 0x26e44a789831092 0x34da025c0e30212 0x1a0c6888231025e 0x18a457c833106f2))))) (q (q (q (q (w 0x29e32d8c5d066a 0x8bc061c7b316d9 0x1f8c44f80a705e6 0x202c402877913ea) (w 0x228419a8be513ba 0x18a416482b310ae 0x22b445388150cb6 0xd402588b91176)) (q (w 0xb40d6404b81c6 0x55415988fa8213 0x12c45e89bf1376 0x2dec42d404b81c6) (w 0x38e19a804b17ce 0x21c2198c7d31129 0x27142b8857d0a42 0x8b41bb877113ea))) (q (q (w 0x21645af88548773 0x127617e82f305fe 0xaf454a43b98772 0xcc44a3836e857b) (w 0x124429082bd11ea 0x271434185710afa 0x1d8c4fa837318ba 0xddc3b7877113c2)) (q (w 0x8b432d8629006a 0xcc61648a8c857b 0xaf417682f3045e 0x12c01a80e30772) (w 0x8c439440e38c52 0xddc1bc85c3021e 0x28fc3bc86a51702 0x43e32d87f30ffe)))) (q (q (q (w 0x12c0718b7b10ad 0xb6c2aa895a81c7 0x38c456822d057b 0x6c61140e38cb6) (w 0x154461f80c5035a 0x1ee43a18337066a 0x1de41bf8c610ff2 0x196c31486810ffe)) (q (w 0x14e216dc57d045a 0x16dc06284d796aa 0x1a043ff87431942 0x2a5229ac65b0c52) (w 0x155447445598566 0x1ffc3bc837f0a6a 0x8b432d86290d02 0x23d44e68335006a))) (q (q (w 0x14a401a82db0ab2 0x325216dc3350c76 0x8bc16d82fd17ea 0x684025832f066a) (w 0x225216dc0e30cb6 0x360c5b64535991e 0xdbc44a85598052 0x251c46b853511ea)) (q (w 0x15c42be84910a42 0x1f8c62e89c50d06 0x1dc44f0876313ea 0x18a401a83770ede) (w 0xdbe32d81a1045a 0x156e07182db17ea 0x4bc09d8c010e11 0x1de43a1837d18a2))))))) (q (q (q (q (q (q (w 0x1c0e3f987ff13c2 0x1bac052825b0519 0x2784550810d187e 0x1544314876f0ee2) (w 0x4bc09d87108e47 0x1e3c3ca872306fa 0x1c0c62e867f0922 0x18a446088c71032)) (q (w 0x144a3c2c551045a 0x1c0c1ccc3930732 0x6c0228735031e 0x4bc09d80c5035a) (w 0x1d0c3dc837d187e 0xd43ff87f90ef2 0x105a022c551045a 0x1cdc3cc8723189a))) (q (q (w 0x11bc3ca877f0f1e 0x16ec01a84ad09d2 0x11433f849118ba 0x1cf432d8c170b86) (w 0x1dc45508c3f0ee6 0x1dd43d185e90c52 0x20720c7c22d0aa2 0x2a841cc818f15a2)) (q (w 0xd43b7877113c2 0x2db20c7c5510c52 0x20721c8c0290722 0x6400b801b1a76) (w 0x4ec63983910e32 0x12440c7837d025e 0x1e140228c5d0cfe 0x154460b85bb0b86)))) (q (q (q (w 0x6841168629006a 0x156446b40198cb6 0x15f400c4045912a 0x6632d81a1008a) (w 0x1e6414488e50efd 0xb41e68417022a 0x17a424880170056 0x2e0462e867f035a)) (q (w 0x28fc4fa873d0f46 0x1dc43b9877513c2 0x170c2dd86290ede 0x6b2022c65b182e) (w 0x3163ff8743018a 0x31cc20186630739 0x317433f8491119a 0xdf4097813b018a))) (q (q (w 0x14dc29c817d008a 0x305c2db85bb0b86 0x18a401a84ad09d2 0x144432d81a1045a) (w 0x14942d58032808b 0x155446540338a42 0x10dc31d80450066 0x8bc2ad8019139a)) (q (w 0xb6c1b782fd05e6 0xaf4071804b0a52 0x227a00cc65b045a 0x57c0c640338186) (w 0x644aa404585aa 0x11dc2e4401981c6 0xcec16b86a51702 0x196c4f08763147e))))) (q (q (q (q (w 0x2dec43a40c384ae 0x660258019020a 0x5d4209840d0b79 0xd3a062cafd0bd2) (w 0x1b4062857f0b02 0x1a9c0bf8c1d08ee 0x28d416a82d70d4a 0x1e8c60f85ef0676)) (q (w 0x27843b18a3f1542 0xddc3b787710eea 0x95c332822d006a 0x12e5bd804a818b) (w 0x38e2908bef0a71 0x12e00c804b10ed 0x12a0c7c61316b5 0x315200cc0191766))) (q (q (w 0xb24522404b825e 0xcd453e885b057b 0xdb216dc4ad0dba 0xcee31f84ad0566) (w 0x23c21b7cccd10c9 0x2a643ff439188c2 0x291425643cd8fe6 0x1d842fc44038032)) (q (w 0x1ca45c0810b1016 0x8ac1e683731316 0x11441bb837918da 0x21c41b78547089e) (w 0x2034430886710b6 0x13a420182c910e6 0xb6c32d8035095a 0x9fa085c0190676)))) (q (q (q (w 0x216442a80291876 0xbfc117833104c6 0x42c17682fd05e6 0x18ec65a84ac8217) (w 0x14c2085c0190216 0x1dbc4f089e91c26 0xcc6500885885b7 0x42e21b893d0215)) (q (w 0x7e644b81f911b1 0xcee237846312c1 0x25941b7c4691339 0x12b4617833a879b) (w 0x1f7a085c10b0032 0x9640c644038cc6 0x27843998b4d0512 0x7dc11287f30de2))) (q (q (w 0xcd432d81ef1af2 0x118c459418d8152 0x12b415e8857185e 0x17ca085c0190216) (w 0xaf400c41f7842a 0x30bc4d14019895a 0x42c00c8bce844b 0x2162085c56b0033)) (q (w 0x215441d89fb0b32 0x1a5c6f68235094e 0x1b4c337830d0d2a 0x12dc4518234881b) (w 0xbc4177885510b2 0x103442e80c505da 0x219442d88710e96 0x21d4406886110ce)))))) (q (q (q (q (q (w 0x1e2c25686d3006a 0x10361648a8a818b 0x312189c4b70625 0x42c2568019081a) (w 0x216c0aa8872818b 0xbec3d6440d90ea 0x37b42ca84a71752 0x3122acc6950d2e)) (q (w 0x2c1a062c437127a 0x142410f817303aa 0x1a6c25a8bb083ab 0x156e19085a30dae) (w 0x216c0ea893510e5 0x18ac2a983a506e2 0x2164432803510e2 0x6436980c50ab6))) (q (q (w 0x31400c89d7095a 0xb2453c83908ab7 0xe46369881311d2 0xb2453c846111a5) (w 0x745e1456b8da6 0x2cb40fe855d02da 0x146454f839717c6 0x31ec3c982d50a8a)) (q (w 0x1d743b28aa10e2e 0x199412b85ef0eb2 0x15ac2d18311045e 0x18ac1d2850903aa) (w 0xcd425686d3006a 0x2321cbc54d030a 0x23636982c914f2 0xbb42b58b850dad)))) (q (q (q (w 0x18ac1d2839703aa 0x1b4c01a854d011a 0xc34117408d895a 0x1cc2b882570d2a) (w 0x1ce10f81730836 0x1cc29f83211195 0x2344b28a0f0c32 0x19f401a8391066a)) (q (w 0x2502039c4ad0da6 0x1cc4b38a0f08c2 0x6425689350da6 0x31400c855b13ae) (w 0x12042b48c0280e7 0xb8c34b86951bda 0x238433782631b02 0x16b434d408d8652))) (q (q (w 0x11bc03940c5896a 0xfa46008e0a83ab 0x22c2f480f500be 0x222424485710266) (w 0xc3418986970d2a 0x24cc4ad84e90cde 0x1ea2045c22d105a 0xb5c0bf80a508ee)) (q (w 0x17bc51a86a7169a 0x8bc3328257067a 0x1cf43d18c510116 0x27843b18a3f0e4a) (w 0x1dbc3b887730eea 0x42c47483351a92 0x64369803509d2 0x24cc3c58073095a))))) (q (q (q (q (w 0x25a41168965105a 0x232c1ec8aa68117 0x37b444484a705f6 0x19bc18986970d2a) (w 0xf6455140a585da 0x31434d83050cda 0x222446584b7046a 0x29411782f105de)) (q (w 0x1b4c0ea808b05da 0x9fa045c4ad0032 0x129c2c880090142 0xc4c34b86951bda) (w 0x296337830d04c6 0x2c44085c93512cd 0x278453e88e904ae 0x4cc10f83750ede))) (q (q (w 0xc8c19088891196 0x1fdc085417f8da6 0x24305410b8266 0x19ac33680c503ab) (w 0xc1633e853f1196 0x8bc0858bf311d1 0x1b4c18280bf014a 0x19b42d081d48217)) (q (w 0x12dc11a869b1bc2 0x8bc0bf810b1112 0x10dc36980bf014a 0xbb417783048217) (w 0x294117832f0216 0xd421b808b08de 0x2fc25680190da6 0x314629408b80e6)))) (q (q (q (w 0xc4c2ac40a58b52 0x1eb2085c2ed0cde 0x305434d866d0b4e 0x24e417784b7046a) (w 0xbb4052810b045e 0x29f447440a58da6 0x11bc4b389691192 0x10dc05289d71486)) (q (w 0x64045810b8da6 0x2fa2039c073095a 0x22ac36982c914f2 0x1cc256801910ae) (w 0x2f9451c8b3e8033 0x5fe48788a08117 0x6600c807312a9 0x89c1f181bb10b5))) (q (q (w 0x21643148c630afa 0xb1c43b887510e2 0xc162a4856e80e7 0x196c1b9857d19b9) (w 0xc4e2df830511ba 0x26d446b86290099 0xc4e2df85490626 0xcf64dd83e311ed)) (q (w 0x226c44a8ce110f9 0x89c19c43138626 0x25ac4b288cb198e 0x6ec19e43138626) (w 0x35cc17f86290afa 0xc4c44b89bb1362 0x338446d431386d6 0x26fc4b489b31372))))))))) (q (q (q (q (q (q (q (q (w 0x1cc5548a950626 0x1ce1318cbb058e 0xc4e43b8c631599 0x4b451a869f1301) (w 0x2fb41bc88fb043a 0x85c17681bb1136 0x15142be88dd16c2 0x1d843bc832f0116)) (q (w 0x150c6548aa11016 0x2cf41fe87a30b7e 0x18ac18988090f26 0x1994613880513ea) (w 0x31e4563408b858e 0x6c189808b12d6 0x18ac2848bb718f6 0x199400c82c7006a))) (q (q (w 0x1e4c40289f50b7e 0x2842045cc271012 0x21c431487e318f2 0x20144fa808b136a) (w 0x22e00c82c7184e 0x28fc43283410001 0xc4c63187f3021e 0x21dc406886110ce)) (q (w 0x68c01a84ad09d2 0xcbc3328019058e 0x408743138c56 0x15f419e89c5043a) (w 0x21144a581bb17d6 0x2a544b389bb12fe 0x12b4274862b0626 0x6416381a3006a)))) (q (q (q (w 0x6045832f0cca 0x4087ca951361 0x600c82c70116 0x4b46c8823306ed) (w 0x2b9451f8779026e 0x31e424f87f30ffe 0x338446d82171132 0x31ac54a89691372)) (q (w 0x21244c189b310ea 0x19941978001137e 0x68c01a8073045e 0xf8a000c019058e) (w 0x6ec46588e9044e 0xb1c2be8cc708de 0x2ecc31582631976 0x22546c18d8680e7))) (q (q (w 0xdfc19481330d0a 0x23d43bc863f19ce 0x1f8c2c283e30ffe 0x235c6b88629198e) (w 0x32ec1318073136a 0x1a02039c2c706d6 0x2f42045c57d18d6 0x22c46e889b063e)) (q (w 0x27d43d18c131952 0x202c40288090ef2 0xb1c2df8c270a86 0x1e92096c22f0cca) (w 0x222431d890b1b3a 0x16dc23782c712ce 0x22c3f98a3f0d4a 0x64163803513ba))))) (q (q (q (q (w 0x18ac117832f0cca 0x85e54a89ba826f 0xd4315812d026e 0x23d209bc019058e) (w 0x1de44fa8535014e 0x2fb440588051ae2 0x251c420836b184e 0x43c19789dd12f6)) (q (w 0x8bc09b89b518d6 0x64163803500e6 0x33844b440738002 0x29c54a89b8814f) (w 0xb1c65d88db014f 0x2de2087c9b30032 0x22643778049181a 0x8bc19789dd014e))) (q (q (w 0x1cc4df89b3021e 0x6401a82c70002 0x56419a815c8003 0x28fc5cf86a50036) (w 0x8c410e83fb13d2 0x208419c8c9b0fe6 0x16fc2be865b138a 0xb1c52240358a86)) (q (w 0x400c84ad00e7 0x6340978cfe8003 0x11844b240a78b12 0x1b4c68a410f933a) (w 0x258418288d2826f 0x26845b485bf0642 0xb44549415990da 0x23a419a886512d2)))) (q (q (q (w 0x4dc33e815908c2 0x291425680190002 0x1b4c00c82c714f2 0x8d209bc4ad0002) (w 0x1a3c19d41598646 0x4de2568001026e 0x29e44cf846112cd 0x6436982c7120a)) (q (w 0x4de0008137095a 0x641638a79021d 0x4dc25680010da6 0xb1c0324001998a) (w 0x43e3698a7a8033 0x23c209bc64b1625 0x27e20aec8b302aa 0x2c2c3f1418d85e6))) (q (q (w 0x34f2119c2fd044e 0x67211acbe50a12 0x1b846ef419d8412 0xc161328d188413) (w 0x8da0c9c66f0325 0x18e466d42378632 0xcee20289da8627 0x90a1b9c3171afd)) (q (w 0xc3c074424385fe 0xe461848ac481d3 0x176a068c2b101a1 0x18bc0a043978c4e) (w 0x7a617881e88283 0x18521f7c4af07dd 0xae41b043fb84d6 0xff631b85fa86c3)))))) (q (q (q (q (q (w 0x52202c5471659 0x18cc29d4015864a 0x3e02e800e864b 0x2f5220dc33f1439) (w 0x189c5844477868a 0x74e2a481d28903 0x39201cc5470071 0x18bc68340e58a86)) (q (w 0x6ae2a981aa8a33 0xcea29ac6090b71 0x19241fd433b8cd2 0xd86322836087f7) (w 0x552202c6350809 0x5c00741558c5e 0x106e319841a801f 0x6aa01cc2230071))) (q (q (w 0x108c29a41ab8552 0x109621287128847 0x27842e181811651 0x1142f74535947e) (w 0x209a022c2570cca 0x14fe5f3853b952a 0xacc34e8a950f39 0x1566000863310b6)) (q (w 0x434e82c90a7d 0x287c434453f8ab2 0x18bc30285fd0d3a 0x156629f82ab0002) (w 0x268c0d08c811241 0x6845d9455b8c0a 0x66c23787a48abb 0xca414e829b016a)))) (q (q (q (w 0x18c42ad82610c5a 0xacc34e853f0002 0x214c43e40b58ab2 0xaac2fe889b0466) (w 0x430280b50aba 0x14fa05acc810a7e 0x8cc465429d88de 0xa74444896b16b2)) (q (w 0x2d4117832f0aba 0x18142fe853f0556 0x2d600082b304c2 0x14fc05a81bb12a9) (w 0x15443d58c94816b 0x18cc30281a10c0e 0x24f46e845598a7e 0x156634e84370ab2))) (q (q (w 0x17f42ac82331929 0x23ec0d0836b0f4e 0x43028633016a 0x148447a41a18a7e) (w 0x27d46f585f10ae2 0x8bc17983770ee2 0x23ec11681a111c2 0x2d400086330f4e)) (q (w 0x22820d0c36b0a7e 0x2d43df81a10b36 0x2d600086330d3a 0xacc0bc829d174d) (w 0x68629f80b50c7e 0x1efa14ec00b1869 0x2d434e80010d1e 0x11b429f40b58342))))) (q (q (q (q (w 0x2d4256863311e6 0xcbc61540b58342 0x12b60b3822e8343 0x27843b187330089) (w 0xabc59a40458096 0x28ac62c837e8097 0x6c29845598266 0x11944324531803a)) (q (w 0x25c3f4455b90da 0x189c31780348abb 0x14a4522840c806b 0x15a62f6869d0f3e) (w 0x126c223809f10a9 0x18f443689e50912 0xa9419a86550c36 0x318c2b4886f10b6))) (q (q (w 0x2ac420645698bda 0x21dc34e879f0a52 0x14622b4c5ed0ad2 0x21940be83b70a92) (w 0x195431e886d00ca 0x196c42b8a9510e6 0x26146de885480cb 0x21b46ff880b0ef2)) (q (w 0x2914513865510de 0xcd4032887500ce 0x1962b4885710b6 0x43c4378a270ab5) (w 0x15a442b806510ee 0x1965f3853f10d6 0x19e34184a109a5 0x1c6c0aa82bd1329)))) (q (q (q (w 0x2bb4477836b0c66 0x35d43328ab2857b 0xc34190822f11a2 0x264c2a18035132e) (w 0x2a5417689951322 0x22c441f8d6f127a 0xcd4319871b057a 0x1945f3836b11de)) (q (w 0x23245be42bd8a7e 0x12844258d048943 0xaf404e8b8d17ce 0x27fc1b644a180ca) (w 0x45462d436d813a 0x11d41f38413051a 0x8cc2ff85e90c06 0x1dc44fa89e10b0a))) (q (q (w 0x16ec5c087750f46 0x2be43b78a3f0d4a 0x7ba08ac65b0c66 0x211c66841ef843e) (w 0x2741b684a1152a 0x72a1f3c065057a 0x1a741b583e70a76 0xf9e0d1806517ce)) (q (w 0x12860bc861b14a1 0x145c0d783c50bd1 0x1dd4550873d0f46 0x16040b987710ee6) (w 0x26fc0aa8216878b 0x2741b684a111f6 0x1efc348888c842f 0x68c1f382170396))))))) (q (q (q (q (q (q (w 0xaf45f3869d06d6 0x205c68241cb80ca 0x85c6dd8654842f 0x19415e81cb013a) (w 0x20ec1eb8af680cb 0x85420c8b990766 0xcd41bc8af90252 0x21cc1a686a48397)) (q (w 0x72c3b78451147e 0x21c36e88650aa6 0x215417f8ac310ea 0x203404f855d04ee) (w 0x1a743cf886710c2 0x21c40f788590cb6 0xacc42d83350546 0x72e16482c710ae))) (q (q (w 0x85e42d83350771 0x12245b68ae710b9 0xaf64388627088e 0x37344fa80671315) (w 0x155c1fe83b70f82 0x10ac214883b10da 0x4a411583ef057a 0x1144636837915f2)) (q (w 0x196c4338861101a 0x7bc42c862709d2 0x21c44328553066a 0x19c3118a0a80cf) (w 0x1b745218873057a 0x21640e5821710ea 0xa8c438862703de 0xb1c42b869d0f3e)))) (q (q (q (w 0xacc164885b066a 0x27842db876a80cf 0x180c53f863b0397 0x2be410b840d0ede) (w 0x1a743cf85d9045a 0xc9210bc85b066a 0x21644398571030a 0x1b745008a430a42)) (q (w 0x215417f821710ea 0xacc42d82a3013e 0xaf616482c710ae 0xbf442e8b6d10b1) (w 0xb6c2e3434d85e6 0x6142a68a0110b2 0x290c4368873076e 0x21d436e8c2f10ca))) (q (q (w 0x19c15e834d042e 0x215c34e879f0546 0xb2442d8335058e 0x2db442e40678566) (w 0x216c561821785e6 0x31b42ce42bd813e 0x1de44fa8d1d1992 0x217216dc80b100a)) (q (w 0x2c6451a887303a2 0x1a0c41d87f313c2 0x122425d84ab0146 0x10a431e86f508ae) (w 0x37fc5c0886d0992 0x219c430880d05b6 0x21540f788590cb6 0x85c19a86271186))))) (q (q (q (q (w 0x215404f82bd10ea 0x189c0f788c310b2 0x216c19a869d0f3e 0x27342ff41d190de) (w 0xaf63b889f5042f 0x215417f849b130a 0x216c19a82a3013e 0x290a16dc2b30592)) (q (w 0xdac2ec840d0dc6 0xdb633e869d0f3e 0x37fc008854d10c9 0x1dbc3b98a3f0e7a) (w 0x219c430880d0b8e 0x21bc4398331066a 0x12241ab89748023 0x21b421486f50bea))) (q (q (w 0x1dc451f89f51bfe 0x280442c85c70ede 0xdb443a80110c76 0x74443882db069a) (w 0x1e7c151806710de 0xcd416388570d3a 0x4615982c910b6 0x1a6c30f8b371761)) (q (w 0x297452840678d2e 0x12c4033827703a3 0xb2400888770da6 0x8b41e2886485b7) (w 0x2e1c43643318aa2 0x19644b88a350d4e 0xcd4519862510ba 0x10fc1ec8698869b)))) (q (q (q (w 0x21641a6861f0856 0x1dbc4f08a3f0662 0x8b4206837d0c76 0xcd434e879f0bb2) (w 0x20ea1a6c13910b6 0x12e42548bb11baa 0xd3443a86d100ce 0x157413b827510aa)) (q (w 0x215c15982a3013e 0x21bc0088877058e 0x9ca033c2c905b6 0x111c25c883b18ca) (w 0x21641908ac116ca 0xa8c09c837d0662 0x18ec116885b066a 0xb1c42b85d9081a))) (q (q (w 0x2e4c159869d0f3e 0x21dc03382db10de 0x2822139c2c90022 0xc8c22383318c46) (w 0x21dc1398855097a 0xb2443880670022 0x21743378dc880cf 0x2f6424b8c3d10b2)) (q (w 0x1142139c4bf10aa 0x9cc49a88730a8e 0xa8c438806710ea 0x1e7c4338861101a) (w 0xcd416388570d3a 0x4443b82b310b6 0x19e16482db10de 0x169c34487f50c49)))))) (q (q (q (q (q (w 0x9ce13a85210a4a 0xef437a868d0a41 0x18ec3638a4304e6 0x1a743cf85d9081a) (w 0x21dc16388570566 0x9ce03382c90022 0x19c13989d710e9 0xb24435801110ee)) (q (w 0x142430b8b108023 0x14fc008806480cf 0x19636e8a428023 0x10a42f283bd1721) (w 0x12c44e8829f0ae2 0xa2c3018bd284e7 0x1a942db853902fa 0x2be43b789e1147e))) (q (q (w 0xb6e32d83350c76 0x19e41a6c68b0889 0xd3a1b6c61f0cee 0x23c20fdc15f03f6) (w 0xd3e116899f05b6 0x14b219bc3371845 0xee61db85bf0a92 0x1a744ab80b5110d)) (q (w 0x2e0419a88ee87af 0x128c4478475191e 0x19fc1d182ff11a2 0x15cc1cb89c51af2) (w 0x1cec51f8aa113ea 0x189c2be8cd30e72 0x22c44ca8df90cb6 0x24ec4af89971322)))) (q (q (q (w 0x9321d1c00112de 0x2644458857d03da 0x7b605a895f132e 0x181c0f681051329) (w 0x7b627483a30bfa 0x331c4478cc11455 0xe8e13082b3191e 0x2db41ecc02918f9)) (q (w 0xbfc484888f07cf 0xe8c4778ac3161a 0x15f4155822d11a2 0x265432d862702e6) (w 0xe8e4cb89911162 0x7b41d180b50209 0x17e42648cec820b 0x1ce44c689e1153a))) (q (q (w 0x290c4c98b0508d2 0xdc44778335005a 0x257c45880870556 0x4408286dd0002) (w 0xdc4521882683db 0x1a740f683a38dba 0x1c220f6c011020a 0x2e41158acb020e)) (q (w 0x10842188d3b00ce 0x132422a84530146 0x26345c08d910c7a 0x6ac23481851016) (w 0x23bc19a8a431326 0x189c0ba82ab0aa6 0x21c01683710cb6 0x257c4cb89911162))))) (q (q (q (q (w 0x441a896f1276 0x4408286dd017e 0x1a7408283a303da 0x87402240678022) (w 0x22c1f18cff0fe6 0x32ec6c7822f025a 0x369c19a823311a2 0x189c2be81bb11de)) (q (w 0x26444ca82c70cb6 0x441a896f132e 0x1160d1801106d6 0x19c022862d138d) (w 0x19e0be8018808b 0x30bc045c4691319 0xe8c00040b992be 0x4434e80450172))) (q (q (w 0x2e65d28010808b 0x189c17e85891909 0x99463e41058556 0x42083c28104f2) (w 0x2e44c7412d9796 0x2efa022c045025a 0x266a05cc62705fa 0x7b6238812d88d2)) (q (w 0x7b41b8ca3d12c5 0x2c14382837887df 0x11a447843fd866a 0x4cc01682ab07fa) (w 0xa2c12d86ea87fb 0x1dbc67889e10f1e 0xde43ff85870aee 0xcd40d5818519fe)))) (q (q (q (w 0xaac31388f11072 0x5b40ba81330c5e 0x25ca0b6c46907fa 0x11a449f417588d2) (w 0x2244182840287fb 0xff40b684691502 0x151c29481a302ea 0x18f46bd416d8022)) (q (w 0x31b451b8b8082eb 0x201c3408b1f18c2 0x27843ad89f50ede 0xcd405485f90eb2) (w 0x24cc41688e912c2 0xefc5f3817502da 0x11405f85290c5e 0x4415586270cb6))) (q (q (w 0x15f41e58a2a82db 0x33d44e243cb8c4e 0xff6313857d19a6 0x2682201c09f14cd) (w 0x1940f6440d88d2 0x10661e5840d083e 0x21fc0b98d351181 0x1942068ac307fa)) (q (w 0x23ca1fec419083e 0x106632d8a0d1586 0x1bca1fec3fd03d9 0x33c463b879518a2) (w 0x1cf4352825904b6 0x1dcc51f897513ea 0x15dc12cc76f0ee2 0x18cc67f83790b0e)))))))) (q (q (q (q (q (q (w 0x253c4c18849066a 0x196c09983cb11f2 0x22621e5c2ab0c4e 0xb7c43f442185be) (w 0x21c1e584211586 0xf2e31e84290bea 0x962228c47111e5 0x15dc41e894312ee)) (q (w 0x33fc46183790b0e 0x4cc22883350c66 0x154c15586270cb6 0x27c63442598832) (w 0xf2c12c84711126 0x10a431e81750bea 0x2fc2a98be707fa 0x9660b68011008a))) (q (q (w 0x27c0618b6d045d 0x22243b785870aee 0x4f44618c4719fe 0x25a4465806512c6) (w 0xcd43198ac303de 0x259c4998be711d2 0x44155816d04b2 0x32061c627008a)) (q (w 0x7b4008400d812e 0x7b6099887a82db 0x10320f7c4691165 0x96601a81ef00e6) (w 0x964455807312d1 0x5b41b84035806a 0x21ea01ac011006a 0x33fc099816d9a6a)))) (q (q (q (w 0xa9c0538837113e 0x22cc45c88a100ca 0x1efc31388ad102a 0x34d444b42598d3a) (w 0x29c67f88d90266 0x25fc4cf88f70afa 0x291454a89b9108a 0x1a743df8627058e)) (q (w 0x29e12c836b0f4e 0x228426782a70ebd 0x1a743df88b51166 0xb1c54a841e84b3) (w 0x4401a80a704b2 0xd65f380c3008a 0xb7c15381ed19fd 0x2a52053c8a1106e))) (q (q (w 0x21c05381ed858e 0x5d41df84290c4e 0x272450440a7817e 0x21ec26489e1063e) (w 0x230c6e7876f113e 0xcd431983790172 0x189c45a88a1027a 0x29c54a82a3058e)) (q (w 0x2f9c01a8175077e 0x11400880bf0186 0x111404a839a806b 0x29e5fa8034812b) (w 0x98c4698d191121 0x232c68c88888173 0x2e423480c384c6 0x7ca1b8c2ff05fa))))) (q (q (q (q (w 0xecc3e583f5039a 0x1bd4677809712fa 0x170c381867f0912 0x222c2be822d182e) (w 0x18cc408888510fa 0xb7c3c58421066a 0x189c32d8087192a 0x2fc0ba84290556)) (q (w 0x222423888928797 0xdc413183cb1412 0xbb40228011014e 0xbcc11782ff05fa) (w 0xb1c01940a7806a 0xbfc17e8263198e 0xd4179822f014e 0x25941b78010806b))) (q (q (w 0xa1c0638b6c814f 0x95c0d688d7045e 0x25d438f873d022a 0x8b43b787730a6a) (w 0x1e2c09982ff1456 0xb7c04388951366 0xb415584291086 0x21e31989650022)) (q (w 0x5d40438471134d 0x1a745f388f51ba2 0x29c4b28011017e 0x166c45b4087808a) (w 0xd601a80a7010e 0x2cc2043ca470fd5 0x11a44d140a7843e 0x4564b58011018f)))) (q (q (q (w 0x27844ae4287806a 0x2e0c3f5436f947e 0x8bc1318b6d012e 0x23740d6817d06de) (w 0x1dbc3b983c50e7a 0x226c116813306fa 0x213c11282df137e 0xb419a8429089e)) (q (w 0x8964b585530022 0x26d411284711359 0x366c34e888d12d6 0xd45f388fb06d6) (w 0x8960088045050e 0xefc11281ed1179 0xd41438be702ea 0xd60228011017e))) (q (q (w 0x116118841319f5 0x357204ac095088d 0x18cc47c41ed82fa 0xd2112c0b50002) (w 0x132465e4231927a 0xdc61b587a6850f 0x32f44f483b902b9 0x179426486010fae)) (q (w 0x16fc52588e9009a 0xefc32d81550a96 0x1614116869d104e 0x17a42098b5a809b) (w 0x278439e87a3004e 0x180c3b787730eea 0xcf42aa833515f2 0x259c4bf894b11ee)))))) (q (q (q (q (w 0x209c1b88585009a 0x300a026c22d0d3a 0x1e3429186770cf2 0xc245b680970fce) (w 0x5540cf88c10652 0x1cf40e6840882bb 0x2be404b87730fba 0x23dc016855516da)) (q (w 0x1340ae896711b2 0x98c1b8865b045a 0x2c640998a64809b 0x2684214863d0842) (w 0x26e447c833508d2 0x1361b8804d12d2 0xde411381330065 0x1a94405877915f2))) (q (q (w 0x22e445085bf066a 0x1a74413804d1176 0x34ca026c3710cb6 0x104c19b415d8616) (w 0x1cf43d181ad0bd2 0x2cc43b9877502d6 0x57443f81331456 0x23ac40e802d0aaa)) (q (w 0x576116833511d2 0xb42aa85b709ad 0x1dcc4008a7f0e7a 0x16140ae83770466) (w 0x18920aec22d0a52 0x1494220844306da 0xb6a0b5c26316da 0x574460819f8c66)))) (q (q (q (w 0x5ac5218371045a 0x34fc144415d8c76 0x8c1de817d0852 0x13242db85370a72) (w 0x278451f8b810d4a 0x18cc10f83770ede 0x57447c88db066a 0x18ec0b583710cb6)) (q (w 0x180c0e58a7e8047 0x18cc57c83e30ede 0x22841138585066a 0x5ac011889f1176) (w 0x8e1b8804d0c76 0x24fc3c7854d02e1 0x2a41f6847512c2 0x1714192825b06ae))) (q (w 0x27d40c28b110bf2 0x2b443b9873d0ee2 0x1dbc51f83ff13c2 0x107c19a821f15f2) (w 0x1dbc51f8b810d4a 0x87c6ed833515f2 0x26c3710cb6 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,69826907906113),(4,128657491853459),(5,128657491853475),(6,1080981019430133872),(7,23576857594766550171230217),(8,8523358232),(10,9335047891933377831061),(12,11342758040),(15,1507454),(17,23021327189121581594062393857672738367878891798553),(19,732891937394506636878170759173),(20,102815948365981),(23,9740205143287027277828),(25,842265492248133660),(26,138553766961217),(28,38387674926352966432956457),(29,1582216129874555527191914881269764),(30,212522434562944746281378621978594027842483066687766532),(34,309521886228262379271869661201),(36,12617851043),(37,1040435979809603753),(38,313095338107863655303772906749834677264409),(42,16510361769),(43,314474553079800153035560886345),(44,95668115996806),(48,27038940060053916451888348754959870716608491257862),(50,16175128801),(51,11342643239),(52,105563317510208),(55,2576175539736601708340871392886832),(56,58337681405925716353327257),(57,16175079593),(62,117659959255191),(64,958536),(67,9298118383236686299260),(68,314470925933212748697324224541),(69,963886874127573017),(70,633901771609000822713975562294),(72,120960574496915),(74,8117526774612426465414),(82,9335083949320986697789),(83,2109531549120834355766469746491400),(85,1744480358463926014094042604896262),(90,69826572361793),(91,76775054668776904834203831),(92,7896165833078426927132),(93,609131183648982553635815882901),(94,963870386419851410),(96,1035927981732987047),(97,959369529799311388),(98,9445872500153832145069),(99,1135024762163634201),(101,8412706206637498335318),(102,55617081717386495095152791),(104,100615582802056),(106,6789163015433339699345),(107,105558955261977),(113,911198226375373359655529807920),(114,314471832996706020120185929764),(115,75566055071195379098968221),(116,8043699253277296402579),(118,986391685037916307),(121,2576175539736601690325920241811501),(123,121506639339669),(125,56825896815999337094086801),(128,125358553669749),(130,309521885785522502704942096409),(131,103366442328148),(132,732891938021731965830582026265),(133,626466879183182193674789658649),(134,107599010140682712871411717),(135,16980385961),(138,1135024762365378625),(142,140203505017030),(143,619035913036677177452637946002),(149,703177749821822150881258446868),(150,1008923970718212121),(155,7932928714643804045465),(159,29231214818158094249593038095229667756634238459910),(160,108203546837467422882455593),(161,869290396399902854),(164,96718677764131256136867865),(169,1008911880453062808),(170,4685981958109330333737),(172,139104999973021),(173,1052287421288860518264385323050),(176,124825206662251983023669283),(179,16980074680),(181,1108011416710242477),(182,8301994195008958562332),(184,540417582215828345356596821566431277760518),(186,8412683688642717597848),(188,139104731537592),(189,12953542840),(191,1139543208150614056),(196,108203030288100962167349295),(197,10846928735012546469922),(198,314474553079777614144152731689),(199,421969743103053211560917403290236396634116),(201,139104060186811),(206,100067035119783),(207,4685803633369535323647587417251888),(208,1139511319562035263),(213,589386175366227660190707159678207494660102),(216,12953542825),(220,828762948092846216),(221,1499305),(232,1153060607929000084),(233,279807698323495990643430916169),(234,128657491853384),(242,15503532185),(244,26296534919090384597655577),(245,114852565098911132782395437),(246,13208620927740382339173),(247,963862684133294105),(251,1153054011731836977),(252,1035930725477875740),(253,262470492037476332792252293159),(258,12617965737),(260,15101075609),(262,131403183644834),(263,279804977834492407918379769892),(267,1711493760871530556),(272,742796666782169733297973993489),(274,1080963974650568769),(279,1523770),(280,138552693219393),(282,21103969174293430239717146611526697022),(283,139101174309027),(284,1085464828586475654),(287,13134617770966043172905),(289,14020088511400132485149),(290,106115489800340),(291,9445818464105129156753),(292,869292046204256390),(293,628947895979266974345510305955),(294,881448370989410184924271812644),(295,8855234388183685071007),(296,72542633555360055442088102),(300,37222724768293779769115537302045917209),(313,33617392498403477727349631083911237336989552148528),(323,118211795796063),(324,11437260579666835849238),(327,93696104703966974746763283),(328,140751918342297),(329,2109625644049131916409294293352470),(330,12953297049),(332,855785096552431766),(334,619044377214654560520776073350),(335,77380587633862830148198610),(336,16040943845),(347,77378373745326065938858118),(350,1445781382856671292),(366,120960574455877),(367,123709354033309),(368,855787295844155546),(371,14794640053176776130566),(386,117109599527069),(392,1153060608666984621),(393,17114833080),(408,117112149868701),(412,38388006967746293205008432),(413,16980598910),(416,14093884494345543311407),(420,1582186424452580546205703156662278),(421,609131486839735705318500524178),(422,8634107671771648532690),(423,20920128611781457941936058892574116228815529639977),(424,869299743725060230),(426,1067479020399337635),(429,1148522920890466438),(430,8449532127048491180172),(431,9408668240540568248489),(432,9408663734191557648528),(433,14020088508100255383581),(434,619026846056096037842839535750),(435,96718234826099057001693225),(438,1130529415317070011),(439,68625756520436387248621447248060284983),(440,100059920670745),(441,869295895367360566),(449,140203907670230),(451,105015240040582),(456,1062952328209211555),(458,13208400242012188368963),(459,107599010140684363212816420),(460,13134604257418583777347),(461,108312768168070),(462,13355991186),(463,116009349562502),(465,139654151807095),(470,11953868503918762827780),(472,9076761955202013356184),(473,15302492357),(477,9076852048638124851350),(478,1753287),(479,1884359),(480,139100570362019),(482,6510933288656862583106005081890857),(483,869292046472691846),(486,125358687682585),(487,532372554352735999789439778950),(488,112710814679174),(489,15302615237),(491,8855401042257598406721),(492,842268248611397716),(493,120407396073606),(494,129203489095814),(496,128657491853447),(499,102815948316756),(503,15034138649),(504,100617126486182),(509,8523359633541422145688),(512,7822266265148738183252),(513,14295687325),(514,13208364209366676987945),(515,118211795386461),(518,1080981565829881881),(523,12396644407632368042000),(525,4685896365526550503462),(526,138546787393561),(527,126458199326745),(528,8855450582408825274396),(529,267897727131297793740453417331652345778334388377927684),(530,129661795582611912733138970),(531,16980385975),(537,137455464046739),(538,17181941953),(540,77078097780417056166264979),(549,1067470223769706644),(557,7261417110544757609586150143877161),(558,792315780876008606474164346905),(571,314473646385201228491623096361),(572,124826092304153396034289690),(574,1108007019066613958),(576,940942028867007175288410308644),(579,9445881521099398504607),(581,15237582615369187237914),(590,684615867199627288),(598,16980049978),(609,1135030266232471708),(611,140203907670182),(618,9445881518899032973502),(620,14757962764753532796958),(621,1157541660923494484),(626,1008928926708973726),(627,1144037465621479582),(631,943348697831747054072993980513),(632,141295700901984),(634,141295700672576),(641,9445881507354093740192),(642,77380476858800799039946796),(643,74357571995958167096451285),(651,13134568226422339960868),(654,76775276056727387314471060),(655,1062978170289602773),(657,125908377247917),(661,12953469101),(663,886400735498763035597200678959),(664,13208400238713586335751),(671,69824693149720),(672,9335047913369357680668),(674,13134568225872584286281),(684,6490796975321102387219734292832281),(686,959355791273533464),(687,107598678090285486655184964),(689,37726371512884956802973384372658518878577282498566),(701,14020088509751536091181),(710,115457101795695841518247991),(711,77380661308241985999913112),(717,1761449),(719,15385147574505182167100),(727,963886880704618580),(730,1974465),(739,96718677547956825762406441),(741,13503584176538450182190),(742,68626385327125466295738794820462116919),(744,139101174382740),(745,1080995317913796782),(746,1144046262788374702),(747,12752183446),(750,2089185),(751,963853889651154968),(752,1144042962843959422),(757,141303419363557),(760,14020088511401206521916),(762,135254360342663),(764,93695551328666912121233430),(767,1711436585126035516),(817,11611119763),(834,9076653869361651851427),(835,37783433377474536360345636),(837,1053968221517553861),(839,16980386007),(852,954866487444840532),(853,139653010940059),(855,9482775007046586220722),(857,9482774990003283419286),(863,1053965472738410592),(864,74355948497810652570968233),(867,9372085532107076313286),(876,15302287460),(882,619044376698132220607976628358),(883,9445602264932320223377),(884,14499438098204019703812),(885,14647012050793696116740),(886,106179065807071620372715647736749119029252),(888,14610172612439680614406),(890,120960709206164),(891,1053962173935091798),(892,3547421),(893,1004422574141300882),(896,96717644530287048760156189),(899,14351918195407746891782),(901,7932955736791659724953),(902,118209782374553),(903,1126035161202704531),(904,15089787958356128956422),(906,76776124651994072762384510),(907,126035018231867610875183154),(910,2097305),(912,9445872508950931800237),(914,3416349),(915,869295345141883030),(917,128658230165717),(918,12282175636),(919,115154685855335948302827570),(920,1148555909394112725),(921,3252519),(926,3449129),(927,97020097332607142351749161),(928,1148553160681996466),(929,3547433),(930,3186987),(931,3219755),(932,1153060609606779073),(934,3416365),(935,2535558722512516134796365530431500),(936,309521885785355860172880551948),(937,3547437),(938,14020088509751603241019),(939,631423777423040927482622025906),(941,3449143),(944,3547447),(945,3383611),(948,3547451),(950,609131486950470221755332346008),(956,3547457),(957,3219781),(959,14499618272979467206722),(960,3252549),(961,38387305919409498479984711),(964,17114603689),(965,131956697014313),(966,9224227824150619988131),(967,14610298737421724516418),(968,96716463925155532466659369),(969,3481959),(976,3449173),(977,3481969),(978,10872832072),(979,105565330546713),(984,3514721),(987,126035128867289459990167588),(988,3449189),(989,1607853793696514108),(991,139652339515511),(993,1144019870683160640),(994,139648849559678),(996,9297996777242667491372),(997,89070912028700),(998,93695551328668561455898665),(1006,126454710026342),(1007,117658617004118),(1010,105563989098560),(1012,89070643593240),(1013,138549337931900),(1014,123156175143008),(1015,116559105376340),(1016,1630392),(1024,17247936584),(1025,1053962173263904832),(1037,1053962173800874068),(1040,38388006967746293205008420),(1041,837762447812599869),(1043,139653413257335),(1044,8154447272264659714182),(1045,2535603292889062664220725840674864),(1047,999917328870326406),(1048,1144017671794401406),(1049,141304357847136),(1055,954866486438207572),(1073,1144052858179518583),(1094,1144052856032034935),(1108,732891031327367254858969456648),(1111,129207985799341),(1127,140204578537635),(1139,111527760786504077349240902),(1142,76473192162267170082062360),(1152,17181450409),(1154,17181761705),(1155,75566940483363176556175494),(1159,16980517047),(1161,732891031327407791653662302216),(1165,16980558065),(1178,16980517095),(1179,139652338999368),(1180,837764099160416317),(1182,1876180),(1184,16576725078),(1186,756688304644497463),(1188,83569393967128),(1190,144294678971646624732147990875790345551876),(1192,111225344823623436009480237),(1196,139102651064477),(1208,38386973832963681618952221),(1212,12349243453),(1218,96718677692073663508447261),(1219,117112149835929),(1250,14020097521899197530172),(1251,2015401),(1253,106115221569709),(1254,1876077),(1255,1153060609606910145),(1257,2150158270771006118228631549427716),(1258,864796144299327633),(1259,16980517093),(1260,93697322468302865973043250),(1261,140754468954238),(1263,13134644787066249257001),(1264,3383607),(1265,2629943),(1267,97867676278827),(1268,3383655),(1269,117659287691308),(1270,17181884585),(1271,9445602264933595480233),(1272,117110337847449),(1273,14295687321),(1274,3416445),(1275,3121473),(1276,314470925933212749247818432553),(1278,14056711752231344865312),(1280,16175112365),(1281,2097407),(1282,17181884609),(1283,32702415028987189600061777988242621852080230498310),(1284,117110606282909),(1287,17181884569),(1289,3121467),(1290,117658213949468),(1291,39881505357633039453359989452458885161),(1292,108203177889075699699343401),(1293,1126035161471426738),(1296,103366442238024),(1297,2015385),(1298,2535588435189964634488698168541216),(1299,1761464),(1300,17181761720),(1301,96718234826097956214775833),(1302,100065961246871),(1303,14161477780),(1304,16980074679),(1306,11437553315291949621270),(1309,96717644530288697490612249),(1310,117654254321689),(1311,3383679),(1312,120960574750868),(1313,2097383),(1315,117110606332051),(1317,314473646385435442063478226985),(1318,3121521),(1319,12617801876),(1321,1144046262251462854),(1322,609131183648982553635815882898),(1323,1108003720128938134),(1324,15772459181),(1325,954825249919762513),(1327,17181958328),(1328,14295695507),(1329,1153061709319864508),(1331,1499284),(1332,17181376691),(1335,500914421643819640010762882085025894088710),(1336,115457101795695840444506167),(1337,3137917),(1338,774658722688802857),(1339,12617973923),(1340,17181630648),(1341,2097321),(1342,2097335),(1345,1157541660923265108),(1346,9445872497403911159852),(1347,954858789118541908),(1348,16980123832),(1349,16980385976),(1351,89070240538711),(1352,106115489800339),(1354,1892536),(1355,1148539965200285846),(1357,120960977641620),(1360,3416421),(1362,34155881083312061513310249),(1365,9076626847213192241302),(1366,117659958779958),(1367,3023145),(1370,792301272401087145672706490400),(1371,117109935120537),(1372,10957874945921974403120),(1373,139100570402989),(1375,16980418733),(1380,2089213),(1383,123159530209376),(1385,9335106465120168362038),(1386,9371810715761507786807),(1387,9445881521098324631742),(1388,1139545959749345443),(1389,9298167914030587977789),(1390,9297996750854388424749),(1391,1148557009979408572),(1392,1126004372998037658),(1393,111225344855152482161369129),(1396,139646433140761),(1397,309520072064607568948468514848),(1399,94905362591999278646181930),(1400,111225344855152483302244369),(1401,111225344855152483302383633),(1402,963886875000078361),(1404,96718751334932021089067056),(1405,1031445275242807501),(1407,1139548159779446972),(1408,20771662175345689708212642910390583321),(1409,10883930309550351187974),(1414,309520072654903379307241332784),(1415,309520072839370820044336848941),(1416,93695551328666912121307177),(1418,8707786544080424902813),(1419,16980418765),(1421,257522660409556646080314417160),(1422,968389381894627481),(1423,1711436585059000380),(1424,12483289211),(1425,96716463925155532466528281),(1426,117659757854806),(1427,2109531549725297279084583215955976),(1429,93696436957031684236566569),(1431,1761433),(1432,2109531549120834369277268628602888),(1433,12617924665),(1434,8523251547150365376681),(1436,959370087072415901),(1437,14020088513050473963580),(1438,13208440776058035019846),(1439,108203546837467422882717769),(1440,140753998684309),(1441,139646433239065),(1442,139648178307169),(1443,12953551026),(1444,17613609697087759711067297850243203076),(1445,66497819940297229112336524),(1446,93694961032856553415655449),(1447,1126035161202991282),(1448,2535588436701712380475322606780464),(1449,9298005791045502312572),(1451,8486371569796391895126),(1453,421969742677092898114105378711087295365124),(1454,215421214094099937019488895001),(1457,117111143202964),(1459,117111143235732),(1461,287236245069096510587331256361),(1462,12550774932),(1463,1764730586463366491866564160389145),(1464,106115489931412),(1465,114852565098911131708653597),(1466,14020088509750864994333),(1467,14429790361),(1468,12617851028),(1471,11611119769),(1476,111225344855152483302449200),(1477,1080989263283986477),(1479,207996898847158477818741964804),(1482,12349284499),(1483,1108003719927611487),(1485,1008907482473635936),(1486,15033852000),(1488,17181630657),(1489,141304223498304),(1490,116554742792217),(1493,117110606332057),(1494,111225344864159682825420845),(1495,15973802150),(1498,2097345),(1500,2097403),(1501,8264843975289668870229),(1502,137455463973027),(1504,1253502),(1507,11437553315291882373142),(1508,123157919563830),(1509,15033081881),(1510,103366442328211),(1515,864753257909059625),(1517,13135108664975163940900),(1518,140202431144114),(1519,732894658104826098746225098777),(1520,2576128492272046993798200480104454),(1522,14093884496544566927422),(1523,183),(1526,314470925933212749247818432560),(1528,9372054006909886062790),(1529,1540279),(1530,1499197),(1531,14093884491596093177915),(1532,954852741670437013),(1533,8412679162495584509989),(1534,38386973832960382815510553),(1535,864726315578892297),(1538,1008892082800304153),(1539,881448370804924729788666847273),(1540,14093884482798926438459),(1543,140742320717878),(1544,1153060609606779037),(1545,96718751334931471333040153),(1547,2576168112700828914875934930616368),(1548,109413689270439),(1549,12953551031),(1551,111225861386506195044180016),(1552,14093884496544566927454),(1554,111225344855148633400934441),(1556,1053962173263708200),(1559,16175079639),(1560,65305546110558776927524043133746167844),(1564,96718751334931471333171241),(1565,89070979162136),(1566,96717644530288698228932637),(1567,107598678076773038303813667),(1568,65139919988403118505392991128179048454),(1569,864785694038827049),(1570,32704556099276242982012515796421293645621310595097),(1571,96717644530288698296041497),(1572,14020088501504527933500),(1573,14462814868371346866222),(1575,89464347826477860678557704),(1576,732891939054749633958316810245),(1579,732891937394538163725098360867),(1583,954861537763459221),(1584,11806208974137992618001),(1587,11843318662559813140528),(1588,125358621474964),(1591,96717644530287598515912729),(1592,792310943992116007042155880473),(1594,107598678076774687773073476),(1596,1711436583582261277),(1598,89070979162196),(1599,107598678072269438676475945),(1600,12550856861),(1603,309519165702428369790238531609),(1604,38387564200828335626313769),(1605,17114341560),(1606,864791187838803993),(1609,2535603292889062637183731960750121),(1610,842273189500649500),(1611,1040440377788924066),(1612,107599010100150317097525289),(1613,2535603292889062664220725840838716),(1614,309521885896220999688657412137),(1616,2576175539736601717350269737992240),(1617,2576168112700828914875934930878544),(1618,869298644414054428),(1619,107598678076772488548032553),(1621,9335079445721561866444),(1622,2941239),(1623,819743653069250706),(1625,12550865069),(1626,16510755041),(1628,9224227824150619857043),(1629,12550774953),(1630,122060220833990),(1631,38388006967746293205270566),(1633,1466422),(1637,1135009372893569078),(1639,13221912710),(1641,89464679944441726964629529),(1643,89765140462371964467937312),(1644,75566940505900969258008722),(1647,111225344864155832655675433),(1649,95119098486932),(1650,115758226189219106992234521),(1651,96718677547956825762431021),(1652,14093884494345342271579),(1655,120960709206212),(1656,14020088509750462349341),(1660,74356870952116174965637269),(1661,309521886228262383120697229360),(1662,117111143202969),(1664,120960574963869),(1665,2089153),(1668,2576145827663652890332513010057222),(1669,111225861386506744732852297),(1673,14020088509751603519580),(1675,1139534415213011092),(1677,140204242903224),(1680,766334582261248481629097131633106130795264012695864999942),(1681,138002401026172),(1682,7859182271293958594710),(1683,16174817464),(1684,17114603673),(1685,17114734761),(1686,17114734776),(1688,1148541614467629206),(1689,123709353853085),(1690,123709353730205),(1692,17114775777),(1696,2089201),(1699,76775054655265005635027096),(1702,14056991003448674394150),(1703,1008922870401277977),(1706,2097278),(1707,1157541659983642688),(1708,141294761148480),(1709,141295700803648),(1710,13208440776058035019814),(1712,13134644792563942072356),(1713,8412399913481976782872),(1714,2023550),(1715,990909030104055942),(1716,14093884491596093153335),(1717,1157541660788949056),(1718,1157542759495286848),(1722,7822284272946888998961),(1723,1157557054086283376),(1728,139100973129882),(1733,14020376762668884590700),(1735,101163458895933),(1737,13614260143429065211996),(1738,40877493286893091262608111814178545712),(1740,13245271212161739063344),(1742,12349317267),(1743,7084252354570109820987),(1744,2015289),(1745,2089017),(1747,7822284278442500759577),(1748,14056991003448674074683),(1749,13245334264205453803579),(1750,9445881518900173562039),(1751,12617973907),(1752,9445872513899741094076),(1753,139652339056665),(1755,9445872513899740758189),(1756,125358621474969),(1757,16577274004),(1759,75566534542408513138040986),(1760,11946631316),(1761,1144003376062832766),(1762,130870057148278909912268836),(1765,17114341529),(1767,21104030026469165131906984044103401497),(1769,14295720093),(1771,8080529691580627828893),(1773,117659958427673),(1775,17181450393),(1777,103366643875988),(1778,1157550457016418404),(1779,1157525168248848438),(1781,1711436585864364092),(1782,1153060609606656188),(1783,140204712763580),(1787,123159664984104),(1791,14093884498192760496190),(1800,8377244297794979301006971771871333)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2465584 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x134465846911a5 0x5760f788aa809b 0x30bc1d18a01009a 0x8e34e802300ca) (w 0x2e42148c2f0841 0x21f205cc15508d2 0x5ae31d816b1a66 0x5ac0fc80b90065)) (q (w 0xbfc1768c950186 0x445f3802305fa 0x38a011c231006a 0x285a019c1ad02fa) (w 0x614234841b050e 0xefc1b888f912d2 0x30bc500804c8173 0x2e2026c69d104e))) (q (q (w 0x2e61b882f3031a 0x28c1a7894114ad 0x1dbc4f08a35169a 0x26e412b822d15f2) (w 0x209c02680b911ee 0xbcc197869d077e 0x1554019404d86e2 0xce116863b005a)) (q (w 0x1e8c019819f11d1 0xddc3b987750e7a 0x173205cc371045a 0x34d444c40c38c66) (w 0x1dbc2e38c1311b6 0x19405c88f90186 0xcbc32d804d0c76 0x5b2026c37105e6)))) (q (q (q (w 0x89c3bc889f1826 0xcbc5f28bed1016 0x38e3b78b228173 0x2d3416f89e110f6) (w 0x30bc65a88b30c36 0x34d444f416b84ae 0x2be4609822710f6 0x22e431d80c30ede)) (q (w 0x22840b588bb0172 0xbcc197865b009a 0x8c1178be706e2 0x8e11880350022) (w 0x27d414586031389 0x2f9440588050ec2 0x107c32d8ddb066a 0x10344b4404d8c5a))) (q (q (w 0x14842b8804d0173 0x195454a8d8f144e 0x6403982c702fa 0xdac0dd87a7017e) (w 0x13631e8a568033 0xd400880190045 0x15242a588aa8033 0xdb427d85068047)) (q (w 0x1ce21486250cee 0x258a0b5c6790d15 0x1f344cf412d825a 0x1dbc26789e111e2) (w 0xcbc0968c471b9e 0x63634e87bf05e6 0x290c29b85eb0dc5 0x19e4395419f8c76))))) (q (q (q (q (w 0x18f413186250cee 0x1b920ddc3ef0852 0x32f405b847b0906 0x2de31f84290bea) (w 0xef412c819f0319 0xdc4179869d06d6 0x30c3b78c38831b 0xcbc47988b511aa)) (q (w 0x72e23888e8833f 0x67c623876f0186 0xefc52186e31402 0xdc40c6863d1a8e) (w 0x8bc19782f317ce 0x2fc34e836b0376 0x8c432d80350022 0x25c3f6418d8032))) (q (q (w 0x6342cd83ee8377 0x218a00cc0110032 0x2d400089bf185e 0x1e8c019418d8d3a) (w 0x26ec3b987750e7a 0xcbc5fa89f906ee 0x25aa0f7c22d0556 0xdb45a740c7818e)) (q (w 0x12bc691862483f3 0x9a4063842903f2 0x32d44df81ef045e 0x25ac01a80110c7e) (w 0x7be00c818d132e 0x38a039c26300e5 0xb7c117889b06de 0x5544dd8a4300e6)))) (q (q (q (w 0x10a431e8c2f137e 0x223447d8335018e 0x1a7445e82ab03de 0x265c42780350022) (w 0x45201ac019031a 0xd601a859b0032 0x6401a841d1359 0x5cc05340198022)) (q (w 0x1ce33b8624806b 0x29e19a81a11bb5 0xcd40d0830d0119 0x20bc21488ee811b) (w 0x1b4c36886ab044a 0x3604046881f145a 0xcd4194869d0342 0xcbc11780bf014e))) (q (q (w 0x351a046c0110032 0x11a44af40a7877e 0x28c43df8001131a 0x2bfc1f740e38d3a) (w 0x38e071866f061a 0x1e8c0d6817d04e5 0xddc3b987750e7a 0x22a08ac02d045a)) (q (w 0x6361eb808b8002 0x1a740c683a30115 0xf5c00089948117 0x87c66b88a8831b) (w 0x24dc000895e8343 0x22c1f741ef8d3a 0x31437b408b83de 0x2fec335866d0642)))))) (q (q (q (q (q (w 0x107c4a08b27022a 0x55409982f1045a 0x11a447888911342 0xb421383710da6) (w 0x187c16f40c58f16 0x278451a411582b2 0x228460980a90ede 0x22420acc8b310f6)) (q (w 0x1f3447841ef88d2 0x1dbc234841f13c2 0x31403281ef1826 0x454213837102b2) (w 0xc8439040658116 0x19603283ee818b 0x45447481e91111 0x33946044159884e))) (q (q (w 0x7a6116815912c6 0x12c40ac80c514e9 0xc8c59c40c58da2 0x23a444482b304c2) (w 0x3144b18bfd12e2 0x258415581e912d2 0x8bc04580651156 0x23400c801101c6)) (q (w 0x129c2ca881a80cb 0x42c34b8ded0d2a 0xc341f786d315fe 0x2bfc6fb408b8cde) (w 0x4458866f061a 0x22e04588b30c62 0x294c05289f91325 0x2961de869d031a)))) (q (q (q (w 0x8b40998089083d 0x25a2044c40d03de 0x224474896702aa 0x29421381150d8e) (w 0xaac08583bd0d3a 0xd32044c3ef13ae 0x29630f866b0cda 0x22c117808902b9)) (q (w 0x19600c801100ca 0x2264af80b512d1 0x31446278c1f1691 0x1e8c51a8aef05ae) (w 0xf144f087630e7a 0x2be43b787730eea 0x199423b822d005a 0x1a6a045c2570556))) (q (q (w 0x12c4222827707ea 0x3162148d171956 0x38e032868f0031 0x265208ac0b51a9d) (w 0x226044811508de 0x19bc13f8ad9120d 0x10a42fa8263061a 0x2220acc63d022b)) (q (w 0x2f2208ac63d022a 0xbc446a808b0642 0x269c4a18893078a 0x1dcc39e81ad0036) (w 0x8b40168c0506fa 0x22e4ac84710556 0x22e04584711355 0x2f9c474863306dd))))) (q (q (q (q (w 0x258c4448c3d0ede 0x10a44ac85f50116 0x1e2c155863d0112 0x640718115045e) (w 0x22e0088065011a 0x4319890f11d1 0xbbc0d0411592be 0x4542378d4e82bb)) (q (w 0x38c04580190022 0x24d415980a6822b 0x2fc34e811514f2 0x22c36880650022) (w 0x2045c0e30032 0xacc45888a10c66 0x18f40bc86d3018a 0x22ec319817e814f))) (q (q (w 0x22d2000c0b50002 0x19405388ab08e2 0x22e04580110032 0x264c4ca815511dd) (w 0x30bc521810b0566 0x22431e86d302f2 0x4400c80650116 0x226045801913ae)) (q (w 0x12c413b80a50d2d 0x18f436981791a2e 0xacc3f880b6814b 0x23a401988f8814f) (w 0x1dd4061873d0f46 0x24e4623876f0ee6 0x351c1df8abf033e 0x5641178665014e)))) (q (q (q (w 0x2fc34e8959014a 0x246c00882ab011a 0x18f404580190112 0xdbc3b7403380ca) (w 0xdc44508b230c66 0x564053887b045e 0x234008869d12b2 0x22c43478429102e)) (q (w 0x19400c80330002 0x2f3402487ee8003 0xfba019c2c70646 0x4400c8001021e) (w 0x600082c7144e 0x8d2008c02d02b9 0x196c59d40198a86 0x22611388ba80cb))) (q (q (w 0x18fc1308bcd14a9 0x984158870a8117 0x29629f886a811b 0x1a52053c49d10ed) (w 0x2b7205ac66f061a 0x3a2062c7c905fa 0x36fa071cb4b0082 0x124421240e98cee)) (q (w 0xb1c00f410b8cbe 0x375c65c8cd8821f 0x11a43d241158cea 0x5666b2862482ab) (w 0x31c20aec4850df5 0x37143de41798556 0x5fe2a389df02e6 0x6362a881730351))))))) (q (q (q (q (q (q (w 0x67e1f080090539 0x13546f686950aca 0x25aa0d0c6bb0d2e 0xcac47d41e9954a) (w 0x896191869883f3 0x27b2118c9fd0d01 0xabc13e42339aca 0x63c603423584c2)) (q (w 0x2f2a0c7c551047e 0x15f451242598bba 0xa343078b3a84d3 0x1dbc3b889e113ea) (w 0xa1e4fb85fe84e7 0x966000825915d1 0x1012126c60d0499 0x18c07f428d995a))) (q (q (w 0xd5429341038206 0xbfc1798880853b 0x39e27180e68563 0xb6e0fa803f00b1) (w 0x41a192cdd31161 0x964197c30b058e 0xcde3668d54866b 0x1b34329433d916a)) (q (w 0xa2a1a6c69d1aca 0x1dbc4f0834f80ce 0x2c3c11385fd06ee 0x95c1958d2b1356) (w 0x2fc3c489ad11aa 0xd5c6f38d5486af 0x1a7419a822f018a 0x31469c88b4818b)))) (q (q (q (w 0xc92062c69d1aca 0xc96195822f065e 0x95c2c28deb069d 0xcbc695822f132a) (w 0x9f219ac0bf1162 0xb1c5138d9d164a 0x333c312434f813e 0x1124255868b0ce2)) (q (w 0x205c45984290dea 0x27c34e8d65069e 0x122431380ca869f 0x22da065c5ff0d02) (w 0x32c2c48b8b1a56 0x95c3308b4d069e 0xcd404f8dd3045e 0x1dbc3b889e113ea))) (q (q (w 0xc9409e82fd06f2 0x235a065c41d04b2 0x27d459d8b4d069e 0x1dc412b866113c2) (w 0xde411788db0ede 0x227c1978d2b1046 0xc9406588d111ba 0x316062813d04b2)) (q (w 0x27c1638cc304f9 0x31412c88ef1142 0x12f401988b0818b 0x31433486c51822) (w 0x15242f4403384b2 0x64463e40c58822 0x9841af8a6704a2 0x9641b582bb1a5a))))) (q (q (q (q (w 0x100c45840cb8066 0xce01980cb04b2 0x32e33a82630c49 0xb1c1a68a2707dd) (w 0x1614143845c84a3 0xaee23888ca850f 0x1a7445d86cb1aa9 0x17fc24d833c864b)) (q (w 0x16142ac877113ea 0x227c17d869d064a 0xce019825110f6 0x9440198ac91179) (w 0x1ae03581508067 0x54617d849b050d 0xcac5ba89f71309 0x2db43c68906864b))) (q (q (w 0x8bc33a830904c6 0x2a0a19ac3290656 0x35944af865308e2 0x15f44c8433d84b2) (w 0x1a74163833c86af 0x2c8a19ec2591162 0x1e921afcb4d13c6 0x2d3a1d1c7ed08e2)) (q (w 0x98c33a869d1aca 0x94423388b28773 0xcf41dc85dd116a 0x15d40fd43b984a2) (w 0x90c2ff828b0b06 0x290c1df41fb8936 0x7ea121c6cd0b1e 0xb5416b81fb81be)))) (q (q (q (w 0x27843b189f510f6 0xde43b78771069e 0x22ec12188b5027a 0xcc0ec80bf1a82) (w 0x198417988a7115a 0x95c19e844f117a 0x8bc12888a10656 0xb7c45a42438772)) (q (w 0x2c8c1bc887b027a 0x22ec59d87ff0ef2 0xcac12188b71a82 0x8bc33082f31142) (w 0x10a412888bd0772 0xd7a121cbe7067a 0xcac12188b304ae 0x9441dc822f1142))) (q (q (w 0x1dbc62388b502da 0x95c1958b4d13c2 0xbcc19e80331142 0x22cc45e83b9045e) (w 0x22d20b6c2510486 0x22cc159834d08ce 0x5b60b682510486 0x1a5c2cc84a91851)) (q (w 0x1b143348def0d2a 0x5b412888b10642 0x32a019c2590066 0x46403540cb8c86) (w 0x10a454b850309fe 0x84c02c406b89be 0x2b5c35c89d50246 0x32c03585070ce2)))))) (q (q (q (q (q (w 0x2a5c32185f505be 0x222035c4df0852 0x2a8428d4089843e 0x4140bc860d0ee2) (w 0x32e31381730b12 0x892121c32b0f99 0x162424042258cd2 0xb7e2a98c9884a3)) (q (w 0x1a5a0c6c2230319 0x11c448e433d8cde 0x2e8c5dc8afe869f 0x266412c887886bf) (w 0xbec1bf43b98002 0x12a447643cb8272 0xb5c08986a687af 0x5f44f341138686))) (q (q (w 0x1da43b0828b05aa 0x1e043cd434384ae 0x161418085fe87c7 0xff66b2865087db) (w 0x18741ffc2c913e1 0x2494230891c8807 0x102616486550c7a 0x102449184031445)) (q (w 0x100c06b885e8807 0x1b4c0e84409924a 0x100c1a7885e83a3 0x238a206c927069f) (w 0x19dc0b5441397ce 0x106650d868a82d7 0xb9220dc30b1105 0x30bc204442180ee)))) (q (q (q (w 0x11c442f4425925a 0x109621289270806 0x217a213c4691249 0x2472228c4030f4e) (w 0x15340844425884a 0x115620180688213 0x11762d585971005 0xd7a23ac6650b19)) (q (w 0x13a40e88a8b04ee 0x180447341d1881a 0xd7e2df8ca10bca 0x60e2e081830a65) (w 0x162c0f183eb0a2d 0xe6c1cf844487d7 0xf861f0800b0012 0x3260648075195d))) (q (q (w 0x25a2206c66915bd 0x289c6b6447788ca 0x377c36f8d5908ee 0x1bb2240c2cf06d6) (w 0xb5c57780d901b6 0x126c1f644918cca 0x10c40578458892f 0x19940e1815a815f)) (q (w 0x10c6320874082b7 0x189c2be854f0a25 0x2a840b98250893b 0xa741cf425193ea) (w 0x368c01944a1885a 0x3592255c8730947 0x284c34044bb8002 0x29dc3ee44bf85ae))))) (q (q (q (q (w 0x264c12c887289a7 0x259a26ac09f0132 0x110425044d788d6 0xd4c12444a18856) (w 0x26a21a9c38f0716 0x291c26944d789ae 0x13fe06c82d689c7 0x140e231846d16ad)) (q (w 0x134e4398a9109a5 0x134c27185031325 0x88c013818e89a7 0x289c4cf418f8552) (w 0x113c20f887289c7 0x37fa104c20909c6 0x8244d4849714e6 0x24445f388f7067e))) (q (q (w 0x26ec18b88970606 0x134c18a88d90632 0x8262718d271372 0xb0c1048c8b1379) (w 0x7ae17b81ea8413 0x2b8a227c66514e1 0x123433f44d38b0a 0x34a426b448d8cbe)) (q (w 0x44de825910e6 0x135e4c982091256 0x24ac0008ac91379 0xcdc4de44e38412) (w 0xcde104892b0002 0x225c24484d50de9 0x35044dc8151050e 0x26a409e8b5d133e)))) (q (q (q (w 0xbcc26b821f066e 0x12ac48884e31376 0x21cc1538001137a 0x2f9c47b82091256) (w 0xc1433187dc82a3 0x7ec44b428789ae 0xb5c6a089b9050e 0x27843b189f505aa)) (q (w 0x252c623876f0ee2 0xbcc195825712fe 0x244427189bb0cc2 0x21cc1538001137a) (w 0x2f9c47b82091256 0x1aa0a8c15111b2 0x5444d4841f0d9a 0x44de8be710e6))) (q (q (w 0x288c104892b09ae 0x1ae104892b0976 0x19d425d8263169d 0x8244958001137a) (w 0x288c439841f00d6 0x1ae104892b0976 0x264c12c8a2310e5 0x82449584bb00d6)) (q (w 0x5461168c6e80d7 0x7ee27984f71449 0x1472104c31d1b6d 0x19840f542878852) (w 0x9bc0ae82e483d7 0x9c40ae426f800e 0x9bc10682e305c2 0x83633a86bb0d7a)))))))) (q (q (q (q (q (q (q (w 0x75a137c0b910e9 0x8469841d78016 0x283c4074271804a 0x28a403542d788d2) (w 0xb8e29483be85c3 0x1aa18ec5cf00d5 0x14f403543378a6e 0x107e29c806a877f)) (q (w 0x1aa255c5290ba5 0x191c03544bb8c76 0x135e320806a89ab 0x1aa0cbc19700d5) (w 0x664035419b8336 0x138e521806a8333 0x1aa08ec11d00d5 0x2ebc03544f3992e))) (q (q (w 0x140e54a806a89ef 0x1aa243c48700d5 0x2414035450797e2 0x7960f2806a8a33) (w 0x1aa060c5290181 0xfec03543838706 0x1476529806a87f7 0x1aa143c529050d)) (q (w 0x12c0354527966a 0x30e061806a8097 0x1aa263c4c700d5 0x359416b406b8862) (w 0x1f1413887df0d9a 0x1400187e50002 0x9c600280030f4a 0x9c613886e11769)))) (q (q (q (w 0x144027846b150d 0xc13887ed008e 0x1400187a5000a 0x119402687de808f) (w 0x9c43f680250042 0x8602380050006 0x1e92012c2c305c1 0xe00280030042)) (q (w 0xcf2002c34b08b1 0xd341d14021861a 0x11e00087c50566 0x359400281550fbd) (w 0xe741cf80bf0002 0x141a023c0470006 0xd5c4ca404d8dbe 0x14617a8490809f))) (q (q (w 0x1620aac263168d 0xc1b240598006 0x8e6001823884e3 0xe1a16bc00306b5) (w 0xc1a842f58006 0xd2e00183d0867b 0xe7a1a6c0031051 0xc1ee43518006)) (q (w 0xd6e00183da86af 0xf1a1b2c0030735 0xc15b43878006 0xe6e00183ce856f) (w 0x9221cfc0031acd 0xc48342498006 0x50e00181428747 0x2521b7c00306dd))))) (q (q (q (q (w 0xc19a40958006 0xb6e00182da866b 0xd4a1e3c0030941 0x120443a40038006) (w 0x10a426a862486a7 0x734014811e879f 0x288c67c4007800e 0x18f421480b7050e)) (q (w 0x377c23b8d58816f 0x18fc47c80a910ea 0x289c4d0836b00aa 0xcc4e04055859a) (w 0xb4449688750002 0xa1e0d182a3059a 0x2c402c42d1944e 0xa66058829887a3))) (q (q (w 0xf6e16583850492 0x7760ef81dd0bc9 0x36b20efc33d0719 0x9ac312438d8c8a) (w 0x10c652387ec87bb 0x26b223bc31d0d71 0x128a248c2c31512 0x13c450144a18346)) (q (w 0x12444938001135e 0x99c3ab84488923 0x32f40028cf909c2 0x1aba251c4290c72) (w 0x32f42518a7d04c2 0xfbc31c842905c6 0x59420c43ef817e 0xefc27986ad0a4a)))) (q (q (q (w 0x47631c8337023a 0x5965ee806b0d15 0x106621482750a4a 0x2e745ee806b0d7d) (w 0x10a420c8449075e 0x140c5f3811d077a 0x249c25083ef09c6 0xb8c05b406b9a06)) (q (w 0x449382c30a06 0x1ae035812d135e 0x1a05bc001135d 0x140a08ec4bb1436) (w 0x20cc27143ef858e 0x9cc628894c8833 0x33c458f85f106c6 0x1dc43b989f50e7a))) (q (q (w 0x301419a82ff06f2 0x25dc0ab83051126 0x1244313883d1286 0x8b42a88001135e) (w 0x55c0dd8b6c82af 0x189c1168b0d045e 0x55e248857d124e 0x1841f483e50e9d)) (q (w 0xdfc2e38a2b0bd2 0x9443b8873b0fb2 0x55c46a8adb02e6 0x10642a8857d045a) (w 0x249c4798001135e 0x140c15182c30566 0x20f425d83ef116a 0x1ac4d384910cfa)))))) (q (q (q (q (q (w 0x2dac0ab88d4866b 0x124449382ab0c4e 0x55c5f388f282af 0x249c25088b50c72) (w 0x1ac4d383351a06 0x29f40ba812c82af 0x2fc0ab883305c6 0x195a096c33500d6)) (q (w 0x449382c31ab2 0x10c20abc12d135e 0x45c58141758092 0x2f9423a8c210316) (w 0x5bc4f48a3f1aba 0x235411482190fe6 0xce44e28687045e 0x5d41768303062a))) (q (q (w 0x189c41e8977116a 0x249c161862f0cb6 0x16fc248857d0002 0x9ec53b81ba82eb) (w 0xe446a8b9d062a 0x249c161815702ea 0x189c09689af0002 0xcd4248806b134e)) (q (w 0x1ae31f83b08073 0xe601c8bcb131d 0x8bc096c30302a9 0x5d61548b2a82af) (w 0x2da0ddcb9d04f1 0x305a05bcd591066 0x152c2c282230b7e 0x362c5dd43358cb6)))) (q (q (q (w 0xec6152836686c7 0xe443782c91735 0xbb41b185fe8833 0x263a1b1c4910c52) (w 0x1eec2a2443193e2 0x12444d3857d12c6 0x127c176893d131e 0x263c24880991126)) (q (w 0x994164827d013a 0x128e01c886f0832 0xb2425180b70cad 0xb82251c03910de) (w 0xe443782c9016e 0x2645dd843a816f 0x144c308827d0106 0xd8c3fc87a10f72))) (q (q (w 0xb242be83a50a9e 0x21bc4b1841904ca 0x18a425180b70072 0x10c421b8acf0922) (w 0x21bc164841904ca 0xb245d540b78072 0xb2405b81ba86c7 0x2ada01cc03910de)) (q (w 0x52c06a40b784c6 0xeb41f1841681ab 0xac378414b87ca 0x3fa015c171035a) (w 0x27ba07fc10304e2 0x1272081c23d062a 0x5c61d2843b0c22 0x50c0ca80cd0e4d))))) (q (q (q (q (w 0x6ee550824c819b 0x30a126c33f0685 0xd0e47180c3867e 0x37b434b85990e29) (w 0x105e6ba899487c7 0x247a03fc07f0c49 0xe220cc9890002 0x1b3401c44318db6)) (q (w 0x124636980388877 0xe224ec6e10071 0x12c401c44a38d92 0x135636e80388963) (w 0xe225bc4b70071 0x12d401c44b38966 0x12be2578038896b 0xe2270c4fb0071))) (q (q (w 0x137401c44df89be 0x13ce27e803889bb 0xe20a7c14f0071 0x129c01c44a5894a) (w 0x5160a28038894f 0xe20a6c14d0071 0x13a426140398a02 0x139627484e48987)) (q (w 0x54a273c4e909cd 0x13a4260415389d2 0x131627484c48983 0x1502274c4e90dc5) (w 0xad400144fb8962 0xad6319844e8007 0x352227c63308e9 0xbf40bc40d58596)))) (q (q (q (w 0x60e2a5818282f3 0x33219ac62f0669 0xaac0a840cd8596 0x22e159808a82a3) (w 0xf12065c2fd0195 0xaac00842cb8a9e 0x44e33281128023 0x12fa026c6cf0099)) (q (w 0x18cc1b743c58cc2 0x45608a820c86df 0x219a23ac4b10d2d 0x10c432b44bf88e2) (w 0x46aa44fd8586 0x14a62488d548a03 0x195c00082c3123d 0x10ec20c452d9aaa))) (q (q (w 0x10a40b24419893a 0x106620c852c82cb 0x256c20c8a23097d 0x14b61528324897f) (w 0x12fc31e846512e5 0x231220cc41912b6 0x21d225fc85904b2 0x1dbc58883b1098e)) (q (w 0xb543b387630eb6 0x216c1958257098f 0x198402488570116 0x1a64151887705e6) (w 0xb6c073842f14ee 0x73c07c81d7119e 0x2c540de81630392 0x21e418f81f103ea))))))) (q (q (q (q (q (q (w 0xa442e8437014a 0x26412c80930fd2 0x16436584868117 0x5a4060819904a6) (w 0x79c020803f119e 0x6f40b184c6807f 0x198417982570656 0x10401f81f28083)) (q (w 0x215c21b80a510f2 0xa442e885b1666 0x54608403f84b2 0xfc43b86690d8a) (w 0x29443c831f17e6 0x9643f48265086e 0xfe04580930132 0x2c32060c0150449))) (q (q (w 0x81442d85211ac6 0x21d410a8a770546 0x21dc314803f0482 0x21e418f808b0182) (w 0xa442e8437014a 0x26412c80930fd2 0x8ac10d80aa807f 0xf14586811100da)) (q (w 0x106412b832b05e6 0x5f414582890c6e 0x95c195880d02d2 0x167c3ac406d90b6) (w 0x216c4a2804100da 0xbcc2b8826510f2 0x1245f988570cc2 0x10dc052831f0c52)))) (q (q (q (w 0x24c3f4802910ba 0xfe01f809904b2 0xfc43b80150819 0x96405287e910f2) (w 0x12fc18f8093086e 0x26403440158132 0x133c6104015802a 0x2c1b28524807f)) (q (w 0x2c5c336866b0012 0x14e029824e8083 0x1e3a034c4190de1 0x1064383406d8832) (w 0x29620c82e68117 0x1dfa055c4190e21 0x106461840c18832 0x3e620c8b5a81cf))) (q (q (w 0xea088c419140d 0x1064690403b8832 0x66620c8c4082c7 0x108a0d5c4190355) (w 0x10641a441c98832 0x3e20c800e839f 0x274a09fc419027d 0x106402841d78832)) (q (w 0x63e20c818e80a3 0x3222015c4190055 0x16dc19b41e78552 0x86e3bd83ac840b) (w 0x8961d6878100d9 0x2292115c31916e1 0x135c23b42418002 0x94e18b8bcc849f))))) (q (q (q (q (w 0xa2625784a50bc1 0x3ae33c80eb01fd 0x1fba07fc4fb0d2d 0x98c63e80eb01c6) (w 0xc42014c029061e 0x1af2071c99709b6 0x162075c64309be 0x164c40d420b8416)) (q (w 0xb0435442db8b4a 0x168c65388d085cf 0x128c07f430f8ae2 0x2db403b815c81ff) (w 0x166440d415d87ce 0xc464cb86951bda 0x19d4131815d05c9 0x3ba0aec6b70612))) (q (q (w 0x2db407b80770052 0xc4203bc4850242 0x3be18489970cde 0x248a07bc2630a55) (w 0xd264cc83118002 0xc2409382e50cea 0x1ad432943e784c6 0x1dc1a4867515c2)) (q (w 0x31f407d441981ee 0x8e611c85f681f7 0x102c11c8a5b1329 0x1ec42ff84f90ae2) (w 0x126c3b8877713ea 0x223c4c282ff0272 0xb5c20c82a301f6 0xba457081cd0652)))) (q (q (q (w 0xc241a4867502ba 0xf9c49184c904c6 0x2a1211cc07701ee 0x7644cb80ef08f6) (w 0x2c52169c30905a6 0x11ec26084c307f2 0x19d457082f50cfa 0xb4c1a482390612)) (q (w 0x2db21f3c0f700ee 0xa40a987ef011e 0xba40e6823907ce 0xd2433a830904c6) (w 0x54e07b807705a6 0xde4139835d1321 0x21ac4ca82a70152 0x18c0a688ef048e))) (q (q (w 0x206c4c685af05ea 0x137c5708271071a 0x3a433a815d09ba 0x4a4131830900ee) (w 0x13cc014888f05fe 0xb4c07b892302a6 0x4a600089988053 0xa607b89230052)) (q (w 0xca417286750251 0x98c1848029029b 0xa607b892300ee 0x248c13183090299) (w 0x266407b8310829b 0x2a42fc84f68473 0xa9413c82c910d6 0xbfc1d8876f13c2)))))) (q (q (q (q (q (w 0x223c65d88b1033a 0x23bc12380fb132a 0x206c003898d05ae 0x137c1748ae1071a) (w 0x8e433a815d09ba 0xb4c0a98029029a 0x1dc07480f71246 0x319a014c2630612)) (q (w 0x8b41b3857d0aa2 0x129c6338a3a80ef 0x3bc071840d0ae2 0x1ae42db869d132e) (w 0xa433a86bd0652 0x98c13c82c910d6 0xc240aa8923045a 0x38e65d88b10c72))) (q (q (w 0x154407182ff00ed 0xa9419486b90b6e 0x19d435e835911de 0x248c65d88b10052) (w 0xf64447863902aa 0x1de184826304fe 0x10143e381ab12bd 0x24ec03b8995049e)) (q (w 0x23bc35c85b7106a 0xa433a86bd06b2 0x5544918cbb1162 0x9e4164886b0c72) (w 0x2642014c30904c6 0x4a40148077927a 0xa407b89228053 0x16d469583488053)))) (q (q (q (w 0x3a61648d2c81c7 0x1984118813d10d6 0x2664152832b05e6 0x3be2da89230002) (w 0x1ae458885b70519 0x19cc07784dd049e 0xcac15289991aca 0x26442da89230002)) (q (w 0x38c45882570202 0x38e16d80291212 0x38c077ca7d11dd 0x3de4f688b081c7) (w 0x29f4477832b0762 0x1a043ff87790c72 0xbcc33080e3132a 0x4a408080291212))) (q (q (w 0xc5454887ee81c7 0xb0c18a8dae81f7 0x29dc3f780e31246 0x38c49183150586) (w 0xf0420040e3927a 0x129c5d2886b0592 0x206c33683210d2e 0x38c4cb85ad0b32)) (q (w 0x7c408d820a81c7 0xc54031c1f500c6 0xc541c4838f01c6 0x4a61908a628237) (w 0x2c441bb831d03ed 0x1fcc3ff89e10ef2 0x1a045008100829b 0x18e44f688b1029a))))) (q (q (q (q (w 0x4a44cb82f30cc2 0x23bc195825701c6 0x536014890914fa 0x8b449e81011619) (w 0x265407b80291212 0x18e453e88ef029a 0x3de0718129132e 0x3dc0a6cd031245)) (q (w 0x18e031838e81ef 0x449182c30235 0xb8208dc0f71332 0x175c0a9c8ef1912) (w 0x265416182f50232 0xadc0a941198b6a 0x8f41c388b10232 0x16d416189950236))) (q (q (w 0x26640008923062a 0xa6014890901ee 0x3ec43582a901dd 0x3de151831514ee) (w 0x22c4081823d00c5 0xa8c071831501ee 0x38e00083fc80c7 0xa415180631246)) (q (w 0x31f462f89ca8053 0xb0c53b828101f6 0x18e0008923062a 0x4a44cb8521009d) (w 0xa42b880631332 0xa9439f83668053 0x18e17982570656 0xa42da85011245)))) (q (q (q (w 0xe2c0a282488053 0x75a07bc2bf0712 0x21aa06dc0db01be 0x44cc84a1107e) (w 0x4666b28a0e8207 0x180c07c411b8002 0x1cf411f8027031e 0x1dc43b989e11542)) (q (w 0xdd4477805b0ede 0x834194835905ae 0x24ec07882fb0266 0x154446882270b02) (w 0x96c07c405b8556 0x6bc5ef8b8f00ba 0x8fc28b8c57004e 0x2a8439e81e307d6))) (q (q (w 0x1dc43b989e10e9a 0x15440b985810ede 0x89c41a893b0762 0xb2c4af405d8556) (w 0x4540758c6f01f3 0x2344113805d0652 0x23bc155867504c6 0x265402d888f1902)) (q (w 0x3e41be405d8052 0x3fc0d0813d0652 0x16c02e82fd132e 0x22c408d886b0556) (w 0xa446882270206 0x19d41318d65132a 0x1dc202dc0011332 0x22c42a88a2b04a2))))))))) (q (q (q (q (q (q (q (q (w 0x17600089990942 0x223c02e8a0f10d5 0xbb4186830b132e 0xa4468899500b6) (w 0x7aa02dc0011aca 0xcac077405d8202 0x3ae4c8805b1212 0x4ec099812f0075)) (q (w 0x6fc1d380eb0022 0x7840f183eb0a2e 0x334c39d874d1542 0x89c2c0883512be) (w 0x5cc02d890905de 0x26542a8802911a2 0x266425088b11322 0x4608d886b0002))) (q (q (w 0x4b4491405b829a 0x1a8423c40eb8022 0xec02880db0926 0xd0400981131a12) (w 0x3284309861100be 0x31fc61f83eb0a2e 0x324c64e8751047e 0x16040b982230aa2)) (q (w 0x28fc3b182f70cb6 0xf943c1814a8077 0x326c0bb82290786 0x2cf4610851302b6) (w 0x150c2df882100de 0xec45885190a12 0x27a451f87530f72 0x1fcc3ff87f90ff6)))) (q (q (q (w 0x3ac48482f700ba 0x40402d89990cb6 0x26542c088351276 0x1464c8802911a2) (w 0x248c0288435132d 0xc3c34a40118022 0x31144848603061a 0x142410f8d651636)) (q (w 0x1ce44f489e10a8e 0x2a844ef899713b6 0x257c01689130e76 0x21ac27189910556) (w 0x23444cc8d2b1162 0x16d449180010052 0x266407480ef0022 0x442da89230002))) (q (q (w 0xa625a86928023 0x1e42008c93d0021 0xa94195824313c6 0x16e047872c80a3) (w 0x2dba02ec2c5003d 0x17fa02fc32b04ae 0x1b041cd406f8b12 0x12047c64b067a)) (q (w 0x1f1206dc62304ce 0x2561828095085a 0x4e443c8b7f1139 0x12cc04a40e9827a) (w 0x21e41dc8133113a 0x1a5204ac0e91782 0x1c3a074c9db07c6 0x2f0443c40eb84ce))))) (q (q (q (q (w 0x20c207cc47101df 0x22fa07fc3b90592 0x3e42784103821e 0x44e1b9887e81f3) (w 0x108208ac0970695 0x8ec0a1407980f2 0x4be65288fe825b 0x4be09783030835)) (q (w 0x77a09dc42d06a1 0xae40da80cd0062 0x53623d84e4828b 0x265c2be849b0bfd) (w 0x54e4ca8991111e 0x55615c83db036d 0xae406a83d1019d 0x2cc3ef40cf8286))) (q (q (w 0x2b60aa8191015a 0x16c018808f0fbd 0x98415c80ad01a6 0x5540ca81430322) (w 0x27423087ee811f 0x654067819100b6 0x1e92047c08f02aa 0x5540c8808f00b6)) (q (w 0x23e09680cc80b7 0x2c414b86e700b1 0x9241c0829880b3 0x23c00182b9028a) (w 0x16c02c400380b6 0x77a02cc003032a 0x16c15c80310366 0x1640698003011e)))) (q (q (q (w 0xf82001c2b9011e 0xd5c1ad834b098a 0x16e000892480b3 0x1f7a047c9a50006) (w 0x6e2056c26d04d6 0x23c1b080310572 0xc406887de8163 0x2b4058808f06c2)) (q (w 0x4da047c70d0063 0xc415c808f1832 0x2c740578350811f 0x192c0598aab011e) (w 0x107a018c2b90062 0x1654004408f8b6e 0x36a40f540ad8b4e 0x2c66a68064815f))) (q (q (w 0x1fe43a987b90075 0x189c03287f30ffe 0x4462403b85ee 0x2ce51389ea80cb) (w 0xd8a066c4b1053d 0xb3c05940cf85da 0x2f0400088c5093a 0x1946aa40b390b2)) (q (w 0x19642c80b31bbe 0x3552059c1270299 0x231400088df0876 0x34e24e8bb481a3) (w 0x19603282bb01a2 0x34619b82a10a0d 0xa6a096c54b08b5 0x11d209bc52703da)))))) (q (q (q (q (q (w 0x10434b41438862 0x197432f806c828b 0x31d428485ca80db 0x49c272414d8a26) (w 0x1a2093c6b90d76 0xf541d940698e66 0x121409084e482ab 0x56e27685e28243)) (q (w 0x2f7a0aec6650185 0x63e2c081779572 0x36c20c8cd6b0021 0x8a457841958cd6) (w 0x686332824c833b 0x33a20d5c2030a5d 0x157413e41b38996 0x6d615782610d0a))) (q (q (w 0x14241d283a90391 0x1a6034818a836f 0xb040a784310715 0xa3c015418b8632) (w 0x1f5c3f089e10e86 0xcd42f28345068e 0x61431a85850446 0x1012015c5bf0a96)) (q (w 0x27dc1d841b99b32 0x4e451241c98bfe 0x87c0bf41d78936 0x1254314867e82ff) (w 0x18f4214876c83bf 0x7c62b2833683db 0x2bba01cc0c90071 0x2682064c257067e)))) (q (q (q (w 0xd6c26041f588c6 0x29dc26182530696 0x41c02c41f7862a 0x12740fb8a47086e) (w 0xc541618a77176a 0xd2c1ad84c480b3 0x26743138324820f 0xa9c02f88911346)) (q (w 0x100c42f41f7827a 0x21dc0fb88fa8417 0x8e602c834e841b 0xe8c0e6834d000d) (w 0x98c1848b6d0cea 0x8f65178db88477 0x8c442d83290369 0x21c4313857d064a))) (q (q (w 0x21dc33080011aca 0x43a0dac2f10272 0x8fe11c82318002 0x91e1ee86730539) (w 0x46b28da102d9 0x92451188568493 0x8e40008d65047e 0xce0198856847f)) (q (w 0x2d9a124c47112c9 0x27c182866306ca 0x7f416a424d863e 0x1b0c3e78329029a) (w 0x11cc23f847b0182 0x157c28984c50c26 0xe642db83a107e6 0x4e467e8854849f))))) (q (q (q (q (w 0x8b41b3837b0546 0x204406f82d884a7 0x1d1c06080ab038a 0x184c0a687cf0faa) (w 0x5361cc855f0a26 0x203407a80130079 0xa8c5b18cfd0106 0xf6179813903ae)) (q (w 0xf442a82c919f9 0x94c101832d029a 0x1ee461f8399049e 0x10543b187790df2) (w 0x1fcc3ff87f9081e 0x189c59d8b511056 0x3594244857d0aa2 0x1984179822d0002))) (q (q (w 0x33f421e8c68807b 0xf443882c9013a 0x9f41328106807b 0x21dc164809d172a) (w 0x23e201ec22f007a 0x2743138a670a5a 0x21d46f28d771132 0x8bc3658001007a)) (q (w 0xcac4e681c8807b 0xf7429188ce81eb 0x216c533855d087e 0x29c43b887501ea) (w 0x764244803d1446 0x359411d822f0d96 0x93411f82390002 0x1a0c2388800807b)))) (q (q (q (w 0x19840a8877113ea 0x3d620e848905e6 0x41e17982bd0e01 0x110c21f82470019) (w 0x122408388f914ce 0x46b2823b045e 0xc945f388f8829b 0x22640a68de50c4e)) (q (w 0xf415580f51aee 0x8ec117823f049a 0x8e40008d650d96 0x134c52685fe807b) (w 0x350443a40f58b0a 0x45018878829b 0x3ce11180f2838b 0x7264af849512d5))) (q (q (w 0x154c1118411031d 0x2abc66f418f82e6 0x15440dc4203835a 0x9636a80248373) (w 0x16e31e805b1ac9 0xe7a11cc25910e1 0xf4032423b8276 0x26dc0008928807b)) (q (w 0x27040008424847f 0x9362da8994848f 0x4be117812f1bc5 0x143c5f087830305) (w 0x103c26784d10222 0x152c2df8411082a 0x60e18082508223 0x8b4127c2c710ad))))))) (q (q (q (q (q (q (w 0xbfc2be8627144a 0x27d424d821684a7 0x4e4116837f0ee2 0x217a10bc85f05fe) (w 0x85e10b88570462 0x532118c94910d5 0x217c0008879042e 0x85e1908064829b)) (q (w 0x5160a2819507ad 0x19212dc8af00c9 0x71442f426b8782 0x217a136c49109fa) (w 0x2b8a138c8790002 0x88c5d642738b02 0x1b1436a8270851b 0x1b54502427194fa))) (q (q (w 0xa5e14e8064851f 0x19214ccb6d00c9 0xcac56a429d862a 0xabe6d58d5c853f) (w 0x19215bc46b12d1 0x3411542b99976 0x2402006c9bf046e 0x201c6ff822b893a)) (q (w 0xcfc16889a10eb6 0xaec0338bc68577 0x93402a8481001a 0x35946ad8650801b) (w 0x361b58287001a 0xc43a82d10171 0x5ea006c00d11f2 0xadc006822f050e)))) (q (q (q (w 0x1565d081f4801b 0x1952006c00d0455 0x3412382870c72 0x19e18d8070801b) (w 0x192038c2130955 0x12746ef40b98722 0x152109c24703eb 0x26541098875093a)) (q (w 0x283c43a4055848e 0x10ec681892d04b2 0xadc4ca80550c72 0xc7c0324055932a) (w 0xa1e18480648427 0xc9a15dc5a500c9 0x16ac03242bd83b2 0x7ce0f98064858b))) (q (q (w 0x192021c1d90085 0x7642d841cd839a 0xb4e2cc806485a3 0x19216ac1d90b65) (w 0x76462142d79576 0xb6e331806485b3 0x192172c9cb00c9 0x76407642e99966)) (q (w 0xbbe291806481db 0x19217ac30500c9 0x338c032430586aa 0xc3e52c80648613) (w 0x192188c45d00c9 0xf1c03242098412 0xc6e0ec8416862b 0x192003c00700c9))))) (q (q (q (q (w 0x764029411d823a 0x3a6074806480a7 0x19207dc0fb00c9 0x25403241d987b2) (w 0x4a60948064812b 0x19202cc05900c9 0xa9455a406580ce 0x20840d280b080cf)) (q (w 0xacc6ca827905da 0x322405c822e8163 0x854244839f191a 0x238c0c281b9197e) (w 0x148411f857d0162 0x4105861f0c42 0xfe422240b98b7e 0x32f421341a587ea))) (q (q (w 0x200c24182e3123a 0x229405c8567034a 0x4105861f138e 0x102c01c40b9893a) (w 0xef43c383c908ae 0x11fc54d80c3076a 0x238c068822f0906 0x5ac345802d0aaa)) (q (w 0xa8c159830f0742 0x187c2818525123a 0xfbc452820b0cb2 0x7340f940398002) (w 0x19ec1fa83f7050e 0x187c222839f07c2 0x187c22283d302aa 0x299c151834281a3)))) (q (q (q (w 0x1964310844304fa 0x32340d041558002 0x5a40cd88e30f86 0x55422480970fca) (w 0x19dc2b6822f05f2 0x19fc40187f30ffe 0x34424484a5095e 0xe411f857d0c4e)) (q (w 0x248c05c83ef114a 0x127400088830416 0x2e632c861f0c42 0x95c19589d90775) (w 0xef448b84831bd6 0x5ac34585711bce 0xacc18782ef0a0e 0x13d428185250a42))) (q (q (w 0x92c221839e81a3 0x379c0be82b314ce 0x245c4b680630212 0xaac30f849d02d6) (w 0x13d408788bf045a 0x111412d828882ab 0x2cec4db80d102aa 0x1dcc4f089f50e7a)) (q (w 0xaac0a4876f0ee2 0x21e44cc82ff117e 0x2e444e810f09ea 0x3402068c6590c3e) (w 0xee449141558966 0x84c198815482d3 0x696182852082ab 0x188c49881a111c5)))))) (q (q (q (q (q (w 0x269402f8de68373 0x7ce000809510f2 0x2cec0dcc7ff0372 0x198409d81a5047e) (w 0xbb411782a30f7e 0x9fc14c827d14ce 0x10a42158623093a 0x19840dc8680842b)) (q (w 0x47a0dcc7bf093a 0x22fa08fc287039a 0x21e444e806b0292 0x27a43bc8d5d09ea) (w 0x1fcc3ff83fb02fa 0x6e434082b30176 0x1984313857d0c46 0x6e61798d9e8177))) (q (q (w 0x1ac1fd80b11149 0x188c498820b0f4e 0x22fa035c2a30852 0x408788790556) (w 0x8bc0dc80bb00d6 0x110414b823f023e 0x188c0aa849d0746 0x854214842d0856)) (q (w 0x17fc4e6823e80d7 0x1d644fa80b19676 0x238c12b833f169a 0x7cc498820b124a) (w 0x2ee330849d14ce 0x2541bc832b1bcd 0x28d4471411f8002 0x27843bc811f1262)))) (q (q (q (w 0x2c424e87f30ffe 0x198405d84570146 0x122424e81550372 0x28e533844709c2) (w 0x40a058c7a710b5 0x11440008de7054a 0x2a6a081ca67093a 0x17fc2f083b90912)) (q (w 0xc3c2b882c50592 0x2cec11f85210caa 0x8b4033877113ea 0x22fc6f3866105e6) (w 0x2544e1810f1aca 0x127412384910002 0x5a2033ca6709aa 0x17fc31484891536))) (q (q (w 0x15c418887f30d02 0x24c432d85210186 0x30c3f9411f8976 0x91c08f823f1676) (w 0x238c201810309aa 0x24bc498865b14ce 0x12ec248849d00ce 0x293c16d87e48187)) (q (w 0x24bc06182ed0372 0x238c4528c890922 0x1354123810314ce 0x30e24e80671262) (w 0x127c3f9836f0175 0x188c051892318f2 0x36ec13e81b91106 0xcfc06182c70612))))) (q (q (q (q (w 0x24c4201892f11c6 0x12440818a6700ce 0x19e26a849d048e 0x16c047c17d011d) (w 0x2d3414586a517ee 0x91c3f989e1147e 0x24bc32d820b09aa 0x95c49886330922)) (q (w 0x12741418451053e 0x31e400a88828147 0x12ec01c86248177 0xc540d0880b17ee) (w 0x1f9459d8265047e 0x5a40aa80970372 0xa7c22880a30176 0x135412382830c66))) (q (q (w 0x24c432d840300ce 0xe6248849d125e 0x344051c06b0c49 0x127401c84128177) (w 0x127c5758de68073 0x18a400a889d17ce 0x22fc116809500ce 0x124400089c3021e)) (q (w 0x135424e82470072 0x1f140358bbc812b 0x2740aa809701a2 0x270c6b280951332) (w 0x124403380390002 0xe626a849d048e 0x26640aa83630175 0x12444e1828704c6)))) (q (q (q (w 0xe411780011aca 0x19e26a849d048e 0x4033843701fd 0x19e01c822f050e) (w 0xe4035c2e9045d 0x1ee40b8891c812b 0x15f433f87f90f42 0x127c04186290cb6)) (q (w 0x2ee03d83508107 0x189429086790621 0x2fe4041823f0176 0x100c13180151106) (w 0x193414c84371262 0x8bc26a8247012a 0x1274033892f0072 0x2e405140838922))) (q (q (w 0x248c0aa82790c9a 0x24c4201892f0106 0x8bc131828700ce 0x135424e82470072) (w 0x19e32780398922 0x82c03380d700b5 0x16e01c85010586 0x29a4033c29d168d)) (q (w 0x822041c05b0072 0xe453e40958cd6 0x322453d88a48147 0x8bc051845111c6) (w 0x24c421282e105d2 0xe402d80e30106 0x16e11c89288073 0x522041c6750239)))))))) (q (q (q (q (q (q (w 0x23e447a8b3b13ee 0x21c2051c85b10fe 0x27844fa8b4d1676 0x2e61b3876f0ee2) (w 0xe601c843b1405 0x1b1405dc41d10ed 0x2902061c0390a02 0xb245078217007a)) (q (w 0x30c01c809d06c6 0x111a061c0011aca 0xbcc02f40d1807a 0x994143808281af) (w 0x59464382488107 0x22446a08cef1132 0x5b4041822f01ae 0xffc42a813d06e2))) (q (q (w 0x8ec13282f510fe 0x35e01c80c30cfa 0x28c19286270491 0x3c46a08cef02ca) (w 0xdc40b6866105fe 0x41c0fb40e38cfa 0x126c17f80f10cfa 0x3c41c180a281ff)) (q (w 0xdc40b6866105fe 0x1cc450d41038cfa 0x476292830f0d16 0xdc407180ff0205) (w 0x189c6d1832481c7 0x474071885b10e2 0xe413283ff01c7 0x35c06180011aca)))) (q (q (q (w 0x46b280e281ff 0xffc061803901ae 0x38e02387e881af 0x35c081c623073d) (w 0x4ec31240d781fe 0x8bc13186750106 0x20e0008d6501ae 0x35e313822d04d1)) (q (w 0xe4041803d0a01 0x2222041c0c30cfa 0x1ac453c40c388e2 0x66c1fd829b079e) (w 0xffc533809701c6 0xacc13080011aca 0x7dc05140838106 0x834330837102da))) (q (q (w 0x3fc031887481ff 0x8bc33082b10146 0x226c178820c8147 0x2152051c22f0146) (w 0x2c208ec88903de 0x21da058c36b128a 0x3fc0e240c7818e 0x8bc0008d65141e)) (q (w 0x332c3138b72823f 0x27d412188f511f6 0x5563b7877113c2 0x1c04478846710b5) (w 0xcc08e8155023a 0x47c69581558162 0x8bc0008d65141e 0x12a4169819e823f))))) (q (q (q (q (w 0x1b14094840d1bde 0x38a094c2170cd2 0x131417a813b0872 0x46b281290072) (w 0x5b63398a1a82cb 0x35940b683f902c9 0x159409341658002 0x49e312819f0852)) (q (w 0x233c004c00901c5 0x93a093c1270ce2 0x299c13e80a301fe 0xa1c109822f1682) (w 0x33bc162808305da 0x49c15d816507ea 0x3594094816d141e 0x28a07fc0390002))) (q (q (w 0x29f41518033013e 0xe8c53b8049000e 0xb14041861f04fe 0xaec0b283f519de) (w 0x4a40b68a0f024e 0x3fc01c80011aca 0xa8c051803282e3 0x45453b804917e6)) (q (w 0x18942258675013e 0xaec67780ff02e2 0x59409382c507ea 0x5b409480830072) (w 0x3fe0008d65141e 0xe405182e30009 0x2fcc04f86750106 0xa8c01988cf05de)))) (q (q (q (w 0x283c071804914ee 0x350404b80011aca 0x3594312812904fe 0xfcc22440a38002) (w 0x47a08ac6f5098a 0x189433a808314ce 0x28c109811505da 0x46b2812902da)) (q (w 0x55411741158072 0x147c5a08114823f 0x5b431286710146 0x28e07f80011aca) (w 0x4ea07fc0010465 0x1e30f8287000e 0x45608f82b1018d 0x53208fc2131411))) (q (q (w 0x45424d81070396 0xdac01c80c7023a 0x47c08ac0b1045e 0x10a407f800714fa) (w 0x4a40418a0f0146 0x28e0008d6502da 0x359409481150105 0xb8c67c40ff8002)) (q (w 0x189208ac4290dea 0x3fa003c675000e 0x28c01e8083022a 0x5b400380390252) (w 0xf65f380011aca 0x21dc42a814d0369 0xf42508da3001a 0x1c11786cb06d6)))))) (q (q (q (q (q (w 0x3594094811f02da 0xffc05180390002 0x283c10b80d0800f 0x38c01c809d06c6) (w 0x1c311826504ce 0x25b2003c0011aca 0x19f410b80e901f2 0xe201ec0070002)) (q (w 0x1c1b188791686 0x41c4db40838002 0x22fc15283250c4e 0xe424d8001021e) (w 0x28c5f388fc8147 0xa1c109822f113a 0x1c01e89c30106 0x19c1a740078002))) (q (q (w 0xf6003803904ca 0x1c041c34f0071 0x16408180668147 0xb5a01ec03d0146) (w 0x1b5416187490c42 0x2a3c37b4059807a 0x29e402c84a90972 0x1b5404a826b148e)) (q (w 0xf410b80390586 0x1e01c8007069e 0x252201ec13904a5 0xa64117405984b2) (w 0x9f413287a4812b 0x28e164846b172a 0x96401c89490072 0xeac0db40d18106)))) (q (q (q (w 0x8bc1438de281d3 0x299c47782a5161a 0x136c02781010592 0x1b2c02a822d0a22) (w 0x400389990022 0x2c040dd877081f3 0x3fe155822d02a2 0x3e44358c870129)) (q (w 0x1b2c26d80550072 0x400389990022 0x119426c84f8812b 0x114208821d014a) (w 0x2bac3d880d901be 0x126c3fe83c512be 0x95419586610272 0x8bc447815311de))) (q (q (w 0xc244118a6704fa 0x25445882b9058e 0x136c02a8101009e 0x266441a86c50d96) (w 0xe428880d10022 0x1160418001000e 0x344022800700ed 0x21dc0a68854808b)) (q (w 0x223c24d8106809f 0x13c12c88ef132e 0x264203bc1a30162 0xa74140405b80b6) (w 0x31f2022c0450586 0x2841098a7708da 0x2fc02280070072 0x247436a896a812b))))) (q (q (q (q (w 0x3461338066814b 0xca06cc46d0071 0x369c11784a100ee 0xba416b892302d2) (w 0x2fc003803905ca 0x126c17f80d680ef 0x1b2c01984db00aa 0x5a46d380010942)) (q (w 0x37e09a80bf1246 0x223c03b899100ce 0xe4133809301b2 0x2541418045000e) (w 0x29dc06887e880ef 0x2e5c15a4095853a 0x1fcc3ef8a3f0c7a 0xd443e58c7908be))) (q (q (w 0x370c54887eb073a 0x29dc61d809501f6 0xe414e86cf0daa 0x25603b8045000e) (w 0x82c00fc001003d 0x1ac03b809501a3 0x1ac661806680d7 0x2fc03bc0d100d7)) (q (w 0x23bc12c885a812b 0x9645d240d191c6 0x20c11880070072 0x25400380390d9e) (w 0x1ac23681688107 0xe404a808300ee 0x11b4105406b800e 0xb0c01c83b902d2)))) (q (q (q (w 0x1de003806b0592 0x1d403d86b300f1 0x2644083822f0cea 0x3c406f849b0142) (w 0x248c362899701a2 0x26445ee81a480eb 0x31f40ec822f190e 0x9dc1518075111e)) (q (w 0x22c449182c904ea 0x15406c8997058e 0xb0c03b86c50d96 0x1c022806b0566) (w 0xe406c8af50072 0xf44384075800e 0x5424a8855009e 0x1d4435820b10ee))) (q (w 0x1dc36286cb00aa 0x1ac15182c90586 0x5602280070072 0x964235811b10c9) (w 0xe400380150022 0x1c00a801108aa 0x5600a8a05000f 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1040449),(1,106115154387097),(2,74356870952116174965637266),(3,1572908),(4,8634058123375895838785),(5,128657491853475),(6,16107511920),(7,2804112281281264459785),(8,17181605972),(10,2015276),(12,2576168112096365996058672108175422),(15,1507393),(16,140754468700347),(17,92366560895079),(18,16980123750),(19,732891937394506636878170759173),(20,9445872513899808006240),(21,172884213875438199559982275503681867816966),(23,9740205143287027277828),(24,100616656592982),(25,9408596165896515813416),(26,2109620682314967801158933888106504),(29,2576175538829464432596203228962822),(31,115457101795693092269727831),(32,16980599013),(33,112159850864685),(35,89070240276505),(36,12617851043),(37,855784546461098086),(38,9482734468051192258662),(40,3800322045599231090729),(41,1080961228623568941),(42,16107864176),(43,314474553079800153035560886345),(44,83569393967169),(45,1026937276159164516),(46,11342651518),(47,215421214094099937569714470937),(48,27038940060053916451888348754959870716608491257862),(49,37783101291024319775170601),(50,7121298989300357210156),(51,12953468972),(52,133711428365661822900557185030),(54,1783494180170465346),(55,14020088501504192249901),(56,1080995317913477223),(57,1108014715043799218),(62,117659959255191),(63,1126035160866939027),(64,958536),(67,9298118383236686299260),(68,1080956273908129837),(69,1751925545827958790),(70,118210252169369),(71,135247380135975),(72,120960574496915),(81,84122572431445),(82,141295566258240),(83,1134990673343651864),(85,1841997538375368710),(86,1139541013222342803),(87,314474553190503135473606025261),(88,819747501359243321),(89,1004424227301351521),(90,140754468831419),(91,117110539100313),(92,20828093358761911391293923706351490402628449746985),(93,138548666663009),(94,963870386419851410),(96,1769972933713297474),(97,85768416755737),(98,111225344855151933546635312),(99,138552827641980),(100,11585127268431583174698),(101,309515538777264968922904731673),(102,77380587633862829678411872),(103,14295441469),(104,954868686333870134),(105,1581152),(106,869287647083921553),(107,2535581005434108737881447718002720),(109,9076766467048850481304),(113,89070643593281),(114,314471832996706020120185929764),(115,7971868421699069449160649796501540),(116,487303126885849986572636982142785829486598),(117,137455464013971),(118,986391685037711405),(119,17046683672),(121,2576175539736601690325920241786921),(122,309519165813086324480763338793),(123,9445602264933595422816),(127,170160459558587823801924715350325970894873),(130,309521885785522502704942096409),(132,732891635790277062173288349721),(133,15827869416879370706970),(134,107599010140682712871411717),(135,1384574),(136,487305453318821104032229343060777035440134),(137,869295895366516764),(140,17181122686),(141,17181122625),(142,117658214400028),(144,122609909063777),(149,703177749821822150881258446868),(150,886403455877045606086963814441),(151,828743699592069148),(155,59487942754610315891826499003689607269),(159,3568263527607189234497492649502524285143851014),(160,108203546837467422882455593),(161,9335178518314817650784),(162,77380587539278989488226328),(164,96718677764131256136867865),(165,29017319088586640263872516),(167,106113677860960),(169,7707939643711396439782756104962108),(171,1581114),(172,137453047791742),(173,911158025127214137756913229917),(174,124830667245307959116759095),(176,124825206662251983023669283),(177,93546701936187558792614395947680086356991519379292166),(179,16980074680),(181,1130529414847176891),(186,93696436957031684169343001),(187,18777536198214840466400313523868827673),(188,96718677692073662367473689),(189,12953542840),(191,309516143387735213080484061222),(193,126035128849273408454991901),(196,108203030288100962167349295),(197,1139516821348753504),(198,89464680070537568997154854),(199,279804977834438355375660277785),(200,116556554731584),(201,139104060186811),(202,1153060608600219836),(203,100616656707686),(204,7951650389209365051915210374381574),(206,111225344855152483302219793),(207,9224480051020600803506),(213,108203214755541699262930991),(216,12953542825),(217,14093884494345342296155),(228,1135023660840230984),(231,158475367750253137817556353030),(232,139102516674624),(233,279807698323495990643430916169),(234,128657491853384),(235,2535588435190149101929435264057373),(238,111225344864159680141041701),(239,14020088513050138386517),(242,11342651494),(243,38387564200828335559090201),(244,623959260669658789606316154921),(245,14020088509751938736173),(246,7933059327280543088792),(248,1108015816233238630),(250,12953264224),(252,9297978736455878959163),(253,2535588435190149173989778349555760),(257,18777576763039185704474523592363917320),(258,135253218680934),(261,12885426200),(263,279804977834492407918379769892),(265,12684861484),(269,14499519186090680950788),(272,742796666782169733297973993489),(274,262470492258837264976979705860),(277,12953395296),(279,1523770),(282,12282306708),(283,139101174309027),(286,1026937825378115732),(287,139653279121508),(288,105564391596072),(290,106115489800340),(292,125351037247513),(294,116561185472596),(296,126035128849273409461657641),(300,5704785945),(310,139098422247448),(311,131955757875312),(312,139100503080984),(313,111225344837136434384445481),(326,111225344864159682825396265),(327,16980558017),(328,140751918342297),(329,2109625644049131916409294293352470),(330,12953297049),(336,16040943845),(343,38387564200851425773183014),(347,131948912320597),(350,9298023808194401501229),(357,794791661102189346211097845801),(360,8855504637150434525229),(362,9298240007368015970349),(364,864753254150807593),(366,120960574455877),(367,107599010086637867270250537),(368,17181376614),(369,1630311),(371,954869236492345428),(393,17114833080),(397,8855392024060341133357),(398,140203907735654),(407,102815679881300),(410,38388006967746290587639849),(411,135255903748198),(412,38388006967746293205008432),(413,16980598910),(423,12885696576),(425,131954348261400),(429,14698168466),(431,21104030026474001351869939550796611632),(433,14295728281),(434,13221773458),(435,96718234826099057001693225),(438,1130529415317070011),(440,100059920670745),(458,13208400242012188368963),(459,107599010140684363212816420),(470,11953868503918762827780),(476,139652205051969),(478,1753287),(479,135253219131494),(485,96717644530285398955761693),(486,125358687682585),(487,1126018118638256230),(494,1126035160867201187),(501,7221280614359363798183568682098724),(502,14020088508101261893661),(503,1384550),(504,100617126486182),(510,17181376638),(513,12886155328),(515,118211795386461),(516,14362869824),(518,140204712886460),(530,12885819456),(536,141304224292960),(537,137455464046739),(541,17249067104),(551,1720444884026351671),(554,12885598272),(574,1108007019066613958),(581,15237582615369187237914),(582,14020088509751603503195),(584,17249050720),(587,14020088508101597437981),(590,17248559200),(592,140199074471961),(595,139103053766752),(598,16980049978),(599,121510330736736),(601,121510330343520),(603,139103053258848),(605,2023526),(617,111225787599528249327460393),(618,17248952416),(621,1157541660923494484),(623,140202699579488),(625,2097254),(627,1144036915529629793),(628,9482770506746634436705),(631,943348697831747054072993980513),(632,141295700901984),(634,141295700672576),(635,15973269606),(639,777463219196383572383053897757),(640,2097217),(641,1507430),(642,77380476858800799039946796),(651,13134568226422339960868),(652,17181253734),(654,1144046262116991078),(660,16979574880),(664,13208400238713586335751),(686,959355791273533464),(689,37726371512884956802973384372658518878577282498566),(701,14020088509751536091181),(717,1761449),(730,1974465),(741,13503584176538450182190),(744,139101174382740),(746,1144046262788374702),(751,963853889651154968),(767,1711436585126035516),(834,9076653869361651851427),(835,37783433377474536360345636),(837,1053968221517553861),(876,15302287460),(884,14499438098204019703812),(885,14647012050793696116740),(890,120960709206164),(907,126035018231867610875183154),(910,2097305),(914,3416349),(918,12282175636),(919,115154685855335948302827570),(926,3449129),(929,3547433),(930,3186987),(931,3219755),(932,1153060609606779073),(934,3416365),(935,2535558722512516134796365530431500),(937,3547437),(938,14020088509751603241019),(945,3383611),(948,3547451),(956,3547457),(960,3252549),(965,131956697014313),(968,96716463925155532466659369),(969,3481959),(977,3481969),(978,10872832072),(979,105565330546713),(987,126035128867289459990167588),(988,3449189),(1007,117658617004118),(1013,138549337931900),(1016,1630392),(1025,1053962173263904832),(1055,954866486438207572),(1108,732891031327367254858969456648),(1182,1876180),(1192,111225344823623436009480237),(1212,12349243453),(1219,117112149835929),(1250,14020097521899197530172),(1255,1153060609606910145),(1264,3383607),(1267,97867676278827),(1268,3383655),(1270,17181884585),(1273,14295687321),(1274,3416445),(1282,17181884609),(1290,117658213949468),(1292,108203177889075699699343401),(1296,103366442238024),(1297,2015385),(1298,2535588435189964634488698168541216),(1299,1761464),(1301,96718234826097956214775833),(1310,117654254321689),(1311,3383679),(1315,117110606332051),(1317,314473646385435442063478226985),(1323,1108003720128938134),(1327,17181958328),(1328,14295695507),(1331,1499284),(1335,500914421643819640010762882085025894088710),(1337,3137917),(1339,12617973923),(1340,17181630648),(1341,2097321),(1342,2097335),(1348,16980123832),(1352,106115489800339),(1360,3416421),(1362,34155881083312061513310249),(1366,117659958779958),(1367,3023145),(1385,9335106465120168362038),(1401,111225344855152483302383633),(1405,1031445275242807501),(1414,309520072654903379307241332784),(1415,309520072839370820044336848941),(1421,257522660409556646080314417160),(1424,12483289211),(1431,1761433),(1432,2109531549120834369277268628602888),(1439,108203546837467422882717769),(1441,139646433239065),(1442,139648178307169),(1449,9298005791045502312572),(1467,14429790361),(1468,12617851028),(1476,111225344855152483302449200),(1479,207996898847158477818741964804),(1488,17181630657),(1502,137455463973027),(1504,1253502),(1515,864753257909059625),(1517,13135108664975163940900),(1522,14093884496544566927422),(1523,183),(1529,1540279),(1531,14093884491596093177915),(1535,864726315578892297),(1543,140742320717878),(1547,2576168112700828914875934930616368),(1549,12953551031),(1552,14093884496544566927454),(1554,111225344855148633400934441),(1567,107598678076773038303813667),(1572,14020088501504527933500),(1573,14462814868371346866222),(1576,732891939054749633958316810245),(1584,11806208974137992618001),(1609,2535603292889062637183731960750121),(1612,107599010100150317097525289),(1613,2535603292889062664220725840838716),(1617,2576168112700828914875934930878544),(1619,107598678076772488548032553),(1630,122060220833990),(1641,89464679944441726964629529),(1647,111225344864155832655675433),(1651,96718677547956825762431021),(1660,74356870952116174965637269),(1661,309521886228262383120697229360),(1665,2089153),(1669,111225861386506744732852297),(1673,14020088509751603519580),(1677,140204242903224),(1682,7859182271293958594710),(1696,2089201),(1706,2097278),(1707,1157541659983642688),(1710,13208440776058035019814),(1712,13134644792563942072356),(1714,2023550),(1716,14093884491596093153335),(1717,1157541660788949056),(1718,1157542759495286848),(1737,13614260143429065211996),(1738,40877493286893091262608111814178545712),(1753,139652339056665),(1760,11946631316),(1765,17114341529),(1775,17181450393),(1782,1153060609606656188),(1800,8377244297794979301006971771871333)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2465584 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x1c00a861d00cd 0x260058008800f 0x257a005c00d1175 0x265a00ac86504b2) (w 0x109201cc87704b2 0xf62ec8ddf0236 0x1094022c0011781 0xf62ec803d0dbe)) (q (w 0x35943288b4309a9 0x350401e800110f2 0x13c2da8424809f 0x19b43a4404f8bb2) (w 0x1ae161842480cf 0x176403584d50a01 0x45a2404f809e 0x16d42128d41007a))) (q (q (w 0x22aa01ec04f0bb2 0xac003404f8a9e 0x3b4056406b8552 0x215203ac193060e) (w 0x444e84a100ba 0x7c4290405d9106 0x13625d82e1009a 0x1741668a271429)) (q (w 0x1fa02ec05d0456 0x7b452b800502d6 0x220a002c63d0852 0x1de44e80010586) (w 0xb8c21480db0c49 0x1e631c8669023a 0x220408e82e30009 0x226c0bf8063112a)))) (q (q (q (w 0x220c12c888f00f2 0x22640c280070586 0xa8c02e887b007a 0x18e43f807710aa) (w 0x1dc42a80c30875 0x942031c06309c6 0x5cc07f407785fa 0x1e617e86270afa)) (q (w 0x18e16482b300c5 0x1ee31c843b0ca5 0x18c03fc49d0cad 0x288a041c0011106) (w 0x2cbc44840958c72 0x227432d8a4b099e 0x17443d8223012a 0xf444c80070b0a))) (q (q (w 0x15c65e888e812b 0x133c448888905c6 0x88c32d8a4b0992 0x1c2c2805d10f6) (w 0x2222056c03d1132 0x5e43ba87a31712 0x2b444e86cf1106 0x1614111809510aa)) (q (w 0x17443d854b000e 0x220a02ec03d1132 0x10ec24e889d0002 0x20c44e405d80ba) (w 0x20e02e806314be 0x17404180ad07f9 0x1fc428e405d80c6 0x1742814083807a))))) (q (q (q (q (w 0x18c189405d80c6 0x220a04ac05d1136 0x25444e80011512 0x176031805d1136) (w 0x2a8464c85891a25 0x11c2ae406393ea 0xf74023c09d012e 0xdb4214864b0dea)) (q (w 0x1be17e806e812b 0x2e8201fc65b007d 0xa5402e40ad893a 0x36616183fc8187) (w 0x214247812b038d 0x2e3c11287450116 0x8040af85610efa 0xa340f08221075a))) (q (q (w 0x31441f58517031a 0x5cc2a8858112a2 0x1d3439282fb04b2 0x1dcc39e87711542) (w 0xaac1e587750f46 0xfa43a740858446 0x9c26980610296 0xd9c1bf814919a6)) (q (w 0x1dc439d87d918c2 0x14a44e1807705fa 0x88c42882590556 0x154400381731686) (w 0xf44e0810f117e 0x24c427a8a04804f 0x2d0c6b2802700c3 0x1866b28060804f)))) (q (q (q (w 0x27c25986f51b65 0x6b404785e481b7 0x1dcc3ba873d0f46 0x138c2788a2b0b0a) (w 0xbec15582231aca 0x8ba047c02d0aaa 0x23f46d98b1b000a 0xf44e08555017e)) (q (w 0xb8c45f896d005a 0x122404a89a4800b 0x2fcc1f68469057a 0x13c4515877113ea) (w 0x23c0028a7d0922 0xf44e0822312da 0xbec08788bf06d6 0x18406d805d000e))) (q (q (w 0x9c4db80610772 0x1607780bf1686 0x3092013ca77008d 0x172030c2230b0a) (w 0x26c02e408f8966 0x256244849b089a 0xe8404a84ef0cfd 0x36e313857d0cb6)) (q (w 0x1f6c351815b0cfd 0x1ed43dc8a3f0ff2 0x189c2a180db0a26 0x18bc32d857d0a12) (w 0xfdc02140db8b7e 0x1f409180fd00ca 0x349437a80d5017a 0x24402e809b028e)))))) (q (q (q (q (q (w 0xb3c244849b012a 0x2ddc4b040438006 0x28fc3d1803f1a16 0xf400687f30ff6) (w 0x33c2ff406583ca 0x1a032c06500fb 0x10c03280918b0a 0x10e01e8005001a)) (q (w 0x27a43d181110bcd 0x16fc31787f30ff6 0x4442f140658a96 0x1fcc3fd89e90f46) (w 0x24fc04884eb00fa 0x152c2df862f1072 0x258204ac2cf0a06 0x20243d180911a16))) (q (q (w 0x22cc28180951842 0xb3c32d80011ada 0x11940418964812b 0x143f98a3f007e) (w 0x111a01fc2cf00fa 0x1f6167809b130e 0x122403e849b00b9 0x1f4048803e80fb)) (q (w 0x1405f809506a6 0x19f401e84e90086 0xf427482cf144e 0x36c281403f8cfa) (w 0xf427482cf000a 0x2fc1a9803f0cfa 0xfe33e803d09d2 0x113c24d8a7307d9)))) (q (q (q (w 0xc5c47785bf00ba 0x1c41f800307de 0x19424b805c8007 0x140c1738a4b062e) (w 0x161400188b10446 0x13a4167865b000e 0x24ec41a867d007a 0x14000803f1aae)) (q (w 0x8bc167817a8007 0x19f401e84e90006 0x420181f50e3a 0x40c84003800a) (w 0x268a01fc003000a 0x18f4021c96b08ca 0xd8c0fa83191446 0x2fc001803f0416))) (q (q (w 0x74a001c0050002 0x289c4b0403f8b7e 0x19622f846b0592 0x1f60ed84d10ac5) (w 0xb24105806500fd 0xc0028001017e 0x19624a85fe8007 0xd9203dc07b0005)) (q (w 0xc42b407f977a 0x20e05684711a06 0x2460028d651a35 0x1a74001846910ad) (w 0xb0c04188b30122 0xb2401940839156 0x229400080050546 0x7c45240958106))))) (q (q (q (q (w 0x1200fc0950106 0xb0c12088a50066 0x27c02e40338546 0x25601e800a8107) (w 0x24b204dc0611259 0x24ba04fc21f05b2 0x247204dc91d0136 0x15e428a40bd802a)) (q (w 0xe449740cf8a16 0x25e04b87de8073 0x25a206ac4af15f5 0x8e0d1854d0046) (w 0x24b206dc03d0f15 0x154443a40df97ae 0xb2c1e540ef90e2 0x1dc467340f9843e))) (q (q (w 0x78207dc21f00ee 0x97461f8161034e 0x3f60b9850d0382 0x30a07fc40d047d) (w 0x137c00241018602 0x41e39786808207 0x25442a787b70fb1 0x8ba088c2fd0b02)) (q (w 0x19844588153065e 0x1f6467d817313ea 0x257c4a884110222 0x136c362843b05fa) (w 0xf44ca831b0022 0x141b58991000e 0xc8c02e41158002 0x45649e81148237)))) (q (q (q (w 0x19a08ec30b00b9 0xf44a740678862 0x48e01e8874823f 0x25a2093c32d09fd) (w 0x16144b54129807a 0x4ae2f385e50822 0x3209ac1151245 0x372c001400d807a)) (q (w 0x4ee12681348007 0x12a0a3c1151ad5 0xb1c019404b84c2 0x19e25380668067) (w 0xa32096c62f0259 0x154413941498aa2 0x5361c982248297 0xb2a093c2f1024d))) (q (q (w 0xa9c02f41518446 0x3ce2a580f280bf 0x75a0a9c62f06bd 0xaa4015415585fe) (w 0x2e615280b88057 0x120adc6750009 0x19c400241618c8a 0x5a6339800482cb)) (q (w 0x120b5c6cf0009 0xd64002416d8d8a 0x5ee18e800482e3 0x120bfc43b0009) (w 0x1af400241918d76 0x66e35c80048327 0x1752002c6c30009 0x1a7427341a18d3a))))))) (q (q (q (q (q (q (w 0x69e34e8368834b 0x17204cc09900b9 0xc5c02e40938126 0x6de25e805c836b) (w 0x1720dcc4b700b9 0x3c4050405d8426 0x3c607882bc8143 0xcdc10882a10341)) (q (w 0x68625d803d077e 0x40e6b2810308a5 0x1c60cd80710325 0x692057c33f015d) (w 0x312a092c459024a 0x4d20c9c1c70e8e 0x120d2c45503a2 0x4ba002c15b02e2))) (q (q (w 0x4be0f584970106 0xb720ddc2a30a05 0x60c28b84890106 0x5cc39d8aa100c6) (w 0xdb20c1c6271152 0x1cc1e7880308fe 0x115409a842904c6 0x16dc0be84f680e7)) (q (w 0xcfc39c8c17035a 0x35403988ff02ba 0x18cc0d083bd0852 0x24a427184f50cb6) (w 0x161422a81350306 0x27c0d2892f084a 0x2f9c4718007007a 0x82c5ff891d0376)))) (q (q (q (w 0x1ce01e80df069e 0x1ac49284290205 0x4d448c882508d2 0x24bc212820b08aa) (w 0x356171891d034a 0x3540d68aaf0135 0x2f9c47187a7030a 0x1c01e809f034a)) (q (w 0x247401684250a96 0x238a039c20b00e6 0x359425d863f0056 0x109448c882500e6) (w 0x82c00381a5125e 0x22942cd840880e7 0x264140407380e6 0x27e12c81148137))) (q (q (w 0x25e206ac11d04fd 0x21a013c2ed004e 0x37e181808794ee 0x38a081c1f91229) (w 0x45605f826704ca 0x57604c808300b5 0x60e36c836b1b82 0x1b640ae803304f9)) (q (w 0x6860d1836b0306 0x1dd43d1806112c9 0x22dc0c1887102f2 0xf44d980070342) (w 0x95c19580b8834b 0x1bd453e899d11ea 0x19840d2808f02fe 0xdac0c1805b02ba))))) (q (q (q (q (w 0x26cc00081a1116e 0x23e00382fd007a 0x57404780d5045d 0x3fa047c36b0db2) (w 0x23c4da811b036e 0x16e1b5818300b6 0x5b40bf84971369 0x27d46aa803d1366)) (q (w 0x4cc1b8837f0ee2 0xbec5f3804510e2 0x26cc113800100b6 0x5da022c007007a) (w 0x2b41e6405b8822 0x24a400188710492 0x6e43a44045808a 0x36c027800a811f))) (q (q (w 0x604007400b808a 0x1ea027c1af0352 0x46c34b407b8592 0x20c02e827e8173) (w 0x9b443b405d822a 0x5a40b2800881ab 0x36e0bf8d548013 0x44a07fc0990489)) (q (w 0x159416841138586 0x78a099c6951bda 0x6bc3a981ff001e 0x1ffc098840f031a) (w 0x35c0aa80f50e76 0x125403b80fb00de 0x16042a8862b05fa 0x3e116800702e6)))) (q (q (q (w 0x154152820f11d1 0x1c01e801f02e6 0x2a94007896a80ef 0xf400f800700aa) (w 0x1cc02280db026a 0x36c022807300ee 0x7a402a400f826a 0x52402a4077807a)) (q (w 0x48206bc5b702f6 0x5c400282eb011a 0x16130816102b6 0x2ac07084cd0215) (w 0x1f3c3ea86eb01ce 0x2bcc0a485cb0fa2 0x2c416808d821a 0x1e8c3fe803d00aa))) (q (q (w 0x3f45ed8ca70ff6 0x1fe43dc87f30c56 0x1d4c0f081bf0386 0x87c24a806f0ffe) (w 0x36c23582fd0b12 0x232005c04502e6 0x1fec3d187fd0aa2 0x1fcc31580fd194e)) (q (w 0x6fc0e187f90f72 0x1bc3ff875303c2 0xbf42c4821f092a 0x2c117405582e6) (w 0x1d4c0f081bd000a 0x5cc17e821f0ffe 0x1fe43dc8ca701ae 0x1fec3d185890c56)))))) (q (q (q (q (q (w 0x11406d849500de 0x33c0fe8192800b 0x3bc0a48055187e 0x14091880d007a) (w 0x1e8c0f08ca717b6 0x1fe43fd87530f72 0x162417e806f0ffe 0x4d431580db092a)) (q (w 0x1cc0038173043e 0x1c03b8045001e 0x7c022813501b6 0x146c009814c800b) (w 0x1d3455081e305be 0x3124306813f0ee2 0x189c2bd8681091a 0xbf42c48173043e))) (q (q (w 0x55408e83628017 0x3e10f86270b12 0x15647c811111d1 0x3c1178b0d007a) (w 0x1c10f81730b12 0x3e06d80450c4e 0x1c01e817300a9 0x114002800f054a)) (q (w 0x78a007c07301b6 0x1d4c3a18333009e 0x5543ff80fb081e 0xbf4005855102c6) (w 0x48c10f81730b12 0x20344308627000e 0x10dc00780b110b6 0x1cc06d8045000a)))) (q (q (q (w 0x2c4f980048017 0x5cc08888648017 0x11400580070246 0x25aa005c07301b6) (w 0x8bc081879102a2 0x23ec152803d137e 0x47407c896a801f 0xd8c47d82a5001e)) (q (w 0x1c396803d137e 0x1cc04e80db008a 0x7c0058877000a 0x1e0400983ac800b) (w 0x2a8403681e305be 0x47c3b884990e9a 0x5e4065860d144a 0x5cc2c482fd00f2))) (q (q (w 0x189c0038105043e 0xaac09e8259008a 0x2e002807301b6 0x24bc05f805d0071) (w 0x87c02d896a801f 0x26fc2a885810556 0x114007803d02e6 0x2c002892f01b6)) (q (w 0x21401e89be801f 0x21344a9800f000e 0x36c022800b125e 0x38a002c01f000a) (w 0x29e4059400b8126 0x359416481910336 0x4cc00a833b0172 0x176408d833b01b6))))) (q (q (q (q (w 0x11409a8aa502da 0x1cc06d8005000e 0x6dc0b680b8801f 0x1419d800f0027) (w 0xf415b8134801f 0xcec0b680b9036e 0x3e00280db001e 0x71c12f8667024d)) (q (w 0x1d1c37480c10116 0x57c01786ff0dfa 0x7f42b080370726 0x145c1f5818d0bca) (w 0x1e8c11081e103c6 0x1d8c3a68aa10e7a 0x1dc43b98775002e 0xdfc07c8b310ede))) (q (q (w 0xbec09c8173043e 0xff2017c5810aa2 0x1cc007802f0546 0x5b406d8007008a) (w 0x464091400f800a 0x3e002800f02da 0x96409a833b0025 0xe4c28b401380e6)) (q (w 0x1dc400b8aa1010a 0x4c17d83cb006a 0x8b400381730b02 0x4f400280450aa2) (w 0x3c03982ab01b6 0x4e2388128800b 0x7c007800501b6 0x126c17f85fe800b)))) (q (q (q (w 0x5e164809a801f 0x4d406d80990145 0x562358014805f 0x1cc06d8135005e) (w 0xb24041823c805f 0x25444324035805e 0x2c3c3fd83710f46 0xa0c2c086270eaa)) (q (w 0x268c09e805e806f 0x474117803710ee 0x166c019802716f2 0xbc01a80830346) (w 0x1c02280db000a 0x8d4474402780e6 0x5600a8134805f 0x1fec3d18951005d))) (q (q (w 0xbe2c086270eaa 0xbc43b811504f9 0x20c5bc811d045e 0x9c1638035002a) (w 0x1c00280db008a 0x56002800d00e6 0x2a00bc11b002d 0x5c08d8b790092)) (q (w 0x2e00a800500e6 0x3594163816d0ca1 0x197c0834015800a 0x144c537816f01d2) (w 0x160428485431ac2 0x2dc07840178c56 0x5a013c13506c6 0x89c31a82850666)))))))) (q (q (q (q (q (q (q (w 0x23a422f8030802f 0x1ee43d1837b002e 0x1fe43fd89e90ef2 0x3c0aa87f30ffe) (w 0x11ac4b5882d1266 0x89c2c082fb0272 0x5e01383ef0c56 0xdc4342804714cd)) (q (w 0xdec4a8832910ca 0x1ffc3fd87790f46 0x2ec313800f02aa 0x5c1638059026a) (w 0x342c082271aca 0x4e40028045002a 0x2c00382fb01b6 0x5ac06c800580e6))) (q (q (w 0x11ec0384005800a 0x3615f801e8017 0x1400080030849 0x3c0098122801f) (w 0x264041886a801f 0x5615f80de8027 0x1400080d300e5 0x6cc03e400f801e)) (q (w 0x30840c485e50bc6 0x16fc28485431ac2 0x3c32d80450b02 0x1ee43f98a3f13d2) (w 0x18cc3fd87a30ff2 0x7744e24017800a 0x1ed43eb87f31ac2 0x142df86270b02)))) (q (q (q (w 0x9e022800f0a86 0x61c38b879301d1 0xabc00c88051012 0x1994319858117ee) (w 0x150c2848257000a 0x69a00cc045001e 0x62c1c78053040e 0x10c418c814f0582)) (q (w 0xabc00d8018805f 0x18ac0078005067e 0x51c0084019808a 0xb040b3802e8037) (w 0x146400c84ac805f 0x25ac49980a512be 0x1400080730586 0xfc0024019803e))) (q (q (w 0x140c022800f0b02 0x403982c30822 0x303a018c005001e 0xc400cc0a50032) (w 0xc600280010036 0xc6411b8a470f49 0x25c140403392d6 0x11940218319046e)) (q (w 0x5459040358066 0x10a431e86d51c22 0x342c01a87d714f2 0xcc00780450b02) (w 0x1cc161801f0062 0xb0c28180050002 0x56002800100e6 0x11bc00280010031))))) (q (q (q (q (w 0x5403d80d50036 0x5f44f380c88033 0xcfc3e382930ed2 0x2cfc1db80a904ae) (w 0x23ec17687eb045e 0x33404380df1346 0x298430e861b0c32 0x64329803314fa)) (q (w 0x146406a85090a86 0x5424e80ad00f6 0x1cc161800f008a 0x5600f80050002) (w 0x1cc16180170a05 0x77c499882d0002 0x160400280150cb6 0x140a00bc045001e))) (q (q (w 0x98409b832917ca 0x28fc00b88e90c7e 0x257c0ef87f313d2 0x1cc16180450b02) (w 0x5432d801f0002 0x55a00bc00f000a 0x140008073015e 0x11400780150c4e)) (q (w 0x403982c30a06 0x73c5f24019800a 0x86411482f709a2 0x365464d8ca3147e) (w 0x16042df862f004e 0x1432d80450c4e 0xe141f84031801e 0x984018804b032e)))) (q (q (q (w 0x4400c88ef0c7e 0x153c208846b106a 0xb0c0078045002e 0x7c002800100e6) (w 0x28f44324011802a 0x40398003002f 0x178c25d82048033 0x642a784111a16)) (q (w 0x7c2c0859b077a 0x4409787fb0f46 0x1400080730586 0x11400a8627001e) (w 0x5bc11480688023 0x8bc3438339015e 0x45c07b81b105da 0x2f9461083290356))) (q (q (w 0x27a451f85311aba 0x14242a1862f004e 0x196c008849d0a32 0x11400f80150c4e) (w 0x140008073001e 0x25ac07280248023 0x1140b985810102 0x1cc00780110446)) (q (w 0x63a00ac0050002 0x6600780450552 0x12ec00c828f10ed 0x52c3eb89e90282) (w 0x11400180150822 0x3c008800100e6 0x2fcc5564025800a 0xb0c36a831914f2)))))) (q (q (q (q (q (w 0x9e002800100e6 0x54013847110ed 0x403980250006 0x403980d3000a) (w 0x3740614015800a 0x39c37488650916 0x30fc2e1819908da 0x1ee40ce812b021a)) (q (w 0x1fcc3fc87d9100a 0x257c0e481df00c6 0x5cc2c0882d1266 0x196c313867d0446) (w 0x440078551002a 0x140008073008a 0x324c080886a804b 0x94208846b0032))) (q (q (w 0x196c313800100e6 0x3c2a88015000a 0x86a00cc0450022 0x170c154819918a2) (w 0x4ac4168865081e 0xe5c03084d3033a 0x28fc3a187b90f46 0x1fcc3ff87f90ff6)) (q (w 0x6421b8003025e 0x403985810586 0x442a8822302e6 0x196c02286270cfa) (w 0x660078005002a 0x20b4499803b02ad 0x440078045002a 0x96002800100e6)))) (q (q (q (w 0xbb40008c1b00e5 0x189c01284111926 0x3c02280110aa2 0x44c00a80050cb6) (w 0x942088c930602 0x154400080730032 0x196c02286270022 0x34c0078005002a)) (q (w 0x16002800100e6 0x3e23e812508a5 0x1a000c00100e5 0x462908005800a) (w 0x56215843300fd 0x1200cc3af0009 0x149400240258b4e 0xc62ca8004804f))) (q (q (w 0x12019c68b0009 0x24f400240358a0a 0xee0208004806f 0x1201fc1950009) (w 0x1340024041828a 0x1603a8004808b 0x11616187f10089 0xef421480eb00fd)) (q (w 0xb542b28009066e 0xf401380110032 0x11400380730002 0xca004c4bb1446) (w 0x440138031002a 0xc40cf40118076 0x440044015804a 0xec00a40098976))))) (q (q (q (q (w 0x2600480368023 0x5603085851b25 0x661608a7716a5 0x9e218803b011d) (w 0x9601d80250051 0xa6133809304f5 0x22018cd690011 0x2a44510402b8056)) (q (w 0x2a019c2c105da 0x111a005c00907be 0x18f4214800f19f2 0x1fec3d18d0a801f) (w 0x29dc01487a4808b 0x4a2014c1b5057e 0x20b4499804780d6 0xa600480291156))) (q (q (w 0x6d401480ff10c9 0x27d424b80068053 0x6c44818031100a 0xa609480291156) (w 0x20b4499804710c9 0x11e00488e90052 0x1c094808101e5 0x23a401480470066)) (q (w 0x20c01b40298012 0x112019c1b50502 0x25400383ed0b0a 0xa400680330936) (w 0x11c4091400d8012 0x4c37a40338052 0xac244886d10d6 0x4b450c801d002a)))) (q (q (q (w 0x1f5c4f48113072a 0x1c2c2806100ae 0x18bc01985bf08ca 0xa4006854d0cb6) (w 0xc0407a40138012 0x126c0198411000e 0xa4006854d0026 0x7a006c0030012)) (q (w 0x9ba009c00d0456 0xc006803d015a 0xcd419f8156802b 0x4c00a80070012) (w 0x23c41db8152803b 0x2b418085850446 0x7408988e9000e 0x4c00a854b001a))) (q (q (w 0x3c09d400d8012 0xf413780ad056e 0x3e001800905c6 0x29ea009ca3f0061) (w 0x10a00ac36b014a 0x3400f82bf144e 0xec36a89ce803b 0x1e8c6858571003a)) (q (w 0x8bc00780311012 0x3400f80150362 0x5600f822b0012 0x75411780ed06b5) (w 0x37b40f382c314ee 0xec18c8035007e 0xdac4b580a510ca 0x88c101401d8012))))))) (q (q (q (q (q (w 0x21dc00382a9005a 0xa6004854b030a 0x1f5c51f80310959 0x1c161822319be) (w 0x242df801d0052 0x19c01f81d4803b 0x25ac0528319004a 0x2b4063402586d6)) (q (w 0x1405085d08053 0xa401d80270286 0x5d411782630606 0x94084873913c2) (w 0x35400382a90446 0x3400a8185003a 0x6a002c009001e 0x1d2401f8ad308de))) (q (q (w 0x23ec36a803b0632 0x3400288e910b6 0x2ddc36a8042800b 0x5600f8a7b00f6) (w 0x337c11780130fad 0x25ac00c807b0606 0x1c00a82230b7e 0xa443ef40138012)) (q (w 0x2a4453b87a508ca 0x176418c802f0daa 0x68c00382c1001e 0x560068005002a) (w 0x1400a801311f5 0x242002c00d001e 0x5a002c0050586 0x3600282ad144e)))) (q (q (q (w 0x289c00684710bbd 0x34c0018005055a 0x1ca002c0010007 0x14087400d8006) (w 0x7ec3d184d2801f 0xbf40bc85850eea 0x4e00682ab000e 0x4c4b5803b02b1)) (q (w 0x20409489610852 0x3c044801f0046 0x4542388467007a 0x24003800d000a) (w 0x7c028885c801f 0x10453d885b061a 0x34002816d04e2 0x101a009c009000e))) (q (q (w 0x27d424b85ff0106 0x2e2423287d910da 0x4c43b80a70b0a 0x48c11388650a92) (w 0x24003800d001e 0x1e8c06280bc801f 0xbf42c280650ff6 0x27c0918227026a)) (q (w 0x240068007001e 0x2c00840138006 0x8bc13180b50042 0x27b4068885700a2) (w 0x1c01d816d04e2 0x27c0028d65007a 0xc004800d001e 0x1c0098038800f))))) (w 0x36a003c003001e 0x2f02002c007000a 0x180050002 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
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
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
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
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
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
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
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
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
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
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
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
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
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
  intro h44 h60 h64 h66 h82 h90 h100 h113 h116 h122 h124
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2465584 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3880,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u7 Z1148 7),(R u37 (R u7 Z1974 7) 37),(R u57 Z2916 57)⟩,⟨⟨Z436,Z3964,Z436,Z436⟩,(R (R u90 (R Z1340 u82 82) 90) u122 122),(R u101 Z2311 101),(R Z3180 u64 64)⟩,⟨⟨Z702,Z4052,Z702,Z702⟩,Z1520,(R Z2483 u108 108),Z3353⟩,⟨⟨Z922,Z4123,Z922,Z922⟩,Z1634,Z2766,Z3635⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3907,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1194,Z2064,(R u121 Z2941 121)⟩,⟨⟨(R Z488 u66 66),Z3982,(R Z488 u66 66),(R Z488 u66 66)⟩,Z1392,Z2349,Z3231⟩,⟨⟨(R u71 Z746 71),Z4069,(R u71 Z746 71),(R u71 Z746 71)⟩,(R u90 Z1544 90),(R (R (R (R Z2589 u82 82) u113 113) u116 116) u122 122),Z3446⟩,⟨⟨Z969,Z4143,Z969,Z969⟩,Z1712,Z2793,Z3710⟩⟩,⟨⟨⟨Z293,Z3927,Z293,Z293⟩,Z1221,Z2152,(R u121 Z3036 121)⟩,⟨⟨Z551,Z4000,Z551,Z551⟩,(R u90 Z1432 90),Z2376,Z3262⟩,⟨⟨Z780,Z4088,Z780,Z780⟩,Z1568,(R Z2646 u113 113),Z3514⟩,⟨⟨Z1028,Z4164,Z1028,Z1028⟩,Z1817,Z2813,Z3786⟩⟩,⟨⟨⟨(R u7 Z343 7),Z3946,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u121 (R u90 Z1265 90) 121),(R u44 Z2225 44),(R u57 Z3112 57)⟩,⟨⟨Z618,Z4034,Z618,Z618⟩,Z1494,Z2420,(R u124 Z3309 124)⟩,⟨⟨Z833,(R Z4106 u100 100),Z833,Z833⟩,Z1598,(R u37 Z2716 37),Z3579⟩,⟨Z1098,(R u101 (R Z1904 u69 69) 101),Z2875,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3884,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u71 Z1167 71),(R u101 (R u71 Z2000 71) 101),(R u57 Z2921 57)⟩,⟨⟨Z447,(R Z3968 u100 100),Z447,Z447⟩,Z1362,Z2329,Z3186⟩,⟨⟨(R u7 Z707 7),Z4056,(R u7 Z707 7),(R u7 Z707 7)⟩,(R u90 Z1531 90),(R u57 Z2490 57),Z3384⟩,⟨⟨Z935,Z4130,Z935,Z935⟩,Z1654,Z2771,Z3656⟩⟩,⟨⟨⟨Z157,Z3913,Z157,Z157⟩,Z1198,(R u121 Z2093 121),(R u57 Z2952 57)⟩,⟨⟨Z503,Z3986,Z503,Z503⟩,Z1402,Z2361,(R Z3235 u64 64)⟩,⟨⟨Z758,Z4073,Z758,Z758⟩,Z1553,Z2594,Z3469⟩,⟨⟨Z992,Z4148,Z992,Z992⟩,Z1729,Z2797,Z3752⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3931,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1225,(R (R Z2167 u108 108) u122 122),(R u121 Z3040 121)⟩,⟨⟨Z573,Z4004,Z573,Z573⟩,(R u124 (R u90 Z1436 90) 124),Z2382,Z3293⟩,⟨⟨Z797,Z4092,Z797,Z797⟩,Z1574,Z2653,Z3524⟩,⟨Z1050,Z1841,Z2829,Z3801⟩⟩,⟨⟨⟨(R u71 Z368 71),Z3950,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u121 Z1274 121),(R u44 Z2232 44),(R u121 Z3132 121)⟩,⟨⟨Z631,(R Z4038 u100 100),Z631,Z631⟩,Z1498,Z2435,Z3319⟩,⟨⟨(R (R Z859 u82 82) u113 113),(R Z4110 u100 100),(R (R Z859 u82 82) u113 113),(R (R Z859 u82 82) u113 113)⟩,Z1605,(R u101 Z2736 101),Z3596⟩,⟨Z1106,(R u37 Z1909 37),(R Z2885 u64 64),Z3841⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3897,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u71 Z1174 71),Z2028,(R u57 Z2926 57)⟩,⟨⟨Z470,Z3972,Z470,Z470⟩,Z1366,Z2335,Z3200⟩,⟨⟨(R u7 Z716 7),Z4060,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1535,Z2541,Z3390⟩,⟨⟨Z945,Z4134,Z945,Z945⟩,Z1659,Z2781,Z3666⟩⟩,⟨⟨⟨Z184,Z3918,Z184,Z184⟩,Z1202,(R u121 Z2106 121),(R u57 Z3011 57)⟩,⟨⟨Z525,Z3990,Z525,Z525⟩,(R u90 Z1423 90),Z2367,Z3241⟩,⟨⟨Z768,Z4078,Z768,Z768⟩,Z1558,Z2618,Z3495⟩,⟨⟨Z1001,Z4153,Z1001,Z1001⟩,(R (R Z1760 u66 66) u100 100),Z2802,Z3762⟩⟩,⟨⟨⟨(R u71 Z328 71),Z3937,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1232,Z2188,(R u124 (R (R Z3100 u116 116) u122 122) 124)⟩,⟨⟨(R Z596 u108 108),Z4008,(R Z596 u108 108),(R Z596 u108 108)⟩,(R u124 Z1440 124),Z2392,(R u124 Z3301 124)⟩,⟨⟨Z805,Z4096,Z805,Z805⟩,Z1584,Z2660,Z3531⟩,⟨Z1058,(R u101 Z1890 101),Z2843,Z3821⟩⟩,⟨⟨⟨(R u1 Z405 1),Z3954,(R u1 Z405 1),(R u1 Z405 1)⟩,(R u121 Z1280 121),(R u44 Z2241 44),(R u121 Z3142 121)⟩,⟨⟨Z652,Z4042,Z652,Z652⟩,Z1503,Z2444,Z3325⟩,⟨⟨Z876,Z4115,Z876,Z876⟩,Z1612,Z2753,Z3615⟩,⟨(R Z1124 u82 82),(R u101 Z1934 101),(R Z2906 u116 116),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3901,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1186,Z2051,(R u121 Z2935 121)⟩,⟨⟨(R u90 Z478 90),Z3976,(R u90 Z478 90),(R u90 Z478 90)⟩,Z1388,Z2343,(R Z3209 u122 122)⟩,⟨⟨(R u71 Z736 71),Z4065,(R u71 Z736 71),(R u71 Z736 71)⟩,(R u90 Z1539 90),Z2565,Z3424⟩,⟨⟨Z956,Z4139,Z956,Z956⟩,(R u37 (R u1 Z1678 1) 37),Z2788,Z3690⟩⟩,⟨⟨⟨Z267,Z3923,Z267,Z267⟩,Z1212,Z2122,(R u124 (R u121 Z3026 121) 124)⟩,⟨⟨Z540,Z3994,Z540,Z540⟩,Z1428,Z2372,Z3258⟩,⟨⟨Z774,Z4084,Z774,Z774⟩,Z1563,(R (R Z2642 u113 113) u116 116),Z3508⟩,⟨⟨(R (R Z1020 u82 82) u116 116),Z4158,(R (R Z1020 u82 82) u116 116),(R (R Z1020 u82 82) u116 116)⟩,Z1787,Z2807,Z3778⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z3941,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u57 Z1250 57),(R Z2220 u108 108),Z3105⟩,⟨⟨Z602,Z4012,Z602,Z602⟩,Z1472,Z2408,Z3305⟩,⟨⟨(R u1 Z814 1),Z4102,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1592,(R u37 Z2703 37),Z3574⟩,⟨Z1076,(R u101 Z1896 101),Z2859,Z3827⟩⟩,⟨⟨⟨(R u65 Z421 65),Z3959,(R u65 Z421 65),(R u65 Z421 65)⟩,(R (R u90 (R Z1336 u82 82) 90) u122 122),Z2299,(R u121 Z3150 121)⟩,⟨⟨Z696,Z4046,Z696,Z696⟩,Z1510,(R Z2459 u64 64),Z3339⟩,⟨⟨(R Z885 u26 26),Z4119,(R Z885 u26 26),(R Z885 u26 26)⟩,(R Z1629 u64 64),Z2760,Z3619⟩,⟨(R u7 Z1139 7),(R u101 Z1939 101),(R Z2910 u116 116),Z3876⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3881,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u7 Z1149 7),(R u101 (R u71 Z1988 71) 101),(R u57 Z2918 57)⟩,⟨⟨Z440,Z3965,Z440,Z440⟩,Z1341,(R u101 Z2316 101),(R Z3181 u64 64)⟩,⟨⟨Z703,(R Z4053 u100 100),Z703,Z703⟩,(R u90 Z1527 90),(R Z2484 u108 108),Z3372⟩,⟨⟨Z924,Z4124,Z924,Z924⟩,Z1637,Z2767,Z3645⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3908,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1195,(R u57 Z2067 57),(R u121 Z2944 121)⟩,⟨⟨Z493,Z3983,Z493,Z493⟩,Z1394,Z2351,(R Z3232 u64 64)⟩,⟨⟨(R u71 Z748 71),Z4070,(R u71 Z748 71),(R u71 Z748 71)⟩,(R u90 Z1545 90),(R (R (R Z2590 u82 82) u113 113) u116 116),Z3449⟩,⟨⟨Z970,Z4145,Z970,Z970⟩,Z1724,Z2794,Z3733⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3928,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,Z1222,Z2161,(R u121 Z3037 121)⟩,⟨⟨(R u44 Z553 44),Z4001,(R u44 Z553 44),(R u44 Z553 44)⟩,(R u124 (R u90 Z1433 90) 124),Z2378,Z3263⟩,⟨⟨Z790,Z4089,Z790,Z790⟩,Z1569,Z2648,Z3515⟩,⟨⟨Z1032,Z4167,Z1032,Z1032⟩,Z1819,Z2815,Z3787⟩⟩,⟨⟨⟨(R u71 Z362 71),Z3947,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u121 (R u90 Z1268 90) 121),(R u44 Z2227 44),(R u57 Z3117 57)⟩,⟨⟨(R Z621 u5 5),Z4035,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1495,Z2424,Z3314⟩,⟨⟨(R u65 Z849 65),(R Z4107 u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,Z1600,Z2722,Z3589⟩,⟨Z1102,Z1905,(R Z2880 u64 64),Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3886,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u71 Z1169 71),Z2011,(R u57 Z2922 57)⟩,⟨⟨Z453,Z3969,Z453,Z453⟩,Z1363,Z2330,Z3187⟩,⟨⟨(R u7 Z710 7),Z4057,(R u7 Z710 7),(R u7 Z710 7)⟩,(R u90 Z1532 90),(R u57 Z2493 57),Z3385⟩,⟨⟨Z938,Z4131,Z938,Z938⟩,Z1655,Z2772,Z3658⟩⟩,⟨⟨⟨Z158,Z3914,Z158,Z158⟩,Z1199,(R u121 Z2096 121),(R u57 Z2954 57)⟩,⟨⟨Z515,(R Z3987 u100 100),Z515,Z515⟩,Z1411,Z2362,(R Z3236 u64 64)⟩,⟨⟨Z759,Z4074,Z759,Z759⟩,Z1554,Z2606,Z3471⟩,⟨⟨Z994,Z4149,Z994,Z994⟩,Z1732,Z2798,Z3754⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3932,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1226,(R Z2168 u122 122),(R u121 Z3041 121)⟩,⟨⟨Z574,(R Z4005 u100 100),Z574,Z574⟩,Z1437,Z2385,(R u124 Z3295 124)⟩,⟨⟨Z801,Z4093,Z801,Z801⟩,Z1577,Z2654,Z3525⟩,⟨Z1051,(R u37 Z1882 37),Z2832,Z3806⟩⟩,⟨⟨⟨(R u71 Z369 71),Z3951,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u121 Z1276 121),(R u44 Z2234 44),(R u121 Z3136 121)⟩,⟨⟨Z635,Z4039,Z635,Z635⟩,Z1499,(R u44 Z2436 44),Z3321⟩,⟨⟨Z865,(R Z4112 u100 100),Z865,Z865⟩,Z1606,(R u101 Z2742 101),Z3610⟩,⟨Z1111,(R u37 Z1912 37),Z2887,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3898,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u71 Z1175 71),Z2030,(R u57 Z2927 57)⟩,⟨⟨(R u90 Z472 90),Z3973,(R u90 Z472 90),(R u90 Z472 90)⟩,Z1367,Z2339,(R Z3205 u122 122)⟩,⟨⟨(R u7 Z720 7),Z4061,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1536,Z2562,Z3401⟩,⟨⟨Z947,Z4135,Z947,Z947⟩,(R u37 (R u1 Z1666 1) 37),Z2783,Z3668⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u100 100),Z3920,(R (R Z189 u66 66) u100 100),(R (R Z189 u66 66) u100 100)⟩,Z1205,(R u121 Z2109 121),(R u57 Z3012 57)⟩,⟨⟨Z529,Z3991,Z529,Z529⟩,(R u124 (R u90 Z1424 90) 124),Z2368,Z3247⟩,⟨⟨Z770,(R Z4079 u100 100),Z770,Z770⟩,Z1559,Z2619,Z3501⟩,⟨⟨Z1002,Z4154,Z1002,Z1002⟩,(R (R Z1761 u66 66) u100 100),Z2803,Z3763⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3938,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1233,(R Z2217 u108 108),(R u124 (R (R Z3101 u108 108) u122 122) 124)⟩,⟨⟨(R Z597 u108 108),Z4009,(R Z597 u108 108),(R Z597 u108 108)⟩,Z1447,Z2394,(R u124 Z3302 124)⟩,⟨⟨Z807,Z4099,Z807,Z807⟩,Z1585,Z2663,Z3534⟩,⟨(R Z1072 u69 69),(R u101 Z1891 101),Z2855,Z3823⟩⟩,⟨⟨⟨Z410,Z3955,Z410,Z410⟩,(R u90 Z1315 90),Z2276,(R u121 Z3143 121)⟩,⟨⟨Z675,Z4043,Z675,Z675⟩,Z1504,(R u44 Z2446 44),Z3327⟩,⟨⟨Z877,Z4116,Z877,Z877⟩,Z1617,Z2754,Z3616⟩,⟨(R Z1127 u82 82),(R u101 Z1936 101),(R Z2907 u116 116),Z3873⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3902,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1187,Z2053,(R u121 Z2937 121)⟩,⟨⟨Z479,Z3978,Z479,Z479⟩,Z1389,Z2345,(R Z3210 u122 122)⟩,⟨⟨(R u71 Z739 71),Z4066,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1540,Z2566,Z3425⟩,⟨⟨Z958,Z4140,Z958,Z958⟩,(R u101 (R u65 Z1692 65) 101),Z2790,Z3691⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3924,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1213,Z2142,(R u124 (R u121 Z3027 121) 124)⟩,⟨⟨Z541,Z3995,Z541,Z541⟩,(R u124 Z1429 124),Z2373,Z3259⟩,⟨⟨Z775,Z4085,Z775,Z775⟩,Z1564,(R (R Z2643 u113 113) u116 116),Z3509⟩,⟨⟨(R (R Z1022 u82 82) u116 116),Z4160,(R (R Z1022 u82 82) u116 116),(R (R Z1022 u82 82) u116 116)⟩,Z1791,Z2808,Z3780⟩⟩,⟨⟨⟨Z334,Z3943,Z334,Z334⟩,(R u57 Z1251 57),(R Z2221 u108 108),(R u57 Z3106 57)⟩,⟨⟨Z605,Z4013,Z605,Z605⟩,Z1473,Z2409,Z3306⟩,⟨⟨(R u1 Z817 1),(R Z4103 u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,Z1594,(R u37 Z2706 37),Z3575⟩,⟨Z1077,(R u101 Z1898 101),Z2862,Z3828⟩⟩,⟨⟨⟨(R u65 Z422 65),Z3960,(R u65 Z422 65),(R u65 Z422 65)⟩,(R (R u90 Z1337 90) u122 122),(R u101 Z2304 101),Z3155⟩,⟨⟨Z699,Z4048,Z699,Z699⟩,Z1514,Z2464,Z3341⟩,⟨⟨(R Z889 u26 26),Z4120,(R Z889 u26 26),(R Z889 u26 26)⟩,(R Z1630 u64 64),Z2762,Z3620⟩,⟨(R u7 Z1141 7),(R u37 (R u7 Z1962 7) 37),(R Z2911 u116 116),Z3877⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3882,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u71 Z1161 71),(R u101 (R u71 Z1997 71) 101),(R u57 Z2919 57)⟩,⟨⟨Z441,Z3966,Z441,Z441⟩,Z1342,(R u101 Z2317 101),(R Z3182 u64 64)⟩,⟨⟨Z704,Z4054,Z704,Z704⟩,Z1528,(R Z2486 u108 108),Z3375⟩,⟨⟨Z926,Z4125,Z926,Z926⟩,Z1641,Z2768,Z3651⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3909,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1196,(R u57 Z2070 57),(R (R u121 (R Z2945 u113 113) 121) u122 122)⟩,⟨⟨Z496,Z3984,Z496,Z496⟩,Z1399,Z2356,(R Z3233 u64 64)⟩,⟨⟨(R u71 Z749 71),Z4071,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1546,(R (R (R (R Z2591 u82 82) u113 113) u116 116) u122 122),Z3452⟩,⟨⟨Z971,Z4146,Z971,Z971⟩,Z1726,Z2795,Z3739⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3929,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1223,(R (R Z2164 u108 108) u122 122),(R u121 Z3038 121)⟩,⟨⟨(R u44 Z564 44),Z4002,(R u44 Z564 44),(R u44 Z564 44)⟩,(R u90 Z1434 90),Z2379,(R u124 Z3291 124)⟩,⟨⟨Z794,Z4090,Z794,Z794⟩,Z1571,Z2650,Z3517⟩,⟨(R Z1046 u5 5),Z1831,Z2817,Z3789⟩⟩,⟨⟨⟨(R u71 Z366 71),(R Z3948 u100 100),(R u71 Z366 71),(R u71 Z366 71)⟩,(R u121 (R u90 Z1270 90) 121),(R u44 Z2228 44),(R u57 Z3118 57)⟩,⟨⟨Z628,Z4036,Z628,Z628⟩,Z1496,Z2430,Z3317⟩,⟨⟨(R u65 Z851 65),(R Z4108 u100 100),(R u65 Z851 65),(R u65 Z851 65)⟩,Z1603,(R u101 Z2729 101),Z3591⟩,⟨Z1104,(R u37 Z1906 37),(R Z2881 u64 64),Z3835⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z3895,(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,(R u71 Z1171 71),Z2023,(R u57 Z2923 57)⟩,⟨⟨Z458,Z3970,Z458,Z458⟩,Z1364,Z2332,Z3198⟩,⟨⟨(R u7 Z713 7),Z4058,(R u7 Z713 7),(R u7 Z713 7)⟩,(R u90 Z1533 90),(R u57 Z2497 57),Z3386⟩,⟨⟨Z940,Z4132,Z940,Z940⟩,Z1657,Z2776,Z3663⟩⟩,⟨⟨⟨Z161,(R Z3915 u100 100),Z161,Z161⟩,Z1200,(R u121 Z2100 121),Z2999⟩,⟨⟨Z522,Z3988,Z522,Z522⟩,(R u90 Z1421 90),Z2365,Z3239⟩,⟨⟨Z761,Z4075,Z761,Z761⟩,Z1556,Z2615,Z3475⟩,⟨⟨Z995,Z4151,Z995,Z995⟩,Z1734,Z2799,Z3756⟩⟩,⟨⟨⟨(R u71 Z322 71),Z3935,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1229,(R (R Z2169 u108 108) u122 122),(R u124 Z3085 124)⟩,⟨⟨Z577,Z4006,Z577,Z577⟩,(R u124 Z1438 124),Z2386,(R u124 Z3296 124)⟩,⟨⟨Z802,Z4094,Z802,Z802⟩,Z1581,Z2657,Z3528⟩,⟨Z1054,(R u37 (R Z1888 u5 5) 37),Z2833,Z3816⟩⟩,⟨⟨⟨(R u1 Z398 1),Z3952,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u121 Z1277 121),(R u44 Z2236 44),(R u121 Z3137 121)⟩,⟨⟨Z644,Z4040,Z644,Z644⟩,Z1500,Z2437,Z3322⟩,⟨⟨Z868,(R Z4113 u100 100),Z868,Z868⟩,Z1607,(R u101 Z2746 101),Z3613⟩,⟨Z1117,(R u37 Z1913 37),Z2888,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3899,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1182,Z2031,(R u57 Z2928 57)⟩,⟨⟨Z473,Z3974,Z473,Z473⟩,Z1372,Z2341,(R Z3206 u122 122)⟩,⟨⟨(R u7 Z723 7),Z4063,(R u7 Z723 7),(R u7 Z723 7)⟩,(R u90 Z1537 90),Z2563,Z3405⟩,⟨⟨Z948,Z4136,Z948,Z948⟩,(R u37 (R u1 Z1672 1) 37),Z2784,Z3670⟩⟩,⟨⟨⟨Z261,Z3921,Z261,Z261⟩,Z1209,Z2112,(R u57 Z3014 57)⟩,⟨⟨Z535,Z3992,Z535,Z535⟩,Z1425,Z2369,Z3256⟩,⟨⟨Z771,(R Z4080 u100 100),Z771,Z771⟩,Z1560,Z2620,Z3505⟩,⟨⟨(R Z1017 u82 82),Z4156,(R Z1017 u82 82),(R Z1017 u82 82)⟩,Z1765,Z2804,Z3775⟩⟩,⟨⟨⟨(R u71 Z331 71),Z3939,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1235,(R Z2218 u108 108),(R u124 (R (R (R Z3102 u108 108) u116 116) u122 122) 124)⟩,⟨⟨(R Z598 u108 108),Z4010,(R Z598 u108 108),(R Z598 u108 108)⟩,Z1469,Z2401,(R u124 Z3303 124)⟩,⟨⟨Z810,Z4100,Z810,Z810⟩,Z1590,Z2666,Z3545⟩,⟨(R Z1073 u69 69),(R u101 Z1892 101),Z2856,Z3825⟩⟩,⟨⟨⟨(R u65 Z415 65),Z3956,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u90 Z1317 90),(R u37 Z2278 37),(R u121 Z3144 121)⟩,⟨⟨Z678,Z4044,Z678,Z678⟩,Z1508,Z2450,Z3328⟩,⟨⟨Z880,Z4117,Z880,Z880⟩,Z1627,Z2755,Z3617⟩,⟨(R Z1128 u82 82),(R u101 Z1937 101),(R Z2908 u116 116),Z3874⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3905,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1191,Z2057,(R u121 Z2938 121)⟩,⟨⟨(R u90 Z482 90),Z3979,(R u90 Z482 90),(R u90 Z482 90)⟩,Z1390,Z2346,Z3211⟩,⟨⟨(R u71 Z742 71),(R Z4067 u100 100),(R u71 Z742 71),(R u71 Z742 71)⟩,Z1541,Z2567,Z3427⟩,⟨⟨Z964,Z4141,Z964,Z964⟩,(R u101 (R u65 Z1698 65) 101),Z2791,Z3696⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3925,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1219,Z2148,(R u124 (R u121 Z3028 121) 124)⟩,⟨⟨Z545,Z3997,Z545,Z545⟩,(R u124 Z1430 124),Z2374,Z3260⟩,⟨⟨Z777,Z4086,Z777,Z777⟩,Z1565,(R (R Z2644 u113 113) u116 116),Z3510⟩,⟨⟨Z1023,Z4161,Z1023,Z1023⟩,(R Z1813 u100 100),Z2810,Z3783⟩⟩,⟨⟨⟨(R u7 Z335 7),Z3944,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u57 Z1253 57),Z2222,(R u57 Z3110 57)⟩,⟨⟨Z606,Z4015,Z606,Z606⟩,Z1475,Z2411,(R u124 Z3307 124)⟩,⟨⟨(R u1 Z819 1),(R Z4104 u100 100),(R u1 Z819 1),(R u1 Z819 1)⟩,Z1595,(R u37 Z2710 37),Z3577⟩,⟨Z1087,(R u101 Z1899 101),Z2863,Z3829⟩⟩,⟨⟨⟨(R u65 Z424 65),Z3961,(R u65 Z424 65),(R u65 Z424 65)⟩,(R (R u90 (R Z1338 u82 82) 90) u122 122),(R u101 Z2307 101),Z3158⟩,⟨⟨Z700,Z4049,Z700,Z700⟩,Z1515,Z2465,Z3351⟩,⟨⟨Z917,Z4121,Z917,Z917⟩,(R Z1631 u64 64),Z2764,Z3632⟩,⟨(R u7 Z1145 7),(R u37 (R u7 Z1971 7) 37),(R u57 Z2914 57),Z3878⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3883,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u71 Z1163 71),(R u101 (R u71 Z1999 71) 101),(R u57 Z2920 57)⟩,⟨⟨Z444,Z3967,Z444,Z444⟩,Z1355,Z2325,(R Z3184 u64 64)⟩,⟨⟨Z705,Z4055,Z705,Z705⟩,Z1530,(R Z2487 u108 108),Z3382⟩,⟨⟨Z932,Z4129,Z932,Z932⟩,Z1653,Z2770,Z3652⟩⟩,⟨⟨⟨Z155,Z3910,Z155,Z155⟩,Z1197,(R u57 Z2074 57),(R u57 Z2951 57)⟩,⟨⟨Z499,Z3985,Z499,Z499⟩,Z1400,Z2358,(R Z3234 u64 64)⟩,⟨⟨(R u71 Z751 71),Z4072,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1550,(R (R (R Z2592 u82 82) u113 113) u122 122),Z3458⟩,⟨⟨Z977,Z4147,Z977,Z977⟩,Z1728,Z2796,Z3746⟩⟩,⟨⟨⟨(R u71 Z319 71),Z3930,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1224,(R (R Z2166 u108 108) u122 122),(R u121 Z3039 121)⟩,⟨⟨Z567,Z4003,Z567,Z567⟩,(R u124 (R u90 Z1435 90) 124),Z2381,Z3292⟩,⟨⟨Z796,Z4091,Z796,Z796⟩,Z1572,Z2651,Z3519⟩,⟨(R Z1049 u5 5),(R u44 Z1836 44),Z2824,Z3792⟩⟩,⟨⟨⟨(R u71 Z367 71),Z3949,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u121 (R u90 Z1271 90) 121),(R u44 Z2230 44),(R u57 Z3124 57)⟩,⟨⟨Z629,Z4037,Z629,Z629⟩,Z1497,Z2432,Z3318⟩,⟨⟨(R u65 Z854 65),(R Z4109 u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,Z1604,(R u101 Z2734 101),Z3593⟩,⟨Z1105,(R u37 Z1907 37),(R Z2884 u64 64),Z3837⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3896,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u71 Z1172 71),Z2025,(R u57 Z2925 57)⟩,⟨⟨(R u90 Z469 90),Z3971,(R u90 Z469 90),(R u90 Z469 90)⟩,Z1365,Z2333,Z3199⟩,⟨⟨(R u7 Z714 7),Z4059,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1534,(R u57 Z2499 57),Z3388⟩,⟨⟨Z943,Z4133,Z943,Z943⟩,Z1658,Z2780,Z3665⟩⟩,⟨⟨⟨Z163,(R Z3916 u100 100),Z163,Z163⟩,Z1201,(R u121 Z2102 121),(R u57 Z3010 57)⟩,⟨⟨Z523,Z3989,Z523,Z523⟩,(R u90 Z1422 90),Z2366,Z3240⟩,⟨⟨Z764,Z4077,Z764,Z764⟩,Z1557,Z2616,Z3477⟩,⟨⟨Z996,Z4152,Z996,Z996⟩,Z1755,Z2800,Z3757⟩⟩,⟨⟨⟨(R u71 Z327 71),Z3936,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1231,Z2170,(R u124 (R (R (R Z3099 u108 108) u116 116) u122 122) 124)⟩,⟨⟨(R Z595 u108 108),Z4007,(R Z595 u108 108),(R Z595 u108 108)⟩,(R u124 Z1439 124),Z2388,(R u124 Z3297 124)⟩,⟨⟨Z803,Z4095,Z803,Z803⟩,Z1582,Z2659,Z3530⟩,⟨Z1056,(R u101 Z1889 101),Z2837,Z3820⟩⟩,⟨⟨⟨(R u1 Z404 1),Z3953,(R u1 Z404 1),(R u1 Z404 1)⟩,(R u121 Z1279 121),(R u44 Z2238 44),(R u121 Z3138 121)⟩,⟨⟨(R Z647 u69 69),Z4041,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1502,(R u44 Z2440 44),Z3324⟩,⟨⟨Z871,Z4114,Z871,Z871⟩,Z1611,(R Z2748 u113 113),Z3614⟩,⟨(R Z1123 u82 82),(R u101 Z1932 101),Z2900,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3900,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1184,Z2033,(R u57 Z2929 57)⟩,⟨⟨(R u90 Z476 90),Z3975,(R u90 Z476 90),(R u90 Z476 90)⟩,Z1384,Z2342,(R Z3207 u122 122)⟩,⟨⟨(R u7 Z725 7),Z4064,(R u7 Z725 7),(R u7 Z725 7)⟩,(R u90 Z1538 90),Z2564,Z3408⟩,⟨⟨Z952,Z4138,Z952,Z952⟩,(R u37 (R u1 Z1677 1) 37),Z2786,Z3689⟩⟩,⟨⟨⟨Z264,Z3922,Z264,Z264⟩,Z1210,Z2117,(R u57 Z3015 57)⟩,⟨⟨Z538,Z3993,Z538,Z538⟩,(R u124 Z1427 124),Z2371,Z3257⟩,⟨⟨Z772,Z4082,Z772,Z772⟩,Z1562,(R (R Z2641 u113 113) u116 116),Z3506⟩,⟨⟨(R (R Z1018 u82 82) u116 116),Z4157,(R (R Z1018 u82 82) u116 116),(R (R Z1018 u82 82) u116 116)⟩,Z1773,Z2806,Z3776⟩⟩,⟨⟨⟨(R u71 Z332 71),Z3940,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u57 Z1248 57),(R Z2219 u108 108),(R u124 (R (R (R Z3104 u108 108) u116 116) u122 122) 124)⟩,⟨⟨Z599,Z4011,Z599,Z599⟩,Z1470,Z2404,Z3304⟩,⟨⟨Z811,Z4101,Z811,Z811⟩,Z1591,Z2700,Z3572⟩,⟨(R Z1075 u69 69),(R u101 Z1895 101),Z2858,Z3826⟩⟩,⟨⟨⟨(R u65 Z418 65),Z3958,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u90 Z1326 90),(R u37 Z2291 37),(R u121 Z3149 121)⟩,⟨⟨Z685,Z4045,Z685,Z685⟩,Z1509,(R u44 Z2453 44),Z3335⟩,⟨⟨Z883,Z4118,Z883,Z883⟩,(R Z1628 u64 64),Z2758,Z3618⟩,⟨(R u7 Z1135 7),(R u101 Z1938 101),Z2909,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3906,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1193,(R Z2059 u100 100),(R u121 Z2940 121)⟩,⟨⟨(R u90 Z485 90),Z3980,(R u90 Z485 90),(R u90 Z485 90)⟩,Z1391,Z2348,Z3225⟩,⟨⟨(R u71 Z745 71),Z4068,(R u71 Z745 71),(R u71 Z745 71)⟩,(R u90 Z1543 90),(R (R (R Z2588 u113 113) u116 116) u122 122),Z3434⟩,⟨⟨Z968,Z4142,Z968,Z968⟩,(R u101 (R u65 Z1703 65) 101),Z2792,Z3708⟩⟩,⟨⟨⟨Z287,Z3926,Z287,Z287⟩,Z1220,Z2150,(R u124 (R u121 Z3029 121) 124)⟩,⟨⟨Z546,Z3998,Z546,Z546⟩,(R u90 Z1431 90),Z2375,Z3261⟩,⟨⟨Z778,Z4087,Z778,Z778⟩,Z1566,(R Z2645 u116 116),Z3512⟩,⟨⟨Z1025,Z4163,Z1025,Z1025⟩,(R Z1814 u100 100),Z2811,Z3784⟩⟩,⟨⟨⟨(R u7 Z338 7),Z3945,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u57 Z1254 57),(R u44 Z2224 44),(R u57 Z3111 57)⟩,⟨⟨Z609,Z4016,Z609,Z609⟩,Z1483,Z2414,(R u124 Z3308 124)⟩,⟨⟨(R u1 Z823 1),(R Z4105 u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,Z1597,(R u37 Z2712 37),Z3578⟩,⟨Z1094,(R u101 Z1901 101),Z2869,Z3830⟩⟩,⟨⟨⟨(R u65 Z427 65),Z3963,(R u65 Z427 65),(R u65 Z427 65)⟩,(R (R u90 (R Z1339 u82 82) 90) u122 122),(R u101 Z2310 101),(R Z3179 u64 64)⟩,⟨⟨Z701,Z4050,Z701,Z701⟩,Z1516,(R Z2482 u108 108),Z3352⟩,⟨⟨Z919,Z4122,Z919,Z919⟩,(R Z1632 u64 64),Z2765,Z3633⟩,⟨(R u7 Z1146 7),(R u37 (R u7 Z1973 7) 37),(R u57 Z2915 57),Z3879⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
