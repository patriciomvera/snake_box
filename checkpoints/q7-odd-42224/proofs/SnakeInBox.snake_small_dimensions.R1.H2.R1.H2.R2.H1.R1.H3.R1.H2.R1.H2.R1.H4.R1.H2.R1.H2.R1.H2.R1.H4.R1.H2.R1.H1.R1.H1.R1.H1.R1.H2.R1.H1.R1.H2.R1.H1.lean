import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2296177 : Store4 := (node (node (node (node (node (lf 141839281831940) (lf 31339772813337) (lf 16577650871) (lf 141839281831940)) (node (lf 17044108140563) (lf 12953452704) (lf 3506485) (lf 17044108140563)) (node (lf 88521357631641) (lf 14564384921) (lf 3391869) (lf 88521357631641)) (node (lf 4228243495) (lf 195720318058532) (lf 123157785346106) (lf 4228243495))) (node (node (lf 9731907717) (lf 3959791645) (lf 2072701) (lf 9731907717)) (node (lf 1253401) (lf 14832771277) (lf 3211591) (lf 1253401)) (node (lf 2885984291) (lf 53332555767837) (lf 100065759117336) (lf 2885984291)) (node (lf 4362477613) (lf 892973) (lf 138552827412566) (lf 4362477613))) (node (node (lf 5435957257) (lf 69823350956079) (lf 1148555360443547838) (lf 5435957257)) (node (lf 102814874558611) (lf 14698586323) (lf 3440993) (lf 102814874558611)) (node (lf 1368103) (lf 8265136760400524181660) (lf 123155772080156) (lf 1368103)) (node (lf 3959873587) (lf 202317522370640) (lf 3959873587) (lf 3959873587))) (node (node (lf 86321931657363) (lf 105015911309471) (lf 3244303) (lf 86321931657363)) (node (lf 10805829787) (lf 1761367) (lf 3391851) (lf 10805829787)) (node (lf 129205167038635) (lf 53332555735073) (lf 1474612) (lf 129205167038635)) (node (lf 11363446580124630417428) (lf 2056371) (lf 11363446580124630417428) (lf 11363446580124630417428)))) (node (node (node (lf 1089541) (lf 855786745484361882) (lf 8389615707) (lf 1089541)) (node (lf 47832446984211) (lf 1459212463857246212) (lf 3473719) (lf 47832446984211)) (node (lf 88521223381137) (lf 1008925627905638552) (lf 3506557) (lf 88521223381137)) (node (lf 11879702699) (lf 13355992209000642732074) (lf 117660629778496) (lf 11879702699))) (node (node (lf 95117487743109) (lf 4362510365) (lf 16980590812) (lf 95117487743109)) (node (lf 84122774184073) (lf 15906611405) (lf 3244363) (lf 84122774184073)) (node (lf 8338730055520019054755) (lf 123709890977949) (lf 117657945423896) (lf 8338730055520019054755)) (node (lf 11879702701) (lf 139104127393965) (lf 139654889193596) (lf 11879702701))) (node (node (lf 14026940553) (lf 69823216672799) (lf 3195139) (lf 14026940553)) (node (lf 981886983952621714) (lf 1744981) (lf 3375461) (lf 981886983952621714)) (node (lf 12282355879) (lf 69825498701855) (lf 100067101294636) (lf 12282355879)) (node (lf 12148170915) (lf 202317387923504) (lf 12148170915) (lf 12148170915))) (node (node (lf 117110136283283) (lf 140200551833775) (lf 3408153) (lf 117110136283283)) (node (lf 10671579287) (lf 1108007568621101266) (lf 3457393) (lf 10671579287)) (node (lf 3288703013) (lf 12986944727638820388896) (lf 138550545711156) (lf 3288703013)) (node (lf 12148048020) (lf 2023543) (lf 12148048020) (lf 12148048020)))) (node (node (node (lf 10000343173) (lf 1126002723126591642) (lf 17114833147) (lf 10000343173)) (node (lf 100615985504407) (lf 181426532859980) (lf 3350935) (lf 100615985504407)) (node (lf 123708011454621) (lf 16846151899) (lf 3408255) (lf 123708011454621)) (node (lf 11745452199) (lf 16040943787) (lf 1736788) (lf 11745452199))) (node (node (lf 253969) (lf 8389140509) (lf 69826438225983) (lf 253969)) (node (lf 119307280507017) (lf 6510223377) (lf 3424597) (lf 119307280507017)) (node (lf 3557072901) (lf 123709890928797) (lf 94568469331996) (lf 3557072901)) (node (lf 11879686289) (lf 8523735147) (lf 11879686289) (lf 11879686289))) (node (node (lf 10403094675) (lf 106115691405471) (lf 3350935) (lf 10403094675)) (node (lf 720662262378037388) (lf 12544200349672429731860) (lf 3506533) (lf 720662262378037388)) (node (lf 1450151) (lf 1144036915530088606) (lf 116559775957036) (lf 1450151)) (node (lf 12282388627) (lf 1007699) (lf 12282388627) (lf 12282388627))) (node (node (lf 99516071190661) (lf 9371806279240076607646) (lf 3522841) (lf 99516071190661)) (node (lf 14966579351) (lf 1108007568553951382) (lf 3391859) (lf 14966579351)) (node (lf 130303739076749) (lf 1013431976714764448) (lf 1490998) (lf 130303739076749)) (node (lf 93696104730989123407855638) (lf 974935) (lf 93696104730989123407855638) (lf 93696104730989123407855638)))) (node (node (node (lf 13221798021) (lf 8389140539) (lf 17114816731) (lf 13221798021)) (node (lf 819742003801809042) (lf 1679437) (lf 3473729) (lf 819742003801809042)) (node (lf 8264866511433774596240) (lf 53332555817045) (lf 3539327) (lf 8264866511433774596240)) (node (lf 16040583343) (lf 893035) (lf 2080894) (lf 16040583343))) (node (node (lf 11678236816) (lf 8388976669) (lf 14093884496544365527102) (lf 11678236816)) (node (lf 972861642219094152) (lf 6107603027) (lf 3424599) (lf 972861642219094152)) (node (lf 12148121765) (lf 139103053717709) (lf 105563585773596) (lf 12148121765)) (node (lf 3691421747) (lf 16040935598) (lf 3691421747) (lf 3691421747))) (node (node (lf 46730922074131) (lf 140200686117047) (lf 3178761) (lf 46730922074131)) (node (lf 4228128799) (lf 990910679573217428) (lf 3424615) (lf 4228128799)) (node (lf 1400875) (lf 53332690051105) (lf 139649520484396) (lf 1400875)) (node (lf 3557187621) (lf 2056439) (lf 3557187621) (lf 3557187621))) (node (node (lf 117110136348821) (lf 11806208975238511067168) (lf 3211569) (lf 117110136348821)) (node (lf 53328528777241) (lf 53332287348761) (lf 3449251) (lf 53328528777241)) (node (lf 1062946280693858444) (lf 15705333922) (lf 139650191573046) (lf 1062946280693858444)) (node (lf 1107986125593821334) (lf 2023639) (lf 1107986125593821334) (lf 1107986125593821334))))) (node (node (node (node (lf 1335429) (lf 35737953558553) (lf 2015448) (lf 1335429)) (node (lf 30238247673875) (lf 1613893) (lf 3522869) (lf 30238247673875)) (node (lf 106113677910173) (lf 15101272277) (lf 3416479) (lf 106113677910173)) (node (lf 7449468967) (lf 195720318058532) (lf 139650460008506) (lf 7449468967))) (node (node (lf 10268778629) (lf 8389091373) (lf 1711436586065690716) (lf 10268778629)) (node (lf 84628054252200188107210772) (lf 15906513101) (lf 3227975) (lf 84628054252200188107210772)) (node (lf 11208532131) (lf 68725987057741) (lf 102264782405656) (lf 11208532131)) (node (lf 3288702993) (lf 8389501005) (lf 139652339056726) (lf 3288702993))) (node (node (lf 5436219409) (lf 69823350956063) (lf 1148555359906676926) (lf 5436219409)) (node (lf 120409073885339) (lf 14295916691) (lf 3490145) (lf 120409073885339)) (node (lf 3691307043) (lf 1826911) (lf 138548935098396) (lf 3691307043)) (node (lf 3959840787) (lf 202317522370608) (lf 3959840787) (lf 3959840787))) (node (node (lf 99516071190675) (lf 140200551866551) (lf 3326223) (lf 99516071190675)) (node (lf 10805829783) (lf 103367511432038939215151126) (lf 3375473) (lf 10805829783)) (node (lf 1053937981860438178) (lf 12986944728738600517712) (lf 116560312827956) (lf 1053937981860438178)) (node (lf 12148162724) (lf 1859795) (lf 12148162724) (lf 12148162724)))) (node (node (node (lf 2483101701) (lf 1126004372998078634) (lf 8523833451) (lf 2483101701)) (node (lf 10256777044239291965458) (lf 14228750533) (lf 3506487) (lf 10256777044239291965458)) (node (lf 106113677893785) (lf 14967087323) (lf 3539325) (lf 106113677893785)) (node (lf 11879702695) (lf 16040960235) (lf 123158187999296) (lf 11879702695))) (node (node (lf 95118293082253) (lf 8389140533) (lf 139105000063196) (lf 95118293082253)) (node (lf 119307280507029) (lf 14832738445) (lf 3342667) (lf 119307280507029)) (node (lf 1351717) (lf 139103053766869) (lf 123155503644696) (lf 1351717)) (node (lf 106114751783085) (lf 138554371817676) (lf 106114751783085) (lf 106114751783085))) (node (node (lf 11879587985) (lf 96111964126363120197550110) (lf 3227907) (lf 11879587985)) (node (lf 1286173) (lf 51133264076869) (lf 3391845) (lf 1286173)) (node (lf 100067236438178) (lf 69825364418591) (lf 102266124582956) (lf 100067236438178)) (node (lf 12148170899) (lf 1007735) (lf 12148170899) (lf 12148170899))) (node (node (lf 86321931657349) (lf 140200551833759) (lf 3424537) (lf 86321931657349)) (node (lf 12819095707) (lf 999917878962176150) (lf 3482023) (lf 12819095707)) (node (lf 7315234853) (lf 123710025212121) (lf 139650057355316) (lf 7315234853)) (node (lf 1499191) (lf 1040503) (lf 1499191) (lf 1499191)))) (node (node (node (lf 11074084997) (lf 4362559541) (lf 16980599019) (lf 11074084997)) (node (lf 118209782161559) (lf 1794253) (lf 3375425) (lf 118209782161559)) (node (lf 106113677861009) (lf 14967070875) (lf 3441023) (lf 106113677861009)) (node (lf 12819226795) (lf 15772442795) (lf 1753174) (lf 12819226795))) (node (node (lf 148437157003280) (lf 3557138461) (lf 14093884496544902529118) (lf 148437157003280)) (node (lf 88520954912905) (lf 14027423888) (lf 3473749) (lf 88520954912905)) (node (lf 11611185315) (lf 139103322218701) (lf 98966515908636) (lf 11611185315)) (node (lf 106114751766673) (lf 1040495) (lf 106114751766673) (lf 106114751766673))) (node (node (lf 14161191059) (lf 140200686117051) (lf 3449251) (lf 14161191059)) (node (lf 990879889489084564) (lf 12544182333624451366932) (lf 3539301) (lf 990879889489084564)) (node (lf 1368201) (lf 1843297) (lf 117659287601196) (lf 1368201)) (node (lf 12550824099) (lf 1007667) (lf 12550824099) (lf 12550824099))) (node (node (lf 117108257235077) (lf 1581121) (lf 3195179) (lf 117108257235077)) (node (lf 14966841503) (lf 1777753) (lf 3424627) (lf 14966841503)) (node (lf 792728653582860428) (lf 1013431976714698912) (lf 117659958689846) (lf 792728653582860428)) (node (lf 855784546461073558) (lf 974903) (lf 855784546461073558) (lf 855784546461073558)))) (node (node (node (lf 7231862348606289805445) (lf 3959857197) (lf 17114816699) (lf 7231862348606289805445)) (node (lf 963857191877664914) (lf 5436448837) (lf 3506497) (lf 963857191877664914)) (node (lf 8265006124671624773776) (lf 68725987057755) (lf 85772107743256) (lf 8265006124671624773776)) (node (lf 1450033) (lf 8389501035) (lf 138552693194836) (lf 1450033))) (node (node (lf 1187857) (lf 1564735) (lf 14093884494345342271550) (lf 1187857)) (node (lf 972865490711134344) (lf 5704933395) (lf 3490135) (lf 972865490711134344)) (node (lf 11611185285) (lf 139103053717661) (lf 1277980) (lf 11611185285)) (node (lf 3959857203) (lf 7449976881) (lf 3959857203) (lf 3959857203))) (node (node (lf 46732801122323) (lf 140200686117039) (lf 3211529) (lf 46732801122323)) (node (lf 6375612447) (lf 972894631594852500) (lf 3457383) (lf 6375612447)) (node (lf 10994520702001000833058) (lf 53332690018385) (lf 100067638165556) (lf 10994520702001000833058)) (node (lf 29140480991253) (lf 2023635) (lf 29140480991253) (lf 29140480991253))) (node (node (lf 117110136283269) (lf 106115624206496) (lf 3375413) (lf 117110136283269)) (node (lf 53330676293661) (lf 53332287332377) (lf 3187075) (lf 53330676293661)) (node (lf 3288719399) (lf 7315431461) (lf 1523770) (lf 3288719399)) (node (lf 1107989974220062870) (lf 2023607) (lf 1107989974220062870) (lf 1107989974220062870))))) (node (node (node (node (lf 1335443) (lf 35737953542169) (lf 2056315) (lf 1335443)) (node (lf 30238650343447) (lf 5704884293) (lf 3359031) (lf 30238650343447)) (node (lf 106113677910169) (lf 14564368537) (lf 3441021) (lf 106113677910169)) (node (lf 7449600047) (lf 196820501119046) (lf 1572928) (lf 7449600047))) (node (node (lf 10268844169) (lf 8389091357) (lf 139105000063196) (lf 10268844169)) (node (lf 84628054252200188107194376) (lf 14832738501) (lf 3342663) (lf 84628054252200188107194376)) (node (lf 11476967587) (lf 68725987057693) (lf 105563317338136) (lf 11476967587)) (node (lf 4362477585) (lf 8389501005) (lf 138553498501216) (lf 4362477585))) (node (node (lf 10805715085) (lf 69823216705591) (lf 1148553160883421374) (lf 10805715085)) (node (lf 120409073868947) (lf 14698602707) (lf 3514795) (lf 120409073868947)) (node (lf 3691372583) (lf 69825498701915) (lf 139648446742556) (lf 3691372583)) (node (lf 12282405043) (lf 1657385143260282928) (lf 12282405043) (lf 12282405043))) (node (node (lf 117108257235091) (lf 140200551866543) (lf 3211543) (lf 117108257235091)) (node (lf 12819112095) (lf 119311441748119) (lf 3408241) (lf 12819112095)) (node (lf 1417261) (lf 12986944728738600517664) (lf 117659824472116) (lf 1417261)) (node (lf 12148162708) (lf 1728691) (lf 12148162708) (lf 12148162708)))) (node (node (node (lf 4630585349) (lf 1126004372998078618) (lf 8523833435) (lf 4630585349)) (node (lf 100615582834835) (lf 13691822212) (lf 3522871) (lf 100615582834835)) (node (lf 123705863938201) (lf 16846135515) (lf 3359103) (lf 123705863938201)) (node (lf 12819243183) (lf 15906726115) (lf 138551351017536) (lf 12819243183))) (node (node (lf 95118293049477) (lf 4362444829) (lf 16980476124) (lf 95118293049477)) (node (lf 88520954929289) (lf 15906480269) (lf 3375445) (lf 88520954929289)) (node (lf 3557072931) (lf 139103053766813) (lf 138548666662936) (lf 3557072931)) (node (lf 12953460911) (lf 130307833036972) (lf 12953460911) (lf 12953460911))) (node (node (lf 7674638256168252833928) (lf 106115691405495) (lf 3252619) (lf 7674638256168252833928)) (node (lf 121506572230805) (lf 51132995510293) (lf 3424613) (lf 121506572230805)) (node (lf 11208532105) (lf 140202699612375) (lf 105564659515436) (lf 11208532105)) (node (lf 12550856883) (lf 974931) (lf 12550856883) (lf 12550856883))) (node (node (lf 99516339658901) (lf 9371810785588751483038) (lf 3473689) (lf 99516339658901)) (node (lf 14966579355) (lf 1108004270019068054) (lf 3539313) (lf 14966579355)) (node (lf 97318390292645) (lf 123710025212065) (lf 102266795671606) (lf 97318390292645)) (node (lf 34638307581975) (lf 8523800663) (lf 34638307581975) (lf 34638307581975)))) (node (node (node (lf 11074183301) (lf 4362559533) (lf 16980599003) (lf 11074183301)) (node (lf 118209782145171) (lf 1925339) (lf 3408193) (lf 118209782145171)) (node (lf 123708011454617) (lf 9224371956933029675162) (lf 3473791) (lf 123708011454617)) (node (lf 16040452267) (lf 9224444023324234498218) (lf 1835104) (lf 16040452267))) (node (node (lf 1302673) (lf 8389042221) (lf 14093884496544902529086) (lf 1302673)) (node (lf 720660063086346376) (lf 1728595) (lf 3490133) (lf 720660063086346376)) (node (lf 12148056227) (lf 123709890863261) (lf 100066027552796) (lf 12148056227)) (node (lf 12953460881) (lf 909359) (lf 12953460881) (lf 12953460881))) (node (node (lf 10403111059) (lf 106115691372719) (lf 3514795) (lf 10403111059)) (node (lf 990879889489084556) (lf 12544200349672429617172) (lf 3359079) (lf 990879889489084556)) (node (lf 1351817) (lf 53332690051161) (lf 123156845821996) (lf 1351817)) (node (lf 12550824083) (lf 679987) (lf 12550824083) (lf 12550824083))) (node (node (lf 117110136316053) (lf 4362592305) (lf 3457327) (lf 117110136316053)) (node (lf 1318945) (lf 53332287348821) (lf 3539315) (lf 1318945)) (node (lf 1062946280693907596) (lf 1013431976446263456) (lf 123157516910646) (lf 1062946280693907596)) (node (lf 1107989974220161190) (lf 7986667575) (lf 1107989974220161190) (lf 1107989974220161190)))) (node (node (node (lf 1122313) (lf 3959857181) (lf 16846250171) (lf 1122313)) (node (lf 963870386017198226) (lf 6241787981) (lf 3522881) (lf 963870386017198226)) (node (lf 8265006124671624741008) (lf 53332555767885) (lf 94568200896536) (lf 8265006124671624741008)) (node (lf 3288719405) (lf 1024109) (lf 139652204838996) (lf 3288719405))) (node (node (lf 2214731785) (lf 69823350956091) (lf 1148555360443678942) (lf 2214731785)) (node (lf 972865490711117960) (lf 5839151123) (lf 3375457) (lf 972865490711117960)) (node (lf 12148056197) (lf 139103053652125) (lf 116558702215196) (lf 12148056197)) (node (lf 3557187619) (lf 7449747505) (lf 3557187619) (lf 3557187619))) (node (node (lf 46732801155093) (lf 140200686117023) (lf 3162383) (lf 46732801155093)) (node (lf 4228112407) (lf 990909030104334484) (lf 3506535) (lf 4228112407)) (node (lf 102816082665643) (lf 53332689952801) (lf 102266661453876) (lf 102816082665643)) (node (lf 3825639461) (lf 2023603) (lf 3825639461) (lf 3825639461))) (node (node (lf 7822122132367603810436) (lf 12953567408) (lf 3391797) (lf 7822122132367603810436)) (node (lf 53328528744465) (lf 14564384981) (lf 3219847) (lf 53328528744465)) (node (lf 4228259887) (lf 23891640388) (lf 116560715481146) (lf 4228259887)) (node (lf 9076653868811560468630) (lf 17114783959) (lf 9076653868811560468630) (lf 9076653868811560468630))))) (node (node (node (node (lf 10872832132) (lf 1531963) (lf 8523849851) (lf 10872832132)) (node (lf 47832447000599) (lf 5704818693) (lf 3424567) (lf 47832447000599)) (node (lf 123708011454623) (lf 15101272217) (lf 3473789) (lf 123708011454623)) (node (lf 91277957943850287122169894) (lf 196820501119014) (lf 116561118134336) (lf 91277957943850287122169894))) (node (node (lf 83572548509828) (lf 4362510381) (lf 16980590828) (lf 83572548509828)) (node (lf 88520954929301) (lf 15906480325) (lf 3195211) (lf 88520954929301)) (node (lf 11476983971) (lf 139103322218715) (lf 1245208) (lf 11476983971)) (node (lf 11215908654132681342992) (lf 139104127639725) (lf 139653010145376) (lf 11215908654132681342992))) (node (node (lf 10805715081) (lf 69823216672815) (lf 3162371) (lf 10805715081)) (node (lf 981871590655615122) (lf 14430134419) (lf 3539297) (lf 981871590655615122)) (node (lf 12282290339) (lf 69825498701911) (lf 98967589650476) (lf 12282290339)) (node (lf 12550840499) (lf 202317522141232) (lf 12550840499) (lf 12550840499))) (node (node (lf 99516339626131) (lf 140200551866527) (lf 3375385) (lf 99516339626131)) (node (lf 14966595743) (lf 122610110881943) (lf 3441009) (lf 14966595743)) (node (lf 26941055131685) (lf 12986944728738332016672) (lf 123157382692916) (lf 26941055131685)) (node (lf 99517749035156) (lf 1126035161941164210) (lf 99517749035156) (lf 99517749035156)))) (node (node (node (lf 4630814725) (lf 1126004372998013082) (lf 8523833403) (lf 4630814725)) (node (lf 118207768879251) (lf 21878194247) (lf 3326271) (lf 118207768879251)) (node (lf 106113677893777) (lf 14832853147) (lf 3383707) (lf 106113677893777)) (node (lf 16040468655) (lf 15906726059) (lf 139650862661696) (lf 16040468655))) (node (node (lf 112711552966797) (lf 8389140525) (lf 2089087) (lf 112711552966797)) (node (lf 119307817394327) (lf 6510223437) (lf 3391829) (lf 119307817394327)) (node (lf 3557138469) (lf 139103322218709) (lf 139648178307096) (lf 3557138469)) (node (lf 12953460909) (lf 909419) (lf 12953460909) (lf 12953460909))) (node (node (lf 10134659219) (lf 106115691405487) (lf 3326211) (lf 10134659219)) (node (lf 121506840682637) (lf 12544200349672429731908) (lf 3457381) (lf 121506840682637)) (node (lf 1368229) (lf 1144037465621479582) (lf 1409068) (lf 1368229)) (node (lf 12282388643) (lf 974899) (lf 12282388643) (lf 12282388643))) (node (node (lf 117108525703317) (lf 9371810785588483047582) (lf 3490073) (lf 117108525703317)) (node (lf 12819095703) (lf 1108007568621101206) (lf 3359091) (lf 12819095703)) (node (lf 130303739125925) (lf 123710025179297) (lf 105565330604086) (lf 130303739125925)) (node (lf 93696104730989123407855654) (lf 8523800631) (lf 93696104730989123407855654) (lf 93696104730989123407855654)))) (node (node (node (lf 13221666949) (lf 4362559517) (lf 16980598971) (lf 13221666949)) (node (lf 118209782210711) (lf 15705260236) (lf 3440961) (lf 118209782210711)) (node (lf 123708011454609) (lf 1810525) (lf 3506559) (lf 123708011454609)) (node (lf 12819226791) (lf 1941613) (lf 2064508) (lf 12819226791))) (node (node (lf 1433745) (lf 8389042205) (lf 14093884496544902398014) (lf 1433745)) (node (lf 972865490711134356) (lf 5839167571) (lf 3359063) (lf 972865490711134356)) (node (lf 99517413499043) (lf 139103322218653) (lf 102265050841116) (lf 99517413499043)) (node (lf 1466419) (lf 8523735087) (lf 1466419) (lf 1466419))) (node (node (lf 1220629) (lf 106115691372703) (lf 3547567) (lf 1220629)) (node (lf 990879889489035404) (lf 990910679573217476) (lf 3408231) (lf 990879889489035404)) (node (lf 96768164659336) (lf 53332690051153) (lf 138550008840236) (lf 96768164659336)) (node (lf 1482805) (lf 1666398940255895602) (lf 1482805) (lf 1482805))) (node (node (lf 99516339626117) (lf 4362477601) (lf 3178801) (lf 99516339626117)) (node (lf 53330676293663) (lf 48934106603545) (lf 3252619) (lf 53330676293663)) (node (lf 1062944631225090188) (lf 15772442787) (lf 138550679928886) (lf 1062944631225090188)) (node (lf 1107989974220161174) (lf 2089207) (lf 1107989974220161174) (lf 1107989974220161174)))) (node (node (node (lf 145136608681988) (lf 8389091381) (lf 16846119099) (lf 145136608681988)) (node (lf 963870386419851410) (lf 7315529805) (lf 3195205) (lf 963870386419851410)) (node (lf 2617548835) (lf 68725987057749) (lf 98966247473176) (lf 2617548835)) (node (lf 4362477615) (lf 893005) (lf 123159664394326) (lf 4362477615))) (node (node (lf 3288473609) (lf 69823350956087) (lf 1148555360443678910) (lf 3288473609)) (node (lf 102815008792731) (lf 14430150867) (lf 3408225) (lf 102815008792731)) (node (lf 99517413499013) (lf 9298167940976811344076) (lf 117658213859356) (lf 99517413499013)) (node (lf 3557187603) (lf 7315529777) (lf 3557187603) (lf 3557187603))) (node (node (lf 46732801187861) (lf 105015911309487) (lf 3211535) (lf 46732801187861)) (node (lf 6375858207) (lf 990910679573102740) (lf 3359083) (lf 6375858207)) (node (lf 102815948431523) (lf 53332555800657) (lf 105565196386356) (lf 102815948431523)) (node (lf 3557072917) (lf 2056403) (lf 3557072917) (lf 3557072917))) (node (node (lf 1237015) (lf 12953567392) (lf 3424565) (lf 1237015)) (node (lf 53330676293657) (lf 15101272279) (lf 3375485) (lf 53330676293657)) (node (lf 7449485359) (lf 23891640356) (lf 117660227125306) (lf 7449485359)) (node (lf 35737953558581) (lf 17114783927) (lf 35737953558581) (lf 35737953558581))))))
set_option maxRecDepth 524288 in
private def p2296177 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x129a169c39f07320dec1488001057601641694641868610da124c07f0c81091e124824701d919a61e48669056203b234bc0670d2b01dc003431986320d92349c1c503c90a7614e829b05a91a4611d866681170d1c045461f856e0aec30f808a81b7036406d84368cd30f241e182af0cd11a3e1db843487071a1c1c18285094d11de1fc84768cef04fc0f4408787de021c1a386768d1b08f43374673827e04dc339468b87660fac219468986ce0ef41e5468787320dfa342c07f01451a0e15c831905a10f1e1e3835d07951a061d88399078519fe2e783c283fb01fc0fe4097812e0bb233ec241048600ca33dc40f047a184204dc1f503f203bc027809a8cf3153c29d85bd0ce519de15b82fb0c720b8c25b84668ceb132c1bf42e98bca0f0a04bc097069e0ba2339c067000d19c620786108cdf103c333466d838a078a335c319063a0a42334c3b1094d18461f686108ccf0fac1d984348ccb0d141a485da8cc70aec1684661875219761d382968c530c741b44625800e18360e5806703c9143e15785da8a070e5c1e444fd885210b4209841507520a5a27cc4f90a62085429b44f9842e08b42a544f7805605ca27ac3df05b10e6e0cf839b0bb513ce0d8860c89e306bc13d44eb82be196414b44e9883e0c52270c1d503a6001a262c1bd037e112a16ec2a9054e0b72187c4cf007202fc10440c5861e107c062849183a608420f8c1b903e10fd60dc81ee818b107c00380c503aa0842062c0c5000d0bde1fa82f680031244000448f8922123a251c4f70945129e27e84a6889313f4224449f89fa127a23ac4f908e911862818460889f140c22744bb898a12ea0c3c4eb030d137e27584e889b713ac26d43898a1e0e221ebc4f507ad11d627983d688c313c41eb438989be0e22227c4e10711061e23a8186806711840194001889e0002133c1cd04cd0bde17b865c828b0fcc0a2461b874e18a2304c1cd0c1117ce0e0861a8b970fec2e545bd839217ca1c8c1910b7906560ca8390819b0334312465f87660e1a32ec2b7010e0b8a30fc0010c3e1192224c449000100860108156831b012c0c644ef8a1e13ba32dc15f0415196620e820a8caf100404b81f68cab0f84220430d861a0c2c22042ab85520aac0ba42ef8276055a175c1cd083a0584105420f85d60f6c1774209841e0f841044653861a0c3c1064651856e0b42327c1f703ea02442fd425584ae095401c4445836a179a134c26904d600e2221c44507b2110a1c8c39102c51936099815f02e5192e282842289f700ac08480d6888f13ec22380008af30bb417782c5069d02ce1f98578804f06bc13e4011808e00440598026895708ac2c7429189560a42324c33b05b117ae0fc81f7032e17aa0a6c1f3029a079a313c41d0c4d191e18f82d08c8b0f44168444d810a020c226464383720782320c14103f118fe0f083d505a111de17f840288e3021c1fa81f0835706cc0d5803888d7069c23b803288bf13e4235445788ae11c2076c45f0065032607680c88c570ea4315463d882216622e9c5d306d1025604a81f8895312a4148463b8256078a31cc2fb01fe028a31bc3a106fd18d618084028c670c1c201463180ba0b4a056c0ad02ad18be1d4842c8c5b051c0fa462b805e05e2237c4c508dd18a60b08176896f143c25b4627839a0934106462580a2031e18780c68c47071c0f1418f8096063c01c462187660d1c1e5461f89fa112221dc03f007a09e221cc2b705c50f2e21d83cb08710f3e1e783d3086d187628284b189f212c230dc3ef048a07c2133c2670072186605f82610419099e0ae82668c2f0ecc1e044a7894e0a42133c25f041509961328267007118560af82108c27105c20d85a88be3073405f82610be1133e12784ce8c230d1c21b460f81c2083410885f581ca17d2306c1a90071182e13181f68c13052412f81f28c0f104c20a82968c0b089c109854a8c07143427f460184b6097401c45ff863e0da22fec24d03ed17ee0a480388bf308ac29645f7844e08ac2ab45f5832600e22f9c13703c5109615382a5084917c60fb83d9041917be0a381cf03f1134e269848303c117b612c83ff087d133e12880388967133c27584b28bd305242f4825503f70f740fd418d831a17ae07280388bd309540f945e7835a00e22f2c4e50997140c26545e3826a078a2f0c1cb00c60792239c4fd08e5133627c84cc8bbf0fec20145dd8a1a12f2242c0a3090a143c23343b5876a0ebc2edc0330522117c27e84a68bab0c0c2ea45d9867610a22ebc411084d175619782d88ba7126c261c4c5098514062808503097d174615f82ec8b9f14342714069839601a40f244d989f21362246c45709191436287850c8b9b01a42d745cb838a07da2e4c41707cd171e289848789f2121a2e2c2e30a2612e627c84b88907115c24145c3857e0ba2277c4ef07ad1176019801f08ba13ec22c45c1805605e2231c4a508a300cc22884628b7f0c941b245bd824e052a2d9c5b305a112d6180859288ab115425a45bb8a0614022dcc305080516de26484d58a1e13522dac50f090911360008033089213f422f444b80021134225449d88ae12722d9c495095f140c257447f80020a4422584f70951114e229847e88fb140c23e447788ba13ec23b45b18272078a2d7c135027a001a2d6c125000d16ae196833d052d05160a283b5070d) (ReplayFast.packedGroup 6 0x71c0f2441f8186107c27086148cb30174168405980b2198a32bc3b305d118de25785bb0dc91846257863e89231074248426d818608320c9c38f0cb104a607781f50252064c13644e9818613a226ec0250169091e1f7824688330bd426e435b87d60d6a1b3c41906cd09ae1ff826a862b0f3418a4367852a0d9a242c2010909021e101808689d7074c275426b84d61842010c1b10041183e01a860e812b100404a4627883a1b9a2f2c0d701a600b4060800687070ae415d8001094a0a44147838287af11c424683d68b7f01c409e81e68b6f058410844fd87ee16621dfc3a7084d0e261df838889b31834127c5e300ee001a092c24f042204940b142f7868e0bda1bdc24d039a07d2010c13b004109ee26c85130cdd097e10e857a83bb0e8417085e50c2d070e12a8657007103e60e6814904be07d204bc6fb06a610bc313856103ba165c2ef82f30bce14ec07c81c30b22025c2c9834704f612f42648365062e0b8427e854e85c304bc31b427b87660fac26a850d070e18840a0823b04f5070e2f3853b07660fac2ef82f306a60284164805d06120b8419081c3004e09ec2a78141025e0e841c385b706fd09ee1fd81f5039a15ec013821b0a9d070e1f5823b049a15ec207866f0a22145425784cb0386136c16a86830caa0a1c14784a1089204b41bd41dd885e0d4c13d8593012e164402e82fb063e077435f409787f60afc17e8191012e0a4c18582f98dba005c16b427b880e0be41a3827b07661ab213dc3fb0a2e130c2df821f0a7609ec2bd46ff83c6071c2bd40ef83f203bc0fa46fd8a5a08042bb46fb8ae208042b046f9827207a21dcc411088210f40cc83b88def053c33646bd835a09f21dcc6bd07710a96296822b0a3d0a3616d82d9054a0a32112c2250a711a962f186a48deb072c03381e68c5b161410185708c4f16141028560861f073c316427b839a09340fb81f50292051c13d81af036a00e418780e90c4e058a379c3eb07660e7437883c30476138c0fa84d50d7705041c343c587661aea1ddc397078903ee07d832107751bc6203839d0cfd1bae31185368bc707242f1407780ee1baa377c5e506fd1bb620b81c70419171629a860d0b8a072400386a50dd704f40f445c58a6a18340f181e5026a1a9226ec2b707e20d1c26e83b30282171235fc39d0a02134426684550a0a1b9213dc6bf04f513761d983ed070e137426c807f0a2607dc11d86208d830e4c0c981628a030e741bf43bd869210da1ddc6c106c90d8e203834706c61ab41de83bb0a010d8e28885170b76130c21183bf06c51a3e1ce84070d1d1ba61f5865e8d1f108c1f583b309fe13541c344dd868e0ecc1c384dd09b212ec289868f05c50e2628783bd071119061aa835f0b9d0d6e28384df09fe14341d9861706b610ca0fdc2370452163204ac1d1012907ce0fd81f2862b0ad41e8864106291b9e20f829687fb064c0cb8128858b10641fe82c48dcb191421140e3817a038c05c46e382fa0da41b2804301be00ca370c17f02f60e1a36fc12d08951afe087810300710f2601f80410791180612c83ff04fe09f4308818e86cf0c2c18686bf087900f6020803d06cd052e0d786010272078c0f4827d0392004412d814b02ad0e460ab839102e51b7615f82fd05b10e8e0f481e5039616ba1cdc1a507460e6a36dc07f05d9177621b85dd06c91b6628884cb06f919fe33383b30cfd1b5e1fb84028dab0fec2dc461181c6039c30846d382b60e22368c1bf08911b3e1db83b10bb516fe07c85be8d831b0425f4501884614041b1465587d60ecc1c246118caa07da2bcc69f04b2040c0d5827c890b12140f8448b877a143c2058434890f122c24384bb0a261842107c20f05da15e41f280f30cad17160fa81f9047601fc2e283ca813f02ec05e804f013d170e13c85c307891b2620586c88d9b09040cf82788d970ecc33383cb08161992364c40d0bb5007600e819b02ad1b1e20684328a1f0ac4287461185c60f4430846c587420f0a361c415065610a22a5c4fd0a951b0625782d08d7f096c1dc468f87a21ab22f3c6bf0d1e095408185e704f91afe08781b5050112ce0cc83b8859f0df425982ce8bab1afc181832f08060f6c16b85d5054e005a35fc427085a10542098333052d1af61c584268d7719fc35646b9826a001a35bc22b0432157229bc2190a6d170e26f849883230fe417e85c2824f064409346b58262078232dc1d30cb51aa60ea80c104190bde23886a905ed049e09381628d6704e431146b1827219b2357c01500f917f60e685fc8133038c04c4017802e0a3234ec1c503f118960e7849f83a2001a144c289093e116a2e7c4330b9e0f0229bc22b045e08c42ae854b0a6e1a7409f81370c491ab61f6834708651aae1fc82f1013203bc13f46a98976122a353c6250a611a9634a853489630bec18f84b1084519c60e281e68bff0bec15880fd0bfd0ed61e483c305620abc1da45c7848a070433885c708e11a8e18f84230a0a133435146738ce60792351c66d0d4304ac1bf469f84b209fa347c25504fd191e17d86468963141425882d48c0309fc14081b30c01070e0e182bb08c1091e25382470d1e176a1a5c4a90946176c1a5828e8d3b078c0f481cb03921a5234dc219043e157a34cc24508690ebe1d8843487330e8c21142c5858a0f9a1c1c3af07090dee3438383073e)) (q (ReplayFast.packedGroup 6 0x1382094c40f0af5046e0e380b98af2079205bc05709c102ae072826e8153071c2e44065805a0fc200cc28d00320b6a025c5990156012c032820f0b2a164c1fd8591038a1062032c1c50152019403940a9804601d40f381350cae0a32039c07503ce16fc35c406580c6023405c404b8b0a16542b083fb0156012c011802500ca054c0aa8073011a02440548039051a03e41f183e50252001a039c5ef093e07e2032c0ab041e02dc29181f2809702dc1fd80ab05de0ddc032808d01220dec0c683b300e604ec05e811b00960114010801b02820a0c1c384d709960df41cb817886ef083c29142ef8daa0bba0c6c007028e0632032c0b90bde0194039800685df02ac05b820f03e502de055820f05de008c01283770a4602da1bbc02500460fec0378529051a054c0aa808d07c60f940038377025102de055820f07f602dc03f8091007203e42bd84bb0b2502de1fd85ef07e602dc24f85ea85df02ac2f6809109720bbc01c81090be202f22fbc2270a9d0bbe0a482ee89770d1c33d8517097617da177c37b031a06a417780068bef10e42c845f181220fcc0a3818d06f517b61fd80b90bde0fca2cfc6a105c514a603780b9016e167c01186250bd50e561d9839489eb01bc32444b9811a018405c44b580de12d2107c401041d12d619d84f508550c661a28318815702ac2cc418d826613cc0ab40ab8b2a06341fd84b500c601c405585ef000d12d61fd86710b5e02340a7869c831b0fec0c680ab0bde1614182830105e60fcc25a418d831a161225ac56103e703ec2c8418d831a0c1425a8591068e01fc17984390972144c33d857b039a0fec20c418d8b0a06340e8830507f612d420c8590831b0fec2f78007004607cc0c685288b4f08a429e45298af6085c1098532831b02d41fd85ef039a121c0fb85eb031a01140038305029e006c14582a702f20dea130c6dd0ac907ce1fd85ef03e6001c29480230b4e06a409d814902ad07ce2cf860903e6098401c41018b3e04022d3c02300d6167c05a8101820200e20f9c59f0be207ca2cfc025021202d20f9c5fb03e515f611685328af3018c2b9c071000d017e190805f0ca115762fb8569045e151a294c6050aba08542a340f781ee0d9228ec6b70aea15a227dc417084d03ee2c9853b068e03ea1f9c06100d6001a07dc2b701f50fc606b801b067a0a2a1f4c1e7027a0a3205fc0b3017e15aa07dc05f01f5070e1d481788317044c0828038816702cc0c586e506021bea0c5c1c307e20fcc27d83e9031513ee1f485790c6a15f2059c0b303860fa42b9863507e70fcc2904195883613ea059c0b307d2065431a81c30a4a08ac28e852c832b1c0411586e7085e0fa411382130d3606542bd426984d2193a1f8c3f10a51148e2c882f50b2502ce29183eb0165148e1f4859f0c66148a2cfc3e90afa148c180820f8126083a291c1c30af1147611482270426146c28e85230a73105c21486150a72109a2c5c5f90a4913ee27d82668afb0fac381457987d614ba2bac1d70ca5110e2cd821f0af90dbe2c3822b0b350d9e0e6860a84d70c7c30e41c387d60fa4201864704d6169c0e184770b160fcc0c5857483870fa420183eb04d6169c2cf86470e0215cc12c869f06de1804221418b84b21a7c13e804b06ce0f840fa818b03850d9e30085ec84d709ac32387050b0a165c1f98237046a15c429d85790a9d09ae1f5863d085218541a9864707d209ac2c2859906ce0fcc1a085e70ae109ae1f585990c8e16141f4840301420bf42b982590d3e09f4135804b02321c1c2cb821f046a15ec2a7841b04cd1c1e31e85d88b4f169c17f87028cb7165419b853a8c8f084c2bd82730e0a196c113822b07d20fac2cb854f0c8e065613181948e0b0fac2cc470387e2168a380c3f10b111bee1f885928b3f0fc42cf457387e615ca373c3f10b411a6e1f885528ae70fc42b9465b83ae104420d86538af6084c34d858c81d703ac2bb46478d7e10a421383a70c26191c11483f30add191e1f985348c270cb414b4539865a1972298c5f70b1a08d42a641fb83f6150c1158538895712ac2d443c78852185421383c7064e0a5c1d38530884b086c2bd4195842615ec0e684210c26196c21082270452084c2bd86130416109432986470dce065421f85588dcf0bac14b46478d7e0cf42a244258842184c21442d980ba081431c401785ae0b6421280168c3b187432346e587d2100a36ec2290a7d199620b842a890f07340fc439f868e121a126c39f0cc905460ba824d02a209f2313c13d0c4d1abe0cd827c824b049410646a187a21a2a32bc2c3000d189e03881e88c3b187421144eb873e0a42248c08d03f1116633686af0d25111e1fc8634883f185414b43fd882e10a21e3c33708510e560d082e886f70ecc2b0837b05d2153a1bdc1a10a9d0ba61d082e905c10dde07780f900710dae06e80a283a7195c1bf417786d610f205fc3ed0ac9000e00180bf0c9905d61fd837a817f057c001817703a605d405f82090422063431382a901a905de0af8003026605da152c44708b1099624b84e7078e09e2075c22b0add000e001841f005e03ac275417589e619320b9c17502e60e5c3504199882e17620b8c27901fe0a92075c15f0006107c0e9802f00560a5c267826506ee124420e80eb04ce09bc1fe819902e20e5235fc4110c2b109c154842889c3) (q (ReplayFast.packedGroup 6 0xecc0f08453001e067c13240098012169c00580b0801f0ecc33386cb055e102c1e5824d0dde0f02005c5390012089c2a840098b2a002c13a819101fe084c2bd82fb00ba08140048469097e1394052841705f603fc00d83190482090c007401b856200f400d8368801f1144334868109d500260058227045208fc11d8009001e14d200dc31708620eec215400f842615ec20b81cd041a0fec0fb80e900aa031c21440098322084c2bd800b0476105c354801905f608fc02e8205001e00ec158801b000606f40038009005a00c4095861b0b560a5c061820d01aa0f9408e80e709d100c6257868308fa105c0ae81e1062e0c740db83d3098a10ac10584a9072e05641d8844e803712bc20b805d040a15241fd81cd0416006c18b842b0326049c0fa401b81fe0bec1688369056a131c1f38457072618e409381fc801f084c2bd823b082e1aa417d805d095e1a0c1208243040a153c001800f000e002409684af0482090c17d867d01da11cc169815b089606fc18e8058801f12bc341847d082e05740f08317063a06dc1e9842b0d9e082c1cb8159089e176a005c2290a76064407f82130af6105c07181bd05f60174102800f0a32144428b8515093a120c22b848d095e130c36682790c72029401f801b03b2002c018804b03dd00c607f82fb040a017405286830c72105c018401b80ba0814321801a801f064417d80ff042615ec20b80e3037a081400781a5056209e424c849b09be130c1b483170a061992007c0ff05f608140ea80ff05f60174102847d095e0a340ec8041090a020c042800f0926125c2da845f03de029408f800b0892116c00f400f85f6017434180ff040a1b340bf800e80830bec02e8683082e03fc1028081092e126424d845f098618e4052803180820c5c18e8665074e00c414b404180160bec02e82930082048408f819f076e061a040c2fb00ba1a0c20b80ff040a1b340078317063a19940f383a70692020414b4031818600c2007c0ff040a1b3417d805d01160b4416a84c707a2003c22b8437014a0d2422e404181fe0bec07b804083d700ec13341d5892a12fc15240f9863a0abc1b440818186020401840e3844e03fc109857b05f6017410280f90a9206e424280e308fa07540f08519093a115c246806d8d9a09e405281ef007e01b2071c0ff05f6125423480e30581075602e82fb01fe12141028085095e1a0c0f58317063a19941cb81d5034a0ac4161c3b30b85075636781e7058e07520f5c2fb058503e607f82130af6105c17d805d040a07ac1fd81cd0c3203e401c803b058212bc00d812b07660bbc28c8515093a115c26d86bb00390bbe07f82fb05860c5c18e866505db0e5c16dc3b30d960f2c163c19f06ae170a161c2d107a2199a160c495097e1444152c6cd04f20c64344834903ce122c314401b81fe0bec02e820508fa12bc0f0828d0a32145c22b84c30c72006c052429381ee187c168428d8d06078431f83d3079e0c7421a81f386921b3a0dfc6c90bb61b3c22741bd867a0ea421541918032149a0bfc31d03cd057623e86108083002c1b4804108b9022e02e868301fe081432c80f707a2022a071c43b014902ae11f847b0902114c2da850d08de125c0f780a504f205ec21d81e68103119c22f850d092e13040ae403182620bec02e80ff040a029404084930a1a0c54018408181fe0bec102805d014a18e4098812d0d9a117400f80810549022e0bf8434803b029400e827880db002c025c11f089900c600f845b09de102c253401b87aa06f40df8631050e112422d8465003e00c4045803c80330064025856b003616a42c78231051601b42a2404b80360064255401b8032006c080856a8037006400d83050b1e08a4113854503e6156200dc0190096163c1148227042615142ac8583000602ac003801b01c501d611585a480cb0ecc26a8384803316542c28065032201d418280188517138429b41918ac2093c032819104df0c142b0807380ea006603983e5003207a2039c07500e60b0c1f4419180ca0c1411482270a9e07cc29d40f1857e0fe40c885d101e20d3c149832b05f101960328584849f08ac2cb420f80da1be2032c065015d07c62668380815f165c057822b0a6e06a63598560815f08bc2a7408f8bc2001a032c59100ca161200dc06b035202bc00d406580ca023c11481010ac1023e29d81f105e6148c2b082270a9e023c0584065820201920f8c5e1049d019603280fb84521582032c20f009601942b0826f01f602c402582270a9e000c05581f084df02c429d85f7011f023c00181f1800e038e09d80e280cb158403280b1842615ea032c30100ca089c07d823f03fe07c403f826f0a9d006e035801a80cb0c0429f828b000602ac13783f3000e02bc05880648517089c2a9426f800602ac1f9801b000d03de1a480f68353008c032c13b00c905fe13c836902fe122a080c5e30bc2189c003401b8276008c016801b00ca040414581a90c55070e10b857a82130ecc174408f87f20b1c04782ec81c7008c035802d01c602f400d8109007206a40e1828a841f012c2b840b98bc602e20f9c4f5096a0b0433041f1873e07c20f3c6cf0d9210d20eac3cb086e1034367415d8d1209e202dc05b0cc5034e03886768157105c03081d501821aa4108816102ba02ac06880d3005e184a0a9c1d5018216dc14b413580da) (ReplayFast.packedGroup 6 0x1f4033807f009600c203fc00109fa18f416480a10352109c21486bf0dae0eb4184838b02ed019e000863d084e1afc27e806709f20e9c14b834d0771019e000863d084e10a435f82c90ac2178c0e3847700ce0b141a0407d89b2158203bc31106a101d62a783a900b101b613181f4807b00042cc403186121b5a00ec0d906d5006620e801c8003000400c80af006215ec1098560806303ec0cc853a80030064057842f0baa00f405780190baa000413980750af6164c2ca80310d6208542a740318c5a171c2b8401d871e084200cc06d0b21005e0a086e88003007403b85270002005c059842f04e6006403f807d0b2d007603b8527000208ac00bc273085e01fc1f58019003a15a419785b907b60f6400b401d88420072000c527010202cc0008273085e006411580310b35020603b806d0ac501fe1808307017e006203ec32f085210b41ef8607054e0b5a03bc1010a4d01d631185cd09c101b61f5800080a70adc029405f85ea017a032c3ff04d1015615082a30859014e1e68382807b0bf4078403b8226137200ac0b307e9002e1ff836680131b6433340058cda17842d740018002005401880150016000423b8005000200ec2c982b7007a156c1d98009081e014c2bd4009847e199c1eb85150382137c2bd800900a900f62b8823f076601941e9840f08e215ec24486b30079019e1c6837880cb08fc1eb8435036e14542d8803d89be00242a7403b8ac21ac401d854f03420e840e9867f0256103c37f403b838a0fec11d823d03ea15ec0a7862280170004293800b0ac1007601e8536802b0054139851d002a165c01d839d080e001403286f10cce09dc28c85110a2a127422b84cb0b76136c280837d0846197c09582cd0596050400e4065845608fc13a855b07f60734379403b800209cc032852d0ad20c1c1ca8557007607ea032c001007b08ac118855d0a3e14cc183803b800604341f980bd0082008c01e8006802b00542bd83b30d1a145426f8217001214dc2ab8139007500560e380150b2d016632e854e809713e402c86070852012c2134059866618ba029c0530afa0152018c213006208a411383c680ab151c103841709f600fc30a804b874e012a029c33707f9012e19382968083000c2f2403d86520cd4007c153083a0a5a002c005040a158413980050c5a07140f28273000a18b41fd80a1000211dc0e286f7013500160028527001e15c40ff8560801f0004005c30708060f7405c400983421b12002c52700020fec3194001801210bc13982c9000200142d24001801210bc13982c90002159c26c800e801310bc13982c900021584004812b03c607a40e581c90d2a002c2bd82170a7500ee2a186f503d2178c34a8542801700240e3863a801310bc13982c9000a002c00080090076072c0e381c90af6001c10b80770a8500ee2178273059200140058001001200f42bd82170a8600ec10a8556807b10bc13982c9000a002c00080090d66155c26c822d0a8500ee33981e2802b08bc118828b00aa14da005c231085e09cc1648001000a002411782190af6071c02a828a8013006428f80970ad20c7c004823b047e08f42ad800b0af500262b4831f080e006428f80ff05f617741a2834900760da400a8008807715a420384c7097e12742dd81710736108a004c4070bba0d14032839d0012180c2114015874a00f432540058076001400a822d0aaa1acc10b8580802b001401d84d90a8100160c8803b0032010431686930cda005402580cb00fa070c349804f0b960fec0e281f9032e014c0288005082e084405483930d66058a025c203009601d427081c703c600542f1800700ce14ea025c0590b8901060c8803b0096010411d823f047a15ec11681c7082e082c37684e100a201b43524041808201d610a857a8083138420b80ff05f6068413c804100ca0ac418b842b072e0b0a020c0ff05f6015c24d84c301f2124c286841700820c5c176842a8083126c26180ff008101b633680150b59012e0c8804b007501562f186b300aa078a032c1a50562174c13c404b809615ec10b83a30a7601dc33c40598746178c33686b100ab0054353404b816e071c20b804b03ca178c35981e30a92005404380070aa6014402983f90dda084436080a88097071c20b83fb0d2619b400a85e30b62001c027805100a6121c10880a90726049a020c2fb06d20c6424984950a1a12bc17d8645053a002201fc429082e152a01ec29b053e07c201dc0010ac100c620b857a805b178c34b401b83020e1a000c0010b09002621a81f3086d0006000800906dd003e1188540800300242ba800900ea0024000823b047e003c115857707f607340fb81f500fe05041d982d9070e136c236400f803214ac2968521063e002e0e683fb03ea05043474001801201d40fd80190012162c02e820505f603fc00580eb037212140008519093a120c22b848d00da190a000c20503720bdc02e80ff05f61214041800f0c861ad409684490896000425086670816103414784a90cd6019415784bd06d1003e02e80ff05f6121404281b9040a120422984550986125c341808b063a02aa005c0190b1614c4102805d07f607341d9800b0a32145422b84db0c7209241c3400b840a03fc17d805d0cce10141e881eb04ce06c4005812b09ee17040b0839707560a6436582db0b661b32005c66707a6)))) (q (q (ReplayFast.packedGroup 6 0xb7c037853a810f03f41e480a480c308cc030853a80a3014408e408581d214ea00ac0bf078605ec0be801480e30fdc0764067822e0412031c12b025e078c2b04057843e088c027c56100230e8c05885790022149a016c37f03a613240cd850d0d2209f2008c02d002200c608b8280802300c40088069005a015c1d180b10d2e02dc2bd840f0b2214ec19080630142100c09082fb01ea02d422c804f000e15c407183ef048a078c2ee83e50155015e0188011005a01a42c882fb0746015c2cb80ad080e0e74135863709621a8c1e682b9097e139428882850ae202742ff82470d02024c05d406387ba04fa018c02d01a61662016c585011e00b400084fd00d2164401880670a5a175c35f8411010e04cc14b830b010a0c32016c3a3005a08c4034859100620e8c28d807100c6001c07786ea816b072c09f408b850e014a042c4b308790046008808b07ee03ac20180b10b2203c404280e3016a0524003852d0c1a04520a4c0310b0902d6045842f0c7a02d2042c08b03c60f8405a81e303d2004401681c70af602142cb41158a4a08c428d408b8116004600883a2811705242c240118116041c08b8281022a00440cb81568293000427e80eb080603c403341478826051a042c2190449013e027808505ca0b9c35540b5816a153a001c0030a9d00860b2802080c3059403040d381a6153a082c1050a9d023e047854e808b01142a740b98172153a00cc1650031051e1df854e828305cc2a74027804e153a09fc5b10a9d04ee278854e82730aac2a741378c9a153a015c02b0a9d00a6014854e82670e9c2a7412782de153a091c1650759046e0af854e822f06bc2a7402f805e153a089c3a90a9d03fe0bc854e81f704ec2a740ef826e153a071c13f0a9d022e09c854e80b3022c02c80a881b703c408f811705420aca066c27b0dd1031e2d180010b12011e023808a817f060c0c28014800b00142b740bb88160eba05ac5d7016a10a205bc623004213ec1fe813f075205bc0628126816b0e9c07d40b18b7a153a007c4e10af5000e07b85750082000c08980ff001e001a056c591063e165a011c39d0045029e080852480ff0d1c28684d50766188403f868b00ca006c06e840f0522123c125409b86460e6204cc31f0845024e11d86ae81230e5c27d406d80da062c12d86bc811b087c2b0408189b214ea029c28500a501b613f8149050101961a286c68037061400d40618b22018404080790ac1018619d80bf0a9d011e02380b680bf0d5c1e04025878600941e0404387860f040be8025808611aa00bc01703e9008e2038363078900861fe84fb05520502005c3f30a79001600284010c69001601d85890042008c2bf8005044e046c2b24005804a00ec2c480230afe002c048802101c6001c0e680650836098c2a9800505d613cc014813b04c205e41f9826d032a0aa414b40238426085c10a85650a7e083c2a94021804a00ec2c481cf028e01b4010857f042a154a010c02507fe036c011806501de00840c640258076162400085a28047008c0128007039e019201dc0ad00761b542c8403b8076024c18085e9019900ee2c982b7007615841fd80a7016a017c003812302660c3c0ba854f04b21664063857a80bf0adc01d856107f6074404680990bd217f40588599031615ec03080bb013614ec07884ad00bd02d62c9803b0ac20fec053813b0a9e0b8426885e70806115429d805f01e100ee053803b0b5d02c62f4818b016902b60aa80a7814e011c0564089857a02241714047835a062a022c0b1035e054401384cf008a011c1c8403b80c6023401d40e18476041a054c1c704fa09fc222860f01c2107410486230bc602a2083c27d04fe041c222414984ba11120a0c3ad052a049a069c6b10295023e2de80d3011d0456083811500710416058827d022a133a07dc11101f60a5a075c0eb0805007e144801e81db03c4201407b87f203b42014077820a10a403b80e700f50416088810500f60d4203ec3ef00f904661a98118824f0d4c1a0412586a60cfa090c3530611047e1ba8594823b0dcc2ca411786e2165208ac1170b29041e083859482270ca42ca4111864e1652086c1150b2904161b6859481ff0cd42ca40fb8666165207cc3310b2903de086859481e70cdc2ca40f1860e1652076c2ff0b2903ae181859481d304442ca401d803a0ef2056c18b029202b42f440e3811a002a06dc1d1092100ee0e285e90076062c12a814d016902f601180bc80d3178c034407b81e609fa034c069000e16bc03d40cd831602ea064c16b02d20f0a063c09b09920b8205fc3fd084902e6058808b020a06aa04ec34901b60d92028c051013902de045827f00b306d426740338066176c02c868681630a0413f81b3099d02be103803e809b102418d84228027004c0264019838e13843118251019a0064092407b80f607a2055c34305e102a60b6818902c5029e140827f04ae1112020c5750a62000c1f98040813b0c4c064409b816606ec20784ee8133096404681f681170a0413e8113099d021e2088428809f013c04e4085814e013c04c40838cc21532040c33b0bb210b41ef841508260b7414b407f87da12dc286859e80fb103c34c406d87fe01b2033c0010b3a00c4297405982621b7a018c03d015e00c4025c2290a761afc000863d08520cb41138059084d00c605782c90142) (ReplayFast.packedGroup 6 0x160018011000a00242b0859101660e740018011003e101c293809905f6025c02e84ff0a16141428384b104d6143422b84cd09be0a1415c82bb003a021c367803300a610d2004c0050b2e007c00085850006009c01880e50022001c03d80090ac2054412f4009800600c401b802701ca007c02d84fb07fa00fc03a4007800600c4013823b003e045c012806f0af617d4337851109960504038802f0c0e10a2002c005003e00042c28003022e10840088561000e08dc03684430276133c0158013026e002a003c39d0b0a00ec001801f080e026400d8570800b1644001801f000216142cb8005017204a2001c01f000216140038407000600f428680e10ccd000e0038003001e007c003840700060e842c8809909fe135428680090ae20fec0e28691002d00261d0801f000e101c01a8098800f000c00f80010b0a001c2cb802d020e0064110857a800f000c034801f000600042c280090bc615c4336803b0bbe04f40a7800702410026001801f000216142cb8591001215ec00c80a8800701242cb8003059201842b040038ac2000c00f80010b0a010c2b840038ac204bc1d08029000500b600f80010b0a021432d803907fa10a4209802d0245000e0dc85910006149c1bf820100ba134a014c561046600a2016c0550059002600f82450382007c20783ef074219bc06680090a2214540a1846109b6022a01ec01f0766132427180c90a0100d600f83ef0a0e137c28284cd09fe143426a840707420ecc280868b028a0f0c1e08065008d00b6156802c8053158409780b3003e00042c283a103ba0ecc1bf810905620abc264819b033a1354286865500ca00a414786ad081e00942bd402989421294253845108160d243454007812a001a012c28104fa01bc267401f803e00440148025046e1582014c597003e18f427e8045026610a4014841e804b009401a401f803e00d401e8221004b01040da8445004a01cc13f403d8af600f4054404184fa0a040378024803f00d42b084fd084a007c01e8041009609fc13e80e7031d010e0a88424806b161401a822d008500d604080350b09011631e8426805b196c016805100ed010e2c28011006b00d42b04013805600b403c806300be049409c80130236001a020c03d008500fe022812701f6031201cc65b085900a618580588033105c1fe801909f5004e01482a90542004c07f4025808200fc01c4015873a108c04d804d043e08d41e082b106be0d8400a846709921404006c37d03be00340524015878602cc2da84d5002a0e1c0d3814308f211cc36984a680370ecc27f850709aa143426f81450d160094333400f844608e400d800e80fb0ecc03e8519091a1b6c2f9405980b212cc025407b8196046203cc0d10a7501de06a853a80e7040c29d402b805614ea038c0cf0a7501be087853a80db042c29d402f805e14ea031c0c30a75017e060853a80b710bc1384059887a1662025c4410b31010e21f8598808309742cc403f84b6166201ec2530b31007e20d8598801b003400f4035807a012c1274021804201b42cc402d81ae14ea001c071000500862178002803701e429d40038006166400080a1003603c40108561014e03b403d807700690086010857b0036166410d805f004700042c240218006006c2cc800100420ff4011856101e608cc29d40238b3200040508059014d008605784fb022202e4041401b8b32000401182c900060014207857b00361584205840d01220084057831707a2111c06383eb005a04b4098834705ea0b3c142847f00b612b425b808900fd00b61f5837f03a6132426884cd09aa143426184e70caa1b8430b850f05620abc1a486cb094e0364250836505ea0a3a010c3b307d60b8417481dd099206740d182af096e135428686550696129c28786cb0942037414782f50871006e00881350041001600080a1000a158400880a707421784016812b00c607a40e48572800b0fac00285110a2612bc26582e100360adc17a8475037615ec01f8091062e0dfc0ed82d08037111c2c9400587660fac21a823b0d5a000400d8091074215ec12280270009006e1d983eb08660d2421a86ad00820fac26484cd09aa139c32a801b0c2e0a3c158846280830ecc170837f06fa04c4096804109c6010a029c17d078501061f584d50caa014c14784ef0da21282001c0230b32000402085610166000c2cb8407073a026427f85050a0e135428684cd09be0ecc170868b0cce185c1e1834900d7006c158846a8007166400080030b1a01bc02fc10d0061000e0378041000602e402f400380de03c4020856103f603dc001806b017901be2cb8041009308d42b0404782ce0d241c440418b2e00441118239008215ea01ac10d07f20fec06d811f006a012404f4041826a14ea011c5910b3200042c2802304de165c182840307b21854214832b008e15ec10d8147052d008e01183050b21008e21085990002008c03781010b0e157c03980f901ee0102039c599000204042af842103f5009606f802480df008c03781d7011a15ec11a806680df158403985908047008c2c8405f811a15ea011c59907660fac203839d00460df426484cd0a1a1414273843300be108a011c39d07660fac203828300de108c27f85070a120d6c26a850d09be130c011809d070a10cc333806507820ed4147835d09461b8a037c317064a)) (q (ReplayFast.packedGroup 3 0x2434585cf0a321444158836108ae132c006837e8013007c00180010022025c1ce83fb0ac20d5c1ac83c1001213b402b857b08ae1a142fe400b802602840008003003e002c0088561002a15dc37e80170af6171c2d082fd057e0fe403e4015800600442b08015002e087c2b640178006045c01240158006004c008856104e6007c1d9839d04020004203800f0006006c211801509c613b427284d50a1a115c26586e90cce1a2c28081ed06aa0d640ef80a280270084293400f8592002e00280018006007c000858500160214018400b8016007c00085850006019a005c57b000608740274009873a0f0427281df0ce9) (q (ReplayFast.packedGroup 2 0x2600186c3028e0a5c0018113067210b2003c01f0046001c2cb8001003e101c139800300221584059839d0012108c27f85070a12135428684df09860ecc1ad86670c2e0f0c04e806a8013002c1ce8003000200442b080b3003e101c00983b30c82007c1d980010646000c0088097073a15840598407001e) (ReplayFast.packedGroup 0 0x2001400180110ac2001c00482370b2d)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2296177 : (runProg 5 (evenMask 217) (s2296177,get4 s2296177 0) p2296177).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h30 h36 h56 h58 h64 h84 h92 h116 h122 h124 h128
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
  have u115 := (R u124 (R u116 (R u84 Z2682 84) 116) 124)
  have u114 := (R u124 (R u116 (R u84 Z2688 84) 116) 124)
  have u120 := (R u124 (R u116 (R u84 Z2691 84) 116) 124)
  have u100 := (R u124 (R u116 (R u84 Z2693 84) 116) 124)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3915 u36 36) u100 100)
  have u67 := (R (R Z3916 u36 36) u100 100)
  have u33 := (R (R Z4079 u36 36) u100 100)
  have u97 := (R (R Z4080 u36 36) u100 100)
  have u39 := (R (R Z4103 u36 36) u100 100)
  have u103 := (R (R Z4104 u36 36) u100 100)
  have u50 := (R (R (R Z4108 u36 36) u100 100) u114 114)
  have u51 := (R (R (R Z4109 u36 36) u100 100) u115 115)
  have u99 := (R (R (R (R (R Z1814 u67 67) u97 97) u100 100) u103 103) u115 115)
  have u49 := (R u57 (R u51 (R u50 Z2490 50) 51) 57)
  have good : Claims4 f s2296177 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z1397,(R u121 Z3041 121),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,⟨Z494,(R (R (R Z1658 u92 92) u94 94) u128 128),Z3569,Z494⟩,⟨Z785,(R u124 Z2259 124),Z3874,Z785⟩,⟨(R u7 Z1146 7),(R (R u50 (R Z2566 u49 49) 50) u58 58),Z4058,(R u7 Z1146 7)⟩⟩,⟨⟨(R u84 Z179 84),(R u30 Z1508 30),Z3158,(R u84 Z179 84)⟩,⟨Z546,(R u101 Z1933 101),Z3644,Z546⟩,⟨(R u1 Z817 1),Z2342,Z3943,(R u1 Z817 1)⟩,⟨(R u56 Z1197 56),(R u56 (R u50 Z2766 50) 56),Z4145,(R u56 Z1197 56)⟩⟩,⟨⟨(R u7 Z341 7),Z1562,(R Z3260 u128 128),(R u7 Z341 7)⟩,⟨Z631,(R u121 Z2096 121),Z3760,Z631⟩,⟨Z917,Z2377,Z3973,Z917⟩,⟨(R u57 Z1248 57),(R (R u56 (R Z2880 u52 52) 56) u64 64),(R u57 Z1248 57),(R u57 Z1248 57)⟩⟩,⟨⟨Z467,Z1591,Z3385,Z467⟩,⟨(R u71 Z733 71),Z2170,Z3803,(R u71 Z733 71)⟩,⟨Z1058,Z2450,(R (R Z4022 u36 36) u100 100),Z1058⟩,⟨(R Z1312 u58 58),(R u121 Z2941 121),(R Z1312 u58 58),(R Z1312 u58 58)⟩⟩⟩,⟨⟨⟨Z35,(R Z1494 u94 94),(R u57 Z3111 57),Z35⟩,⟨Z509,(R (R Z1734 u33 33) u36 36),Z3577,Z509⟩,⟨Z795,(R Z2271 u100 100),Z3878,Z795⟩,⟨(R u71 Z1158 71),(R Z2722 u49 49),Z4071,(R u71 Z1158 71)⟩⟩,⟨⟨Z285,(R u30 Z1512 30),(R (R (R Z3207 u94 94) u122 122) u128 128),Z285⟩,⟨Z574,(R u101 Z1939 101),Z3665,Z574⟩,⟨Z859,Z2359,Z3952,Z859⟩,⟨(R u84 Z1209 84),Z2799,Z4167,(R u84 Z1209 84)⟩⟩,⟨⟨(R u71 Z367 71),Z1572,Z3319,(R u71 Z367 71)⟩,⟨(R Z651 u69 69),Z2117,Z3775,(R Z651 u69 69)⟩,⟨(R u84 Z948 84),Z2392,Z4000,(R u84 Z948 84)⟩,⟨(R u121 Z1270 121),(R (R u56 (R Z2885 u52 52) 56) u64 64),(R u121 Z1270 121),(R u121 Z1270 121)⟩⟩,⟨⟨Z476,Z1597,Z3433,Z476⟩,⟨(R u71 Z742 71),(R Z2217 u99 99),Z3829,(R u71 Z742 71)⟩,⟨(R u30 Z1087 30),(R Z2461 u64 64),Z4032,(R u30 Z1087 30)⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),Z2999,(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z1498 u94 94),(R u121 Z3132 121),(R u65 Z63 65)⟩,⟨Z525,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z3613,Z525⟩,⟨Z800,(R u101 Z2316 101),Z3882,Z800⟩,⟨(R u71 Z1167 71),(R u101 Z2742 101),(R (R Z4105 u36 36) u100 100),(R u71 Z1167 71)⟩⟩,⟨⟨(R u7 Z304 7),(R u30 Z1516 30),Z3231,(R u7 Z304 7)⟩,⟨Z581,(R u56 Z2031 56),Z3710,Z581⟩,⟨(R u50 Z884 50),Z2368,Z3961,(R u50 Z884 50)⟩,⟨(R u84 Z1220 84),(R u56 Z2808 56),(R u84 Z1220 84),(R u84 Z1220 84)⟩⟩,⟨⟨(R u65 Z418 65),Z1582,Z3328,(R u65 Z418 65)⟩,⟨(R Z699 u94 94),(R Z2140 u58 58),Z3782,(R Z699 u94 94)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R Z2434 u103 103),Z4008,(R u116 (R u84 Z1003 84) 116)⟩,⟨(R u121 Z1277 121),(R u57 Z2924 57),(R u121 Z1277 121),(R u121 Z1277 121)⟩⟩,⟨⟨Z480,Z1605,Z3439,Z480⟩,⟨(R u71 Z749 71),(R Z2222 u99 99),Z3835,(R u71 Z749 71)⟩,⟨Z1121,(R Z2484 u128 128),(R (R Z4038 u36 36) u100 100),Z1121⟩,⟨Z1364,(R u57 (R u51 Z3013 51) 57),Z1364,Z1364⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u30 Z1504 30),(R u121 Z3143 121),(R u65 Z71 65)⟩,⟨(R Z540 u67 67),Z1905,Z3617,(R Z540 u67 67)⟩,⟨Z806,Z2330,Z3886,Z806⟩,⟨(R u71 Z1175 71),(R u56 (R u50 Z2754 50) 56),(R (R Z4113 u36 36) u100 100),(R u71 Z1175 71)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u30 Z1520 30),(R Z3235 u64 64),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨(R Z596 u92 92),(R u57 Z2070 57),Z3719,(R Z596 u92 92)⟩,⟨(R u84 Z901 84),Z2372,Z3965,(R u84 Z901 84)⟩,⟨(R u57 Z1239 57),(R (R (R Z2855 u103 103) u115 115) u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩⟩,⟨⟨Z444,Z1586,Z3351,Z444⟩,⟨(R u7 Z713 7),(R Z2166 u122 122),Z3787,(R u7 Z713 7)⟩,⟨Z1023,Z2439,Z4016,Z1023⟩,⟨(R u30 Z1293 30),(R u121 Z2935 121),(R u30 Z1293 30),(R u30 Z1293 30)⟩⟩,⟨⟨Z485,(R Z1631 u64 64),Z3546,Z485⟩,⟨Z771,Z2230,Z3861,Z771⟩,⟨(R Z1128 u94 94),(R (R (R Z2537 u97 97) u114 114) u115 115),Z4049,(R Z1128 u94 94)⟩,⟨(R Z1391 u92 92),(R u124 (R u121 Z3028 121) 124),(R Z1391 u92 92),(R Z1391 u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1400,(R (R u124 (R (R Z3101 u92 92) u122 122) 124) u128 128),(R u65 Z22 65)⟩,⟨Z496,Z1712,Z3570,Z496⟩,⟨Z787,(R u124 Z2261 124),Z3875,Z787⟩,⟨(R u7 Z1148 7),(R (R (R u50 Z2567 50) u52 52) u58 58),Z4064,(R u7 Z1148 7)⟩⟩,⟨⟨(R u84 Z181 84),(R u30 Z1509 30),(R (R Z3179 u58 58) u64 64),(R u84 Z181 84)⟩,⟨Z569,(R u101 Z1934 101),Z3645,Z569⟩,⟨(R u65 Z840 65),Z2343,Z3944,(R u65 Z840 65)⟩,⟨(R u56 Z1198 56),(R u56 Z2767 56),Z4146,(R u56 Z1198 56)⟩⟩,⟨⟨(R u7 Z344 7),Z1563,(R Z3261 u128 128),(R u7 Z344 7)⟩,⟨Z635,(R u121 Z2100 121),Z3762,Z635⟩,⟨(R u51 Z932 51),Z2382,Z3978,(R u51 Z932 51)⟩,⟨(R u57 Z1254 57),(R (R u56 (R Z2881 u52 52) 56) u64 64),(R u57 Z1254 57),(R u57 Z1254 57)⟩⟩,⟨⟨Z469,Z1592,Z3390,Z469⟩,⟨(R u71 Z736 71),Z2193,Z3826,(R u71 Z736 71)⟩,⟨(R Z1072 u69 69),(R Z2456 u64 64),Z4025,(R Z1072 u69 69)⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),(R u121 Z2942 121),(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z1495 u94 94),(R u57 Z3116 57),(R u1 Z38 1)⟩,⟨(R Z519 u3 3),(R (R (R Z1759 u97 97) u100 100) u114 114),Z3578,(R Z519 u3 3)⟩,⟨Z796,(R u101 Z2304 101),Z3879,Z796⟩,⟨(R u71 Z1161 71),(R u101 Z2729 101),Z4072,(R u71 Z1161 71)⟩⟩,⟨⟨Z287,(R u30 Z1513 30),(R (R Z3209 u94 94) u122 122),Z287⟩,⟨Z576,(R u101 Z1940 101),Z3670,Z576⟩,⟨Z864,Z2361,Z3953,Z864⟩,⟨Z1210,(R (R Z2800 u114 114) u120 120),Z1210,Z1210⟩⟩,⟨⟨(R u71 Z368 71),Z1574,Z3321,(R u71 Z368 71)⟩,⟨Z652,Z2128,Z3776,Z652⟩,⟨(R (R Z969 u67 67) u115 115),Z2401,Z4001,(R (R Z969 u67 67) u115 115)⟩,⟨(R u121 Z1271 121),(R u57 Z2919 57),(R u121 Z1271 121),(R u121 Z1271 121)⟩⟩,⟨⟨Z477,Z1598,Z3434,Z477⟩,⟨(R u71 Z745 71),(R Z2218 u99 99),Z3830,(R u71 Z745 71)⟩,⟨(R u30 Z1094 30),Z2462,Z4033,(R u30 Z1094 30)⟩,⟨Z1341,(R u57 (R u51 Z3010 51) 57),Z1341,Z1341⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u30 Z1501 30),(R u121 Z3136 121),(R u65 Z64 65)⟩,⟨Z529,(R u101 Z1891 101),Z3614,Z529⟩,⟨Z801,(R u101 Z2317 101),Z3883,Z801⟩,⟨(R u71 Z1169 71),(R u101 Z2745 101),(R (R Z4106 u36 36) u100 100),(R u71 Z1169 71)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R u30 Z1517 30),(R Z3232 u64 64),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨Z583,(R (R (R Z2060 u100 100) u103 103) u120 120),Z3712,Z583⟩,⟨(R u84 Z891 84),Z2369,Z3962,(R u84 Z891 84)⟩,⟨Z1222,(R u56 (R u51 Z2811 51) 56),Z1222,Z1222⟩⟩,⟨⟨(R u65 Z422 65),Z1583,Z3333,(R u65 Z422 65)⟩,⟨(R Z701 u94 94),(R Z2141 u58 58),Z3783,(R Z701 u94 94)⟩,⟨(R u116 (R u84 Z1006 84) 116),Z2435,Z4009,(R u116 (R u84 Z1006 84) 116)⟩,⟨(R u121 Z1279 121),(R u57 Z2925 57),(R u121 Z1279 121),(R u121 Z1279 121)⟩⟩,⟨⟨Z481,Z1606,Z3519,Z481⟩,⟨(R u71 Z751 71),Z2223,Z3837,(R u71 Z751 71)⟩,⟨(R Z1123 u94 94),(R Z2485 u128 128),Z4042,(R Z1123 u94 94)⟩,⟨(R Z1388 u92 92),(R u57 (R u51 Z3014 51) 57),(R Z1388 u92 92),(R Z1388 u92 92)⟩⟩⟩,⟨⟨⟨Z87,(R u30 Z1505 30),(R u121 Z3144 121),Z87⟩,⟨(R Z541 u67 67),(R u37 Z1906 37),Z3618,(R Z541 u67 67)⟩,⟨Z808,Z2332,Z3939,Z808⟩,⟨Z1182,(R u56 Z2755 56),Z4138,Z1182⟩⟩,⟨⟨Z334,Z1553,(R Z3236 u64 64),Z334⟩,⟨(R Z597 u92 92),(R u57 Z2074 57),Z3722,(R Z597 u92 92)⟩,⟨(R u84 Z902 84),Z2374,(R (R Z3968 u36 36) u100 100),(R u84 Z902 84)⟩,⟨(R u57 Z1242 57),(R u56 Z2863 56),(R u57 Z1242 57),(R u57 Z1242 57)⟩⟩,⟨⟨Z450,Z1588,Z3352,Z450⟩,⟨(R u7 Z714 7),(R Z2167 u122 122),Z3789,(R u7 Z714 7)⟩,⟨(R Z1044 u5 5),Z2440,Z4017,(R Z1044 u5 5)⟩,⟨Z1296,(R u121 Z2937 121),Z1296,Z1296⟩⟩,⟨⟨Z486,(R (R Z1653 u92 92) u94 94),Z3563,Z486⟩,⟨Z774,Z2236,Z3866,Z774⟩,⟨(R u7 Z1135 7),(R u50 Z2560 50),(R (R Z4053 u36 36) u100 100),(R u7 Z1135 7)⟩,⟨(R Z1392 u92 92),(R u124 (R u121 Z3029 121) 124),(R Z1392 u92 92),(R Z1392 u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1406,Z3105,(R u65 Z31 65)⟩,⟨Z499,(R u50 Z1729 50),Z3572,Z499⟩,⟨Z790,(R u124 Z2265 124),Z3876,Z790⟩,⟨(R u7 Z1149 7),(R (R u51 (R Z2615 u49 49) 51) u52 52),(R (R Z4067 u36 36) u100 100),(R u7 Z1149 7)⟩⟩,⟨⟨(R u84 Z184 84),(R u30 Z1510 30),(R (R Z3205 u122 122) u128 128),(R u84 Z184 84)⟩,⟨Z572,(R u101 Z1936 101),Z3651,Z572⟩,⟨(R u65 Z843 65),Z2345,Z3945,(R u65 Z843 65)⟩,⟨(R u56 Z1202 56),(R u50 Z2770 50),Z4151,(R u56 Z1202 56)⟩⟩,⟨⟨(R u71 Z362 71),Z1566,(R Z3262 u128 128),(R u71 Z362 71)⟩,⟨Z644,(R u121 Z2102 121),Z3763,Z644⟩,⟨(R u51 Z935 51),Z2385,Z3979,(R u51 Z935 51)⟩,⟨(R u121 Z1265 121),(R (R u56 Z2883 56) u64 64),(R u121 Z1265 121),(R u121 Z1265 121)⟩⟩,⟨⟨Z470,Z1594,Z3424,Z470⟩,⟨(R u71 Z739 71),Z2200,Z3827,(R u71 Z739 71)⟩,⟨Z1076,(R Z2458 u64 64),Z4026,Z1076⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),(R u121 Z2944 121),(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z1496 u94 94),(R u57 Z3117 57),(R u1 Z39 1)⟩,⟨Z522,(R (R (R Z1761 u97 97) u100 100) u114 114),Z3579,Z522⟩,⟨Z797,(R u101 Z2310 101),Z3880,Z797⟩,⟨(R u71 Z1163 71),(R u101 Z2732 101),Z4077,(R u71 Z1163 71)⟩⟩,⟨⟨Z290,(R u30 Z1514 30),(R (R (R Z3210 u94 94) u122 122) u128 128),Z290⟩,⟨Z577,(R u101 Z1941 101),Z3707,Z577⟩,⟨(R u50 Z873 50),Z2365,Z3958,(R u50 Z873 50)⟩,⟨(R u84 Z1213 84),(R (R Z2802 u114 114) u120 120),(R u84 Z1213 84),(R u84 Z1213 84)⟩⟩,⟨⟨Z386,Z1580,Z3322,Z386⟩,⟨Z685,Z2135,Z3778,Z685⟩,⟨(R u84 Z999 84),Z2420,Z4002,(R u84 Z999 84)⟩,⟨(R u121 Z1274 121),(R u57 Z2921 57),(R u121 Z1274 121),(R u121 Z1274 121)⟩⟩,⟨⟨Z478,Z1603,Z3436,Z478⟩,⟨(R u71 Z746 71),(R Z2220 u99 99),Z3832,(R u71 Z746 71)⟩,⟨Z1103,Z2465,Z4034,Z1103⟩,⟨Z1358,(R u57 Z3011 57),Z1358,Z1358⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u30 Z1502 30),(R u121 Z3137 121),(R u65 Z69 65)⟩,⟨Z535,(R u101 Z1901 101),Z3615,Z535⟩,⟨Z803,Z2325,Z3884,Z803⟩,⟨(R u71 Z1171 71),Z2748,(R (R Z4107 u36 36) u100 100),(R u71 Z1171 71)⟩⟩,⟨⟨(R u71 Z320 71),(R u30 Z1518 30),(R Z3233 u64 64),(R u71 Z320 71)⟩,⟨(R Z593 u92 92),Z2064,Z3713,(R Z593 u92 92)⟩,⟨(R u84 Z892 84),Z2370,Z3963,(R u84 Z892 84)⟩,⟨(R u84 Z1225 84),(R u56 (R u51 Z2813 51) 56),(R u84 Z1225 84),(R u84 Z1225 84)⟩⟩,⟨⟨(R u65 Z424 65),Z1584,Z3337,(R u65 Z424 65)⟩,⟨(R Z702 u94 94),(R Z2143 u58 58),Z3784,(R Z702 u94 94)⟩,⟨(R u116 (R u84 Z1012 84) 116),Z2436,Z4010,(R u116 (R u84 Z1012 84) 116)⟩,⟨(R u121 Z1280 121),(R u57 Z2928 57),(R u121 Z1280 121),(R u121 Z1280 121)⟩⟩,⟨⟨Z482,(R u30 Z1608 30),Z3540,Z482⟩,⟨Z758,Z2224,Z3841,Z758⟩,⟨(R Z1126 u94 94),(R Z2486 u128 128),Z4043,(R Z1126 u94 94)⟩,⟨(R Z1389 u92 92),(R u57 Z3015 57),(R Z1389 u92 92),(R Z1389 u92 92)⟩⟩⟩,⟨⟨⟨Z141,(R u30 Z1506 30),(R u121 Z3149 121),Z141⟩,⟨(R Z543 u67 67),(R u37 Z1907 37),Z3619,(R Z543 u67 67)⟩,⟨Z809,Z2340,Z3941,Z809⟩,⟨(R u56 Z1186 56),(R u56 (R u50 Z2764 50) 56),Z4139,(R u56 Z1186 56)⟩⟩,⟨⟨(R u7 Z339 7),Z1557,(R Z3258 u128 128),(R u7 Z339 7)⟩,⟨(R Z598 u92 92),(R u57 Z2080 57),Z3758,(R Z598 u92 92)⟩,⟨(R u84 Z904 84),Z2375,Z3971,(R u84 Z904 84)⟩,⟨(R u57 Z1244 57),(R u56 Z2869 56),(R u57 Z1244 57),(R u57 Z1244 57)⟩⟩,⟨⟨Z456,Z1589,Z3382,Z456⟩,⟨(R u7 Z722 7),(R Z2168 u122 122),Z3791,(R u7 Z722 7)⟩,⟨Z1051,Z2444,Z4018,Z1051⟩,⟨(R u30 Z1299 30),(R u121 Z2938 121),(R u30 Z1299 30),(R u30 Z1299 30)⟩⟩,⟨⟨Z488,(R (R (R Z1654 u92 92) u94 94) u128 128),Z3564,Z488⟩,⟨Z776,(R u124 Z2252 124),Z3868,Z776⟩,⟨(R u7 Z1137 7),(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58),Z4056,(R u7 Z1137 7)⟩,⟨Z1393,(R u121 Z3037 121),Z1393,Z1393⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z1447,(R u57 Z3106 57),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨Z503,(R u50 Z1732 50),Z3575,Z503⟩,⟨Z794,(R u124 Z2268 124),Z3877,Z794⟩,⟨Z1151,(R (R u51 (R Z2616 u49 49) 51) u52 52),Z4070,Z1151⟩⟩,⟨⟨(R (R Z189 u67 67) u100 100),(R u30 Z1511 30),(R (R (R Z3206 u94 94) u122 122) u128 128),(R (R Z189 u67 67) u100 100)⟩,⟨Z573,(R u101 Z1937 101),Z3663,Z573⟩,⟨(R u65 Z849 65),Z2358,(R (R Z3948 u36 36) u100 100),(R u65 Z849 65)⟩,⟨(R Z1203 u20 20),Z2788,Z4152,(R Z1203 u20 20)⟩⟩,⟨⟨(R u71 Z365 71),Z1571,Z3317,(R u71 Z365 71)⟩,⟨(R Z647 u69 69),(R u121 Z2106 121),Z3764,(R Z647 u69 69)⟩,⟨(R u84 Z945 84),Z2388,Z3999,(R u84 Z945 84)⟩,⟨(R u121 Z1268 121),(R (R u56 (R Z2884 u52 52) 56) u64 64),(R u121 Z1268 121),(R u121 Z1268 121)⟩⟩,⟨⟨Z472,Z1595,Z3432,Z472⟩,⟨(R u71 Z740 71),Z2203,Z3828,(R u71 Z740 71)⟩,⟨Z1077,(R Z2460 u64 64),Z4027,Z1077⟩,⟨(R (R Z1338 u92 92) u122 122),(R (R u121 Z2945 121) u122 122),(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z1497 u94 94),(R u57 Z3118 57),(R u1 Z45 1)⟩,⟨Z523,(R (R (R (R Z1787 u3 3) u33 33) u36 36) u39 39),Z3612,Z523⟩,⟨Z798,(R u101 Z2311 101),Z3881,Z798⟩,⟨(R u71 Z1165 71),(R u101 Z2736 101),Z4078,(R u71 Z1165 71)⟩⟩,⟨⟨Z293,(R u30 Z1515 30),Z3211,Z293⟩,⟨Z579,(R u56 Z2025 56),Z3708,Z579⟩,⟨(R u50 Z882 50),Z2367,Z3959,(R u50 Z882 50)⟩,⟨(R u84 Z1219 84),(R u56 (R u51 Z2807 51) 56),(R u84 Z1219 84),(R u84 Z1219 84)⟩⟩,⟨⟨(R u65 Z415 65),Z1581,Z3327,(R u65 Z415 65)⟩,⟨Z693,(R Z2138 u58 58),Z3780,Z693⟩,⟨(R u116 (R u84 Z1000 84) 116),(R Z2432 u103 103),(R (R Z4005 u36 36) u100 100),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R u121 Z1276 121),(R u57 Z2922 57),(R u121 Z1276 121),(R u121 Z1276 121)⟩⟩,⟨⟨Z479,Z1604,Z3437,Z479⟩,⟨(R u71 Z748 71),(R Z2221 u99 99),Z3833,(R u71 Z748 71)⟩,⟨Z1109,Z2468,Z4035,Z1109⟩,⟨Z1363,(R u57 Z3012 57),Z1363,Z1363⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u30 Z1503 30),(R u121 Z3138 121),(R u65 Z70 65)⟩,⟨Z538,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z3616,Z538⟩,⟨Z804,Z2329,Z3885,Z804⟩,⟨(R u71 Z1172 71),Z2753,(R (R Z4112 u36 36) u100 100),(R u71 Z1172 71)⟩⟩,⟨⟨(R u71 Z321 71),(R u30 Z1519 30),(R Z3234 u64 64),(R u71 Z321 71)⟩,⟨(R Z595 u92 92),(R u57 Z2067 57),Z3716,(R Z595 u92 92)⟩,⟨Z895,Z2371,Z3964,Z895⟩,⟨Z1235,(R u56 Z2815 56),Z1235,Z1235⟩⟩,⟨⟨Z440,Z1585,Z3339,Z440⟩,⟨(R Z704 u94 94),(R Z2164 u122 122),Z3786,(R Z704 u94 94)⟩,⟨(R (R u84 Z1017 84) u92 92),Z2437,Z4015,(R (R u84 Z1017 84) u92 92)⟩,⟨Z1288,(R (R u57 (R Z2929 u49 49) 57) u58 58),Z1288,Z1288⟩⟩,⟨⟨Z483,(R u30 Z1620 30),Z3545,Z483⟩,⟨Z768,Z2227,Z3854,Z768⟩,⟨(R Z1127 u94 94),(R u121 Z2532 121),Z4048,(R Z1127 u94 94)⟩,⟨(R Z1390 u92 92),(R u124 (R u121 Z3026 121) 124),(R Z1390 u92 92),(R Z1390 u92 92)⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u3 3) u20 20) u36 36),(R u30 Z1507 30),(R u121 Z3150 121),(R (R (R Z164 u3 3) u20 20) u36 36)⟩,⟨(R Z545 u67 67),(R u37 Z1908 37),Z3633,(R Z545 u67 67)⟩,⟨(R u1 Z814 1),Z2341,Z3942,(R u1 Z814 1)⟩,⟨(R u56 Z1191 56),(R u56 (R u50 Z2765 50) 56),Z4140,(R u56 Z1191 56)⟩⟩,⟨⟨(R u7 Z340 7),Z1560,(R Z3259 u128 128),(R u7 Z340 7)⟩,⟨Z628,(R u121 Z2093 121),Z3759,Z628⟩,⟨Z907,Z2376,Z3972,Z907⟩,⟨(R u57 Z1245 57),(R u56 Z2875 56),(R u57 Z1245 57),(R u57 Z1245 57)⟩⟩,⟨⟨Z459,Z1590,Z3384,Z459⟩,⟨(R u7 Z725 7),(R Z2169 u122 122),Z3801,(R u7 Z725 7)⟩,⟨Z1054,Z2446,Z4019,Z1054⟩,⟨(R u30 Z1305 30),(R u121 Z2940 121),(R u30 Z1305 30),(R u30 Z1305 30)⟩⟩,⟨⟨Z493,(R (R (R Z1655 u92 92) u94 94) u128 128),Z3566,Z493⟩,⟨Z777,(R u124 Z2255 124),Z3873,Z777⟩,⟨(R u7 Z1139 7),(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58),Z4057,(R u7 Z1139 7)⟩,⟨Z1395,(R u121 Z3038 121),Z1395,Z1395⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2296177 ok2296177)
