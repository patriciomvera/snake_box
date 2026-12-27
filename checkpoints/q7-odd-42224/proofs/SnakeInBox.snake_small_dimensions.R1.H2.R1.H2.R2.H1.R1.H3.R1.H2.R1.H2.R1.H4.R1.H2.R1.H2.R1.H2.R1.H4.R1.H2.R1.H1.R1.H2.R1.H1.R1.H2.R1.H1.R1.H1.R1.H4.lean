import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2313460 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 139649520484396) (lf 286725) (lf 286725)) (lf 26941055131685) (lf 5839167571) (lf 1007715)) (node (node (lf 1187857) (lf 14228676692) (lf 1187857) (lf 1187857)) (lf 34088551858198) (lf 4501428942933745877018) (lf 9445872513900345131228)) (node (node (lf 118209782161559) (lf 138553901154406) (lf 118209782161559) (lf 118209782161559)) (lf 96114251522628260181950494) (lf 53332488618016) (lf 3227927)) (node (lf 53330676293663) (lf 8486466157489704943750) (lf 8255299691) (lf 12214919222))) (node (node (node (lf 1409359877) (lf 139650057355316) (lf 1409359877) (lf 1409359877)) (lf 1433647) (lf 50583239802900) (lf 2056419)) (node (node (lf 3422724115) (lf 13893173320) (lf 3422724115) (lf 3422724115)) (lf 4501284810151336230954) (lf 68725987057749) (lf 141304358756543)) (node (lf 3959644179) (lf 1581121) (lf 9445746397716005126304) (lf 3244337)) (node (lf 123708011454617) (lf 1794253) (lf 68726792429613) (lf 14362001415))) (node (node (node (lf 319495) (lf 105565599039546) (lf 319495) (lf 319495)) (lf 3691421747) (lf 52232641372183) (lf 17114783927)) (node (node (lf 5704425491) (lf 15302516836) (lf 5704425491) (lf 5704425491)) (lf 68723570860085) (lf 1008927827197329612) (lf 141304224686273)) (node (lf 270233571573268492) (lf 811075) (lf 59930162274341) (lf 3342667)) (node (lf 12013887651) (lf 3984911095072614285324) (lf 132507057627309) (lf 100065759117336))) (node (node (node (lf 139271) (lf 109964048269376) (lf 139271) (lf 139271)) (lf 12550824083) (lf 123709622509721) (lf 16980599003)) (node (node (lf 117110136283269) (lf 123159664394326) (lf 117110136283269) (lf 117110136283269)) (lf 35738356244527) (lf 123710025195735) (lf 3326211)) (node (lf 3468267126628559306774) (lf 117111747322053) (lf 131407143526599) (lf 3162479)) (node (lf 1400875) (lf 1827023) (lf 13503516619794991923246) (lf 98967589650476)))) (node (node (node (node (lf 1106053) (lf 12080144436) (lf 1106053) (lf 1106053)) (lf 26941055082509) (lf 5839151123) (lf 811059)) (node (node (lf 3288473609) (lf 15033983072) (lf 3288473609) (lf 3288473609)) (lf 12953510069) (lf 14832853147) (lf 1139548161054703836)) (node (node (lf 7895918115861830975622) (lf 139654889193596) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 140200686117051) (lf 123710025179345) (lf 3277083)) (node (lf 4362346513) (lf 44535120437257) (lf 15906726115) (lf 12886007872))) (node (node (node (lf 4630618117) (lf 13087719478) (lf 4630618117) (lf 4630618117)) (lf 7449485359) (lf 121510330785941) (lf 1859763)) (node (node (lf 5570256915) (lf 125357748158536) (lf 5570256915) (lf 5570256915)) (lf 855786745484361882) (lf 8389402717) (lf 9445881521099734106302)) (node (lf 120409073901723) (lf 292768064666468384) (lf 6913040483) (lf 3277119)) (node (lf 1008911880453079192) (lf 1794243) (lf 13429788191944845393964) (lf 15301640199))) (node (node (node (lf 40133852209157) (lf 12482895930) (lf 40133852209157) (lf 40133852209157)) (lf 3959873587) (lf 51682885550102) (lf 2056315)) (node (node (lf 5704458261) (lf 1966287) (lf 5704458261) (lf 5704458261)) (lf 35738221977645) (lf 53332690034775) (lf 1157564759124213952)) (node (lf 414364153214566412) (lf 1859779) (lf 486444291670442020) (lf 3227987)) (node (lf 55528357404707) (lf 15906480325) (lf 139104127393965) (lf 13087473688))) (node (node (node (lf 385055) (lf 117660629778496) (lf 385055) (lf 385055)) (lf 32988906012708) (lf 123709622395033) (lf 17114816699)) (node (node (lf 1237015) (lf 138552827412566) (lf 1237015) (lf 1237015)) (lf 35738356211743) (lf 140202833862815) (lf 3227913)) (node (lf 14966595743) (lf 117111747289221) (lf 16175128777) (lf 3309935)) (node (lf 10994520702001000833058) (lf 53331750395921) (lf 132507192090799) (lf 11543273516)))) (node (node (node (node (lf 1204359) (lf 13893009460) (lf 1204359) (lf 1204359)) (lf 59927477723173) (lf 14295916691) (lf 2056437)) (node (node (lf 5436219409) (lf 15436636262) (lf 5436219409) (lf 5436219409)) (lf 12953510041) (lf 1810525) (lf 69827243663423)) (node (lf 17593863946260) (lf 105015911309487) (lf 141302345490593) (lf 3326245)) (node (lf 53328528744465) (lf 43985364615176) (lf 16040943787) (lf 1597575))) (node (node (node (lf 2508919334607006007301) (lf 116560447045686) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 7449600047) (lf 9003002018649834406036) (lf 16980549845)) (node (node (lf 12013756563) (lf 139651399532616) (lf 12013756563) (lf 12013756563)) (lf 1126002723126591642) (lf 8389369933) (lf 9408965512754617893054)) (node (lf 2214813717) (lf 35738289045536) (lf 6913024035) (lf 3211591)) (node (lf 2617548835) (lf 1679437) (lf 139104127639781) (lf 1966087))) (node (node (node (lf 3020038157) (lf 123157785346106) (lf 3020038157) (lf 3020038157)) (lf 12282405043) (lf 9076798002144061571222) (lf 8389615675)) (node (node (lf 3556941829) (lf 17047347326) (lf 3556941829) (lf 3556941829)) (lf 68723839311917) (lf 53332690001951) (lf 3187075)) (node (lf 4228128799) (lf 55531042054213) (lf 1099008066820260036) (lf 3211615)) (node (lf 55528357404677) (lf 15906480269) (lf 9298240007368015970476) (lf 116558433779736))) (node (node (node (lf 1433745) (lf 16107700288) (lf 1433745) (lf 1433745)) (lf 12148170901) (lf 1794139) (lf 68727664902236)) (node (node (lf 47830836387863) (lf 16107962464) (lf 47830836387863) (lf 47830836387863)) (lf 34638576148527) (lf 9371954918371161129118) (lf 3195149)) (node (lf 12819095703) (lf 8412634141899923931268) (lf 1974501) (lf 3219847)) (node (lf 129205167038635) (lf 123709085556937) (lf 8855513644349823500462) (lf 13892943916)))) (node (node (node (node (lf 1597603) (lf 125356405981236) (lf 1597603) (lf 1597603)) (lf 11611226252) (lf 51132995625029) (lf 2056439)) (node (node (lf 114359947894924) (lf 16913031292) (lf 114359947894924) (lf 114359947894924)) (lf 1482905) (lf 68725718605909) (lf 69827176415294)) (node (lf 88520954929301) (lf 140200551833775) (lf 123709622460577) (lf 3326247)) (node (lf 123705863954585) (lf 876635) (lf 68726792478821) (lf 1105999))) (node (node (node (lf 107762072780933) (lf 126456051843126) (lf 107762072780933) (lf 107762072780933)) (lf 35737416622125) (lf 1761367) (lf 16443416757)) (node (node (lf 1677893651) (lf 14362992726) (lf 1677893651) (lf 1677893651)) (lf 4362575931) (lf 123709890928845) (lf 141304358904033)) (node (lf 4093911061) (lf 1597507) (lf 15772442787) (lf 3195211)) (node (lf 2886000675) (lf 5436448781) (lf 132507057823949) (lf 17046683655))) (node (node (node (lf 112711552868493) (lf 138550948364346) (lf 112711552868493) (lf 112711552868493)) (lf 12550856883) (lf 123709622509781) (lf 8255266875)) (node (node (lf 117108257235091) (lf 126458065109076) (lf 117108257235091) (lf 117108257235091)) (lf 8389107765) (lf 69825364418591) (lf 3252619)) (node (lf 6375596059) (lf 55530505150469) (lf 61029808136231) (lf 3342687)) (node (lf 56628540137507) (lf 778319) (lf 69826438324327) (lf 126454038577176))) (node (node (node (lf 1433759) (lf 13423370312) (lf 1433759) (lf 1433759)) (lf 34638307680279) (lf 6241869851) (lf 68726725247036)) (node (node (lf 84023517438318590189256710) (lf 16107995236) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 69823216705567) (lf 53332622934096) (lf 3260687)) (node (lf 2214846489) (lf 98531217821735768159698950) (lf 7449976939) (lf 11543830572)) (node (lf 1053937981860438178) (lf 132506252353737) (lf 16175194321) (lf 125355869110316))))) (node (node (node (node (node (lf 548869) (lf 100067638165556) (lf 548869) (lf 548869)) (lf 59926672416811) (lf 6107603027) (lf 1007699)) (node (node (lf 1140957193) (lf 14362001475) (lf 1140957193) (lf 1140957193)) (lf 30239925518358) (lf 14967087323) (lf 1153060609606975724)) (node (node (lf 118209782145171) (lf 139653412798566) (lf 118209782145171) (lf 118209782145171)) (lf 106115691405495) (lf 123710025212121) (lf 3277079)) (node (lf 2214797329) (lf 1646665) (lf 7449960491) (lf 12482723847))) (node (node (node (lf 2483101701) (lf 102266795671606) (lf 2483101701) (lf 2483101701)) (lf 3288719403) (lf 46734747664404) (lf 2056403)) (node (node (lf 5570207763) (lf 116561655005256) (lf 5570207763) (lf 5570207763)) (lf 4501284810151336230938) (lf 6510321749) (lf 140204310388927)) (node (lf 6107389979) (lf 35738356260913) (lf 9445746397715736690848) (lf 3309873)) (node (lf 123708011454609) (lf 1925325) (lf 59930162339885) (lf 14362402902))) (node (node (node (lf 581639) (lf 12482797626) (lf 581639) (lf 581639)) (lf 3959857203) (lf 51682885648454) (lf 16577781975)) (node (node (lf 46732801122323) (lf 15435874383) (lf 46732801122323) (lf 46732801122323)) (lf 4094124077) (lf 1135030266232520908) (lf 141304224555201)) (node (lf 414348759649124364) (lf 1614019) (lf 59380406698052) (lf 3178833)) (node (lf 15235113123) (lf 14027432133) (lf 139104127590605) (lf 102264782405656))) (node (node (node (lf 253969) (lf 12885549120) (lf 253969) (lf 253969)) (lf 1482805) (lf 123709622493385) (lf 16980598971)) (node (node (lf 810731505810817156) (lf 125358687682646) (lf 810731505810817156) (lf 810731505810817156)) (lf 35738356244511) (lf 140202833862875) (lf 3350935)) (node (lf 10805829787) (lf 125908377215173) (lf 1108016365720846534) (lf 3211631)) (node (lf 58827026571307) (lf 1958095) (lf 13503584176538449985582) (lf 100067101294636)))) (node (node (node (node (lf 1204357) (lf 13087703092) (lf 1204357) (lf 1204357)) (lf 59926672416805) (lf 102157552558725185994768402) (lf 679987)) (node (node (lf 5435957257) (lf 15301640259) (lf 5435957257) (lf 5435957257)) (lf 1499317) (lf 14967070931) (lf 1153060609204256988)) (node (lf 1253401) (lf 140200686117047) (lf 141302345490649) (lf 3178789)) (node (lf 6509830161) (lf 43985364631620) (lf 16846266603) (lf 548871))) (node (node (node (lf 2483200005) (lf 109963377180726) (lf 2483200005) (lf 2483200005)) (lf 7449468971) (lf 121510599237781) (lf 1728691)) (node (node (lf 10134659219) (lf 126457259802696) (lf 10134659219) (lf 10134659219)) (lf 1126004372998078634) (lf 68725718556749) (lf 9445881521099733975230)) (node (lf 120409073868947) (lf 35738289143856) (lf 7181475939) (lf 3350935)) (node (lf 1008911880453079184) (lf 1925315) (lf 132507057873125) (lf 15301927012))) (node (node (node (lf 40133852274697) (lf 13893058618) (lf 40133852274697) (lf 40133852274697)) (lf 3691405347) (lf 122610110881991) (lf 8523849851)) (node (node (lf 29138736029701) (lf 16912449615) (lf 29138736029701) (lf 29138736029701)) (lf 4362575925) (lf 69825498701915) (lf 1157564758318907584)) (node (lf 1302559) (lf 1613893) (lf 59380406452260) (lf 3277139)) (node (lf 55528894275619) (lf 13758931085) (lf 9298240007368016167116) (lf 109961363914776))) (node (node (node (lf 9961593105864873607174) (lf 123158187999296) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 32988906012692) (lf 977398781112287384) (lf 16846250171)) (node (node (lf 30238247673875) (lf 139652339056726) (lf 30238247673875) (lf 30238247673875)) (lf 69823350956087) (lf 140202699612375) (lf 3293449)) (node (lf 10671579287) (lf 125907840311429) (lf 1974503) (lf 3342703)) (node (lf 10994736874783114616866) (lf 53331750363153) (lf 140203907735783) (lf 13087637548)))) (node (node (node (node (lf 1335431) (lf 116560312827956) (lf 1335431) (lf 1335431)) (lf 59927477723149) (lf 14698602707) (lf 2007267)) (node (node (lf 10805715085) (lf 1966147) (lf 10805715085) (lf 10805715085)) (lf 1499289) (lf 53332555817045) (lf 69826438225983)) (node (lf 13745371906056) (lf 140200551866551) (lf 123709890961617) (lf 3211559)) (node (lf 53330676293657) (lf 14564270279) (lf 15772442795) (lf 13422362631))) (node (node (node (lf 10000375941) (lf 117659958689846) (lf 10000375941) (lf 10000375941)) (lf 12819226795) (lf 9002984002601856041108) (lf 16980549813)) (node (node (lf 14161240211) (lf 14227767375) (lf 14161240211) (lf 14161240211)) (lf 9224227823600260169882) (lf 123709890978005) (lf 141304359002353)) (node (lf 4093911067) (lf 35738154827808) (lf 15369789603) (lf 3227975)) (node (lf 2885984291) (lf 5436448837) (lf 130307900350637) (lf 1966215))) (node (node (node (lf 3020005381) (lf 125356808634426) (lf 3020005381) (lf 3020005381)) (lf 12550840499) (lf 9076770979996205891734) (lf 8523833451)) (node (node (lf 5704425477) (lf 117661971955796) (lf 5704425477) (lf 5704425477)) (lf 8389140541) (lf 69825498701855) (lf 3195139)) (node (lf 6375612447) (lf 46734143692805) (lf 1892455) (lf 3244383)) (node (lf 55528894275589) (lf 1695823) (lf 9298226494919463764140) (lf 117657945423896))) (node (node (node (lf 1695889) (lf 138551351017536) (lf 1695889) (lf 1695889)) (lf 134152566751380) (lf 6376104027) (lf 68727664902204)) (node (node (lf 47832447000599) (lf 138553498501216) (lf 47832447000599) (lf 47832447000599)) (lf 34638576148511) (lf 9371950412022486253726) (lf 3162383)) (node (lf 14966579351) (lf 56630687899719) (lf 1876169) (lf 10200743943)) (node (lf 102816082649251) (lf 132506252353741) (lf 9372022478413690945710) (lf 116559775957036)))) (node (node (node (node (lf 873787397950718084) (lf 126455917625396) (lf 873787397950718084) (lf 873787397950718084)) (lf 15839109290) (lf 46734814781461) (lf 2023651)) (node (node (lf 1204243) (lf 17046683715) (lf 1204243) (lf 1204243)) (lf 1581209) (lf 6241869909) (lf 69826371108926)) (node (lf 972865490711134356) (lf 140200551833759) (lf 9445746397716005191888) (lf 3244331)) (node (lf 123708011454623) (lf 12175328519692063703106) (lf 59930565189677) (lf 1695879))) (node (node (node (lf 1105927) (lf 16107618358) (lf 1105927) (lf 1105927)) (lf 35737416605713) (lf 52232641470535) (lf 1135041811574325428)) (node (node (lf 29138736029715) (lf 15033172047) (lf 29138736029715) (lf 29138736029715)) (lf 68723839311931) (lf 139103322218709) (lf 141304358904001)) (node (lf 6241394709) (lf 565315) (lf 8634112179769926238370) (lf 3244363)) (node (lf 3422871587) (lf 6241755205) (lf 132507057823917) (lf 17046757502))) (node (node (node (lf 112711552835717) (lf 139650460008506) (lf 112711552835717) (lf 112711552835717)) (lf 12282388643) (lf 119311441764553) (lf 8255135803)) (node (node (lf 117110136283283) (lf 16107864148) (lf 117110136283283) (lf 117110136283283)) (lf 8389107757) (lf 105784551419033653416149022) (lf 3260675)) (node (lf 4228112407) (lf 55531042021381) (lf 60480052543558) (lf 3178861)) (node (lf 56628540203047) (lf 909391) (lf 61030076833839) (lf 16107372568))) (node (node (node (lf 1695903) (lf 1695811) (lf 1695903) (lf 1695903)) (lf 30239992635415) (lf 6376087635) (lf 139105067180253)) (node (node (lf 84023517546408279781031942) (lf 138553766936676) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 69823216672815) (lf 436900847076114464) (lf 3293455)) (node (lf 4362346527) (lf 127008023060679) (lf 7315742819) (lf 12080021511)) (node (lf 1053944579064430763) (lf 132506252353681) (lf 17248952557) (lf 126455380754476))))) (node (node (node (node (node (lf 548899) (lf 102266661453876) (lf 548899) (lf 548899)) (lf 59926403964965) (lf 5704933395) (lf 1007667)) (node (node (lf 3288473613) (lf 14362894422) (lf 3288473613) (lf 3288473613)) (lf 34088551759894) (lf 14832853203) (lf 1153060609606975708)) (node (node (lf 118209782210711) (lf 16913399932) (lf 118209782210711) (lf 118209782210711)) (lf 106115691405487) (lf 123710025212113) (lf 3195163)) (node (lf 4362346521) (lf 44535120453701) (lf 4501501009324950700074) (lf 12483354682))) (node (node (node (lf 4630585349) (lf 105565330604086) (lf 4630585349) (lf 4630585349)) (lf 3288719399) (lf 414377900465750036) (lf 2056371)) (node (node (lf 1812127763) (lf 117661166649416) (lf 1812127763) (lf 1812127763)) (lf 105015911211163) (lf 68725987057741) (lf 140203773386943)) (node (lf 10404369013426501148690) (lf 35738356260897) (lf 9445746396616225063072) (lf 3326257)) (node (lf 864779649745617040) (lf 1794255) (lf 68726792233005) (lf 15033171975))) (node (node (node (lf 1237127) (lf 13087752250) (lf 1237127) (lf 1237127)) (lf 3557187619) (lf 51682885648406) (lf 16577781943)) (node (node (lf 1677893637) (lf 15436734566) (lf 1677893637) (lf 1677893637)) (lf 68723570860077) (lf 1135028616763703500) (lf 141303419248833)) (node (lf 414364153214615572) (lf 1630403) (lf 59380406698020) (lf 3211601)) (node (lf 124256760709283) (lf 14832771277) (lf 139104127590573) (lf 105563317338136))) (node (node (node (lf 253959) (lf 13893107776) (lf 253959) (lf 253959)) (lf 29140480991253) (lf 123709622493337) (lf 17114816747)) (node (node (lf 954846693886673028) (lf 126458199326806) (lf 954846693886673028) (lf 954846693886673028)) (lf 69823350956091) (lf 123710025195679) (lf 3178761)) (node (lf 10805829783) (lf 117111478853765) (lf 16175128805) (lf 3244399)) (node (lf 32438613270563) (lf 1712209) (lf 132507192090855) (lf 102266124582956)))) (node (node (node (node (lf 1335429) (lf 109963242962996) (lf 1335429) (lf 1335429)) (lf 59927477755949) (lf 14430150867) (lf 67076786634802)) (node (node (lf 3288604689) (lf 15302418532) (lf 3288604689) (lf 3288604689)) (lf 12282405017) (lf 14967070875) (lf 2089087)) (node (lf 18143619768341) (lf 140200686117039) (lf 123710025179297) (lf 3227941)) (node (lf 6510092321) (lf 40136872591368) (lf 15906726059) (lf 1597447))) (node (node (node (lf 4630683653) (lf 12214460470) (lf 4630683653) (lf 4630683653)) (lf 4228243495) (lf 9003002018649834406084) (lf 9224480056518695862450)) (node (node (lf 10403094675) (lf 16107765832) (lf 10403094675) (lf 10403094675)) (lf 1126004372998078618) (lf 6241820749) (lf 9445881521099197104318)) (node (lf 102265185853586) (lf 35738289143840) (lf 6778806307) (lf 3178821)) (node (lf 1008911880453030032) (lf 1925339) (lf 139104396091627) (lf 15435874311))) (node (node (node (lf 9739988966106397196292) (lf 116560715481146) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 3691405331) (lf 9076798002144061571270) (lf 8389615723)) (node (node (lf 46730922074117) (lf 16913129596) (lf 46730922074117) (lf 46730922074117)) (lf 68723839311925) (lf 53332690034719) (lf 1157563658807279808)) (node (lf 2214846491) (lf 46734412161093) (lf 130307497681093) (lf 3342675)) (node (lf 29140078338053) (lf 15906611405) (lf 9298240007368016167084) (lf 10201194520))) (node (node (node (lf 1187975) (lf 125357211287616) (lf 1187975) (lf 1187975)) (lf 29140413874196) (lf 1008925627905540248) (lf 16846119099)) (node (node (lf 47830433718291) (lf 125359358771296) (lf 47830433718291) (lf 47830433718291)) (lf 69823350956079) (lf 140202699579551) (lf 3326217)) (node (lf 12819095707) (lf 125908377182341) (lf 1892553) (lf 3252619)) (node (lf 102816082665643) (lf 12396576851988690042896) (lf 140203907735727) (lf 109962706092076)))) (node (node (node (node (lf 1335443) (lf 117659824472116) (lf 1335443) (lf 1335443)) (lf 3984766960640735870988) (lf 14430134419) (lf 2007251)) (node (node (lf 14026940557) (lf 1966275) (lf 14026940557) (lf 14026940557)) (lf 1581237) (lf 68725987057755) (lf 69827176546398)) (node (lf 17593863946248) (lf 140200551866543) (lf 123709890961569) (lf 3227943)) (node (lf 53330676293649) (lf 972891882211819716) (lf 9224444023324234498218) (lf 13422878792))) (node (node (node (lf 13221601413) (lf 123157516910646) (lf 13221601413) (lf 13221601413)) (lf 16040452267) (lf 9003002017000365523092) (lf 16443547861)) (node (node (lf 7748434236364146507923) (lf 14228774996) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 35738222026805) (lf 139103322218715) (lf 141304359002337)) (node (lf 6241394715) (lf 17248559295) (lf 15772475619) (lf 3342663)) (node (lf 3422855203) (lf 6241787981) (lf 139104127639725) (lf 16912449543))) (node (node (node (lf 5167751181) (lf 126456320278586) (lf 5167751181) (lf 5167751181)) (lf 12148170915) (lf 9076798002144061472918) (lf 8523833435)) (node (node (lf 5704687637) (lf 123159530176596) (lf 5704687637) (lf 5704687637)) (lf 4094074925) (lf 69825364451415) (lf 3219847)) (node (lf 2080595991) (lf 55530236715013) (lf 61029808365639) (lf 3277151)) (node (lf 10773132750418740527108) (lf 663631) (lf 9298240007367613317292) (lf 123155503644696))) (node (node (node (lf 1302663) (lf 139650862661696) (lf 1302663) (lf 1302663)) (lf 1499191) (lf 6241869907) (lf 68727664771132)) (node (node (lf 47832446984211) (lf 139653010145376) (lf 47832446984211) (lf 47832446984211)) (lf 69823216705591) (lf 1843297) (lf 3211535)) (node (lf 14966841503) (lf 98530627489893313900199942) (lf 1974473) (lf 10201653272)) (node (lf 129205167022243) (lf 123709085556881) (lf 16175194349) (lf 117659287601196)))) (node (node (node (node (lf 1089541) (lf 16107601972) (lf 1089541) (lf 1089541)) (lf 129753983303820) (lf 51132995510293) (lf 2023635)) (node (node (lf 1543675923) (lf 17047249022) (lf 1543675923) (lf 1543675923)) (lf 1531963) (lf 8389369947) (lf 572024230268092478)) (node (lf 1269787) (lf 7084410014100092207262) (lf 8302034753247350751392) (lf 3309867)) (node (lf 106113677861009) (lf 1695949) (lf 68726792478765) (lf 14227767303))) (node (node (node (lf 73735) (lf 138550679928886) (lf 73735) (lf 73735)) (lf 1369121227842879504) (lf 52232641470487) (lf 17114783975)) (node (node (lf 46730922074131) (lf 15034081376) (lf 46730922074131) (lf 46730922074131)) (lf 33539064504365) (lf 139103322218701) (lf 141304358772929)) (node (lf 6241624097) (lf 581699) (lf 1876069) (lf 3260747)) (node (lf 6644097059) (lf 7315497029) (lf 139104396091597) (lf 94568200896536))) (node (node (node (lf 112159850864772) (lf 12885450816) (lf 112159850864772) (lf 112159850864772)) (lf 12282388627) (lf 119311441764505) (lf 17114833147)) (node (node (lf 117108257235077) (lf 138552693194836) (lf 117108257235077) (lf 117108257235077)) (lf 1564735) (lf 105785658228184424664121374) (lf 3285391)) (node (lf 6375596055) (lf 97926090784102505085681668) (lf 60480052543526) (lf 3244397)) (node (lf 10846928735012479320070) (lf 1712335) (lf 69826438324271) (lf 138548666662936))) (node (node (node (lf 1695919) (lf 1597519) (lf 1695919) (lf 1695919)) (lf 34638307581975) (lf 8255168603) (lf 141304224653533)) (node (node (lf 118207768879251) (lf 139653278580836) (lf 118207768879251) (lf 118207768879251)) (lf 69823216672799) (lf 53332622934048) (lf 3326223)) (node (lf 35736342749209) (lf 7896134315035445444742) (lf 8255283307) (lf 12080701492)) (node (lf 1053944579064422562) (lf 8265082710607389065360) (lf 16175177937) (lf 16107536428))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 105565196386356) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 33538393350181) (lf 6107619411) (lf 811091)) (node (node (lf 2214731785) (lf 15033172035) (lf 2214731785) (lf 2214731785)) (lf 1107989974220161174) (lf 16846135515) (lf 1153060609606910172)) (node (node (lf 6715326495144419672198) (lf 17047617662) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 106115691405471) (lf 141302345490653) (lf 3244315)) (node (lf 6509830169) (lf 44535120453641) (lf 16040960235) (lf 12885426183))) (node (node (node (lf 2483134469) (lf 12214362166) (lf 2483134469) (lf 2483134469)) (lf 4228259887) (lf 50583239688212) (lf 1859795)) (node (node (lf 5570224147) (lf 123158724870216) (lf 5570224147) (lf 5570224147)) (lf 102816351084699) (lf 6510321741) (lf 9445881521099734106334)) (node (lf 102815008776339) (lf 35738356162593) (lf 1859683) (lf 3211583)) (node (lf 1008894837821472912) (lf 1925327) (lf 13429720636300764741676) (lf 15033491552))) (node (node (node (lf 1630343) (lf 109963645616186) (lf 1630343) (lf 1630343)) (lf 3557187603) (lf 47834259308566) (lf 16577650871)) (node (node (lf 3556974613) (lf 1966159) (lf 3556974613) (lf 3556974613)) (lf 8389107771) (lf 1826911) (lf 1157564759124345024)) (node (lf 414364153214615564) (lf 1728707) (lf 55531914428452) (lf 3342673)) (node (lf 29140078338083) (lf 14832738501) (lf 130307497500845) (lf 10201096216))) (node (node (node (lf 385031) (lf 116561118134336) (lf 385031) (lf 385031)) (lf 33538661720085) (lf 119311307448473) (lf 17114816731)) (node (node (lf 954862087049461892) (lf 16107880534) (lf 954862087049461892) (lf 954862087049461892)) (lf 35738356211759) (lf 140202833862871) (lf 3211529)) (node (lf 12819112095) (lf 125908377247941) (lf 1892581) (lf 3285391)) (node (lf 58827831877675) (lf 53331750395977) (lf 140203907735787) (lf 105564659515436)))) (node (node (node (node (lf 1597573) (lf 12080242740) (lf 1597573) (lf 1597573)) (lf 59926672416781) (lf 14698586323) (lf 2023669)) (node (node (lf 5436088337) (lf 15435874371) (lf 5436088337) (lf 5436088337)) (lf 1581239) (lf 9224371956933029675162) (lf 69827243663455)) (node (lf 144128933447761928) (lf 140200686117023) (lf 123710025113761) (lf 3309861)) (node (lf 35736342700049) (lf 43985364631560) (lf 16040943843) (lf 1105987))) (node (node (node (lf 4630814725) (lf 13893025846) (lf 4630814725) (lf 4630814725)) (lf 7449468967) (lf 8117540287063797563540) (lf 16980549861)) (node (node (lf 10403111059) (lf 138551887888456) (lf 10403111059) (lf 10403111059)) (lf 1126004372998013082) (lf 8389369941) (lf 9445881518900173848766)) (node (lf 119857371898002) (lf 292768064666468384) (lf 7181492323) (lf 3227973)) (node (lf 1335331) (lf 1053962173398220994) (lf 132507057873069) (lf 15436144742))) (node (node (node (lf 9740205138888510980100) (lf 117660227125306) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 3959840803) (lf 8191327264458147414166) (lf 8389615707)) (node (node (lf 46732801155093) (lf 17046683727) (lf 46732801155093) (lf 46732801155093)) (lf 4362575917) (lf 69825498701911) (lf 3162371)) (node (lf 2214846487) (lf 55530505183301) (lf 15906676933) (lf 3162463)) (node (lf 55528894341157) (lf 14832738445) (lf 8855504637150434525356) (lf 13892780056))) (node (node (node (lf 1302673) (lf 126456722931776) (lf 1302673) (lf 1302673)) (lf 32988905898004) (lf 1008925627771322520) (lf 2072701)) (node (node (lf 30238650343447) (lf 126458870415456) (lf 30238650343447) (lf 30238650343447)) (lf 69823350956063) (lf 8265145767599913156766) (lf 3178765)) (node (lf 14966579355) (lf 7822338331541218279556) (lf 16175112393) (lf 3187075)) (node (lf 102815948431523) (lf 12396644407632502292496) (lf 140203773485287) (lf 11543371820)))) (node (node (node (node (lf 1597587) (lf 123157382692916) (lf 1597587) (lf 1597587)) (lf 130303739125901) (lf 1744981) (lf 2007219)) (node (node (lf 14027071633) (lf 16912449603) (lf 14027071633) (lf 14027071633)) (lf 12953493657) (lf 6510321755) (lf 69827176546366)) (node (lf 17593863929864) (lf 140200551866527) (lf 123709890896033) (lf 3309863)) (node (lf 106113677910169) (lf 876621) (lf 1941613) (lf 1695751))) (node (node (node (lf 13221666949) (lf 125356540198966) (lf 13221666949) (lf 13221666949)) (lf 16040583343) (lf 9003002018649834291348) (lf 16443547829)) (node (node (lf 1220629) (lf 14362001487) (lf 1220629) (lf 1220629)) (lf 35738222026797) (lf 139103053766869) (lf 141304359002305)) (node (lf 6241345557) (lf 140750441922720) (lf 15504007331) (lf 3162443)) (node (lf 6644080675) (lf 7315529805) (lf 139104396091621) (lf 16912539772))) (node (node (node (lf 9887797121270329483268) (lf 16107651130) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 12148170899) (lf 9076798001593970114710) (lf 8523833403)) (node (node (lf 46732801122309) (lf 125358553464916) (lf 46732801122309) (lf 46732801122309)) (lf 68723570810925) (lf 52232909938719) (lf 3227907)) (node (lf 4228112411) (lf 55531042086981) (lf 61029808365607) (lf 3318163)) (node (lf 10773348923200854310916) (lf 647239) (lf 1957999) (lf 125354526933016))) (node (node (node (lf 1433735) (lf 13422362691) (lf 1433735) (lf 1433735)) (lf 34638307680295) (lf 8255152219) (lf 563017030879117372)) (node (node (lf 47832447049751) (lf 126459138850916) (lf 47832447049751) (lf 47832447049751)) (lf 69823216705583) (lf 53332690051105) (lf 3244303)) (node (lf 1318945) (lf 98531217785703672605851654) (lf 1925227) (lf 11543085063)) (node (lf 837765199746654370) (lf 132505178579089) (lf 132507192107217) (lf 123156845821996)))) (node (node (node (node (lf 872488965) (lf 138550545711156) (lf 872488965) (lf 872488965)) (lf 15839109260) (lf 50583239802948) (lf 2023603)) (node (node (lf 1812111379) (lf 13422420040) (lf 1812111379) (lf 1812111379)) (lf 2287666513556575436826) (lf 53332555767885) (lf 141304358953151)) (node (lf 3959676955) (lf 9371810785588483047582) (lf 9445746397716005191840) (lf 3178801)) (node (lf 123705863905425) (lf 1679555) (lf 68726792429645) (lf 14228185172))) (node (node (node (lf 188423) (lf 139650191573046) (lf 188423) (lf 188423)) (lf 1466419) (lf 47834326425623) (lf 17114783959)) (node (node (lf 3556941843) (lf 15301640271) (lf 3556941843) (lf 3556941843)) (lf 4094124085) (lf 139103053717709) (lf 141304224686305)) (node (lf 6241624085) (lf 680003) (lf 59930162520101) (lf 3293515)) (node (lf 3615787041520735256611) (lf 7315628109) (lf 139104396091565) (lf 98966247473176))) (node (node (node (lf 112161729912964) (lf 13087801408) (lf 112161729912964) (lf 112161729912964)) (lf 12550824099) (lf 123709622509769) (lf 16980599019)) (node (node (lf 117110136316053) (lf 139652204838996) (lf 117110136316053) (lf 117110136316053)) (lf 35738356244535) (lf 105785658223678075989245982) (lf 3293443)) (node (lf 6375858207) (lf 97926681079912863791333380) (lf 56631426072614) (lf 3309933)) (node (lf 10847144907794593103878) (lf 1695943) (lf 69826438291503) (lf 139648178307096))) (node (node (node (lf 927837191354318982) (lf 14227767363) (lf 927837191354318982) (lf 927837191354318982)) (lf 34088551858214) (lf 6376087579) (lf 139104664527069)) (node (node (lf 118208171548823) (lf 16108011622) (lf 118208171548823) (lf 118208171548823)) (lf 96111964126363120197550110) (lf 53332622835744) (lf 3211543)) (node (lf 53328528793625) (lf 8486430125394151096454) (lf 7449960547) (lf 12214255623)) (node (lf 1417261) (lf 1728595) (lf 1153054011731837136) (lf 138550008840236))))))
set_option maxRecDepth 524288 in
private def p2313460 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x172183c30700fd262e2ba8870931315d43fe498786120ab24c2c3090d55260e2df86829303103c218497f8342046a4bec401084525ee31f84508e0b1dc438249798c5e171434149778946109a272c4e5091d25d614c89738536201a440c881003525c6294854692df1e7c45a807e908b21143c2801a92db1ad4435496b8aea20724b4c57511f1259e40c856f10392596319863911b9258e0b7812e92c30bd434c495f80d60e6c37a87710e71257632e868292b712ec2184959881a114a4abc36d08692556251894d831a13f24a1c6630c5925060b580af020d1bf626784fc8dab1034228457d881a11321acc0d9082210c20a5c4af0ce904de0cf807e80b7016c2be88af06b204dc415814b0d5618fc41588a50c3e183c37e86d492531004490c4af08411bf607986fd113f24dc44f491980d6013c379876f0dc9227e0c281108e6b157430482828297052c37ec29510c11b8e294894c8297175c2f588ab05ba17b43ca88a10ae222a4294855b0aba076c0a586050492211c18b807f05a619d424889410dab0a643e5414b85ba227c43b87930502052c1688919065a0cac1ba814f011a10ee39a820580d61b8c37e414b85ba227c3c982d305020cb40a7892080b715f445783590bd622ac09b85ed0bae203402d8205105609040a58268840b0b04166894282970b7441582410f2a22840a58847062e0c2403f886101020b34135802b0409052e16e882b04821e5445082c1029609ac187802b00fe0204102c89f10ee1e4c140827f013a076c0ec80070da615c436a88a90dea1cc4294806b0ab603dc1ba405b86b217d409b882b101a09042be88af0bd622ac2f385ed0bae227c3c986ab0c7e016c4238651058209a421d886105be19cc14082a1065a053c102892088770904160826904d600ac4528337125205dc32882410f2a228444f88770f2614a40e5855b0aba18340ed8409087e10ec00382810da60bcc36a86f500d6020403f819b114e243625484fc80b722ac30f882b101a09043ca88a10ae222a4294855d03b6254c3f6895510c20b3412089530f2a228444f88770f26016c03f8081121a1b3c36986d10daa1c7c37a823d00d60ba4195405b8482254c3f6861f0f2a228443c82ad0556087c093812903de0ebc02d801a92ab0ab410f833702c6024c03f495385ae25460e78268929f066c0d1807e82970b741608651053a20ac120889f0f26218418e814b12420a843398203065504de2be88af0c8204dc355494d8b4215124a5c24304d525260c9832c92830cb40bb8193114e245e1fd8520826f0c2c4308313108e0aec16e8137101a0a343e586d9830a0cb209bc2bb0ca20b7412182a304d604dc33a457d9282183c31886330d56228c406857d10560c2c1898861108e1b5e12182b501aa09aa2bec9410c1e1aac319880d0c5e22a41ac85eb11560b7431888a30c2a1e54450887906fe17b4120857d114a245c22b457d848214a416e866f10ee1e4c200828104fe183407a80f703b6076436b857d0db21d6e06a826c8db3073c0e98541000e107c36783bf0da21d6c2d446d78f2a228444f88770f2615142a181d306ae001c36986d70daa1b6437a873b00d6020403f8317108e196432d839a928f0634196494192820d624a2c5f50d01250e4308309108d25062fa8682823f05240a280530242047c49fc00700d61b4c3b886f4927b001c49dc6d90dad24d6120826a924712dc25f83ae922f03a41404359922e22bc1ac87ed0d4e18f4455863f0c3e18743078923126a1a0a49cc06f00e20c7249ac8a5114221e42cb85b70b5a16f445483af0a5215142a181cf0696203449a88a308021a142488421126f02dc1394935896e10b421a80df08d9248e3538917115e183c4508879124616b42de83af126712d4342493186ae24be003839b0dae1db439d49238d4e183c48b8922925712ec34044c5875a131248bc6a706b21fb4320882b0d5a0b7430e8795114221e44958861061e0c34184807f108e092432882c505420a8c339867503c204742cb84910bfe245c24783f7075d24b6328867292571e4c43b889f0d4e1ab416e863f114a1904415863d11560d643f68919125315c4454491985a2168429485450a8619cc33c81d103921814326864f07760a041cd80f50e821b8600386e30dc10d6635686a706b216fc4578641105618f4455863f114a0b7448c88610612211c124828101e60a6c3e549198b2e07fc16e889f0f260b4c33986051231249e3288925857619ca1acc6a70c1e190441581ff0c7a22ac31f88a50d5a0b7444f879306b20c54186884710c209244928919924203dc14043598d4e18f4455860f0c8220ac0ff86ad05ba18fc3ca88a112320d6403f814b062e0c3c4238861124a227c3c98920924b0aec491c683115d248613f832b065a076c48fc08d123b01ac11e86f30ede1c7a1acc82b114a0b7444f88770f2602042ff83e507f6229c34188af123a1804328864d0c9e211c184886104fe0a0448981db03b203d403585710dea22a436a86d30e72001c1cd859f06b2150a48ec2810ae222a4294860d087a246e25484f892331e544508249108e0c5c03f85ff012a087a48bc5e70b2a186c35343ab8756006a48ac0f3088d244e07b84d105d22446222860b0501243e24b84c909f9243612082cb04d209ac0e981cb017e001a485c3630859) (ReplayFast.packedGroup 6 0x92434541dd808207720efc04103bd102e19f840a8bc70f6c2f143ed87aa0fb21afc33b06bd17861ed85e089bf0f6426f44db87b2136a26ec3d909b90d7619d835c809f00f4027404d807a01321bcc04306f10dde021837686eb010c1ba43ef87aa0fba07dc03f01f503e601f80f88e530c4c39449f78c6227da1b7c34306dd0ff61ee83fc821301140844107808a041a2f8c3e30be113c61f084f086e30d0c1b8453b869214ea279c3e109e513be1f084ee87030d141c0437d868a0df22f9c3e30be50dfe1a2837e950308d454049df87c2277a4a0c04512812c2e273851e96130b64583c4af15212c1620080f308891be637c806a960703e44f4c00713d21bfa394c6410cd21ac217fc72905fd2c06079884e8da71b4c0034aff816e263a57ec5d70ab92bee067826a95f318242a24af78c9619c257ac2d9095e2a1a367c00703ae1b3c3b7870a95e70b64571c4af15c52bc61208aef85b209aa576c4e715d70fe422f851a95d307bc1554ae78cd60aaa49dc00712761c1a39cc39b0bc21ce43b8876295cb121c24186aa95c703545434ae1808a1eec320828695bf17b42ff4a8b90962a2a56ec25915b719ac56cc1f105552b5e2f386a8878b0f141e685fe95ab033c5204ad38cd6161c2c686a90c3e0aaa568c12f05592b3e18486ac959b136426a895e9597106c20f4ac98ff22b1e2b887fc958b13e41c284429587187c22b44558d7a2ada227c44f0c3a1152394c72900d51be63b386f8958309f422342af83da0aa6157862505512afe243848905592af62e085fe95770b7453d87bb060e216a55cc2dd066d2ade1848336956b179c2d785fe95670b64558c0d512692abe200841e955b0b74155441b8c0e106c2a34aab89222a42554c2dd0bae1a5a242c4850906113218dc6230d4d0c6618c831b00fd2a9e2008aa586e6111a551c895075d1abe2b885d28d5b1abc30c86ac954315d42354a9f81aa28a254ec57510c12a6e30786a69533168433c4a978cea180c20f4a958802111a549c57111d92a463258674951f03a42284a8d892228fa545c78500fd2a262b88870950f272c1354a8581d2131c2284a838c8e18b2540c59103f129fe0f781c494fb101c264844294f7192c34c4a798ede1b3c003472f8eda1cba53bc2dd04fd1ba63b686e894eb18f429b862c93ff188c1a386150d0a1a0c24289fe94e718643078a718b7a1a02537c45308aa104c2784a6d85be0cb2535c0d5147f28fc1354a69886a10bc206846c94cf1944532c4a90ce9298e165887494c30b3443a47418e820e6a52fc25304e5297612182b504d5296e120828294b318742164a57881a116c2184a55896e123a529c3eb071d266632882bb0ce90b06160899894a3031c08b4437819e045a217c42f0c2a10da527c0e9022129361a88422949714bc298892e9493180c2104a4784822802522c0ef01d624fa521c2c1129528961a88a24948309b451fc60b084128f6079828094770dcc2af4a39830e140251bc2df12f928d6079811092470afc13546f58dea01aa0d6c65d11a2197c44e841911be248c30881ac946714a42ad4a318c46184429283c3085906b60d68906945f03f405a4a2d84920b7c13f4a2b8aea22c239ec18d0665106632e84190e7928a62008420944f1b044834a158796154220cc65d0832283650688fc92fb0ae436c441986a20e0c20c473b8e760e6a20cc419142a189430882728833192405b84230c0e182c21384190b2e124432e897d11d6285420b866310b61a1c14c8295051621d441f82df050203a4483865d11a21eec44e86230c3215ac35f837f08de114a512c5290a85288e0c981109443035450fc4a3143128762a386070845286e1a8897c94330d442134a17819e108a50ac65d1042198c42d82bf01aa252a509c57111f928462de8906941f1974506c571120d26ee1a8873d937622c21f8c46907e11b761cd86dd0e79282e3008544843b07c410e4137833204da504c03f00820a0a503c5450c0219ca4d9c1ad0d060f1c4d949f7896e27da502c0cf04dd280e12c83030559280616b826893ff0f342c683ae93fb02b44fdc489025d27e603583010e531be43b3872893ef103c21a49f585d60caa4f9c40f085927c606e843293df188435449a18cba268239bc3fb0a451b4636887370735106630684190a8527b612182b504d127ae294854493d31dc436949e7855a123435849e58c9619ca4d8c16d025906b634386850b5a16f44d841a9835201bc0d649e38112021c19849e18af215fc2a149df82de123427849dd880211124edc38d01160e2a4ecc0cf13af09ac305842293ab195c15049d38c0a1a624e8c8db0d7e2352345c2f505011a1e34386110d15273e35f8982939b176434a49cb8c0a19d2188c1ed0621272635b895c938f0dec22b49c58e720e6a188c3110555270e15b885893830c5418b807e937f1ad44dec4e70c7e1aaa4ddc575120d26e6331866912110c1e1828306936f1b0442b49b5899e1a621f8c3f10a4926ce32f89b18cc20eba4d7c2c9056a1f924d6c30d061e01fa4d5c1ef043526a616482cd0ffd269e2cb84910d0126961e483c70d01268e32e8680934317ac354499f8aea1eca4cec37b0c86114a4cdc64b0b4219ca4ccc6510ce9265e30c82ac932b262c430499392e221b24c8c30b0c821aa24c7c24104d9263610c821b07a2)) (q (ReplayFast.packedGroup 6 0x31c4914c0d8c0a1a5a605c407081224ba604c64702022562603c1f50389301639d84d70dbd300e07880ed127d3006125824d0da52af61fb8abc97ff18e406f8a5e97fb139c2be4ad78cd61ae4189864115ad2fee175869897f3175c2ad4bf7899e1a525fac5430c0e107a5f9c4990ce915fe2bf860c85e70bcc17886de97e316e42d58b3297df128433a4bed880a108a2f4c5e90bfd2fae0a7815d09f90536171814d065922661278898829b05341514be984521ce25f3c52b0a852ef612480ef17792f96303855e97c7179c33286a697c31cec296893c97bf0bd434b4bdd8b4e2f6e1cd875e97b3100c20f45dd8bba1a5a5ebc7b91136257a5eac18f06652f4e47c88ed0d7223f25e8c1b70c192f3e12b879e979b0cfc19d841e979728243bf4bc9917e222c3d4895e978f18cc3424bc58096045a4e3c643138d2f0e0c786de86df15bc1b74bc182fa0cb25dfc63711f52ef617982809777233400c800f002e1faa5dcc4c70d31217e45a885e966f198432f87cf001e2cda5dbc62f0b6e1a025a3cbb1168d2ed659f85bd10e12ece2df85c915452ec62db85c3154723245514b4791f223042de8019001e2d1a5d7c81d0b6e20625c8c5bf17212eb61fc852097571ff42db87f89753197c3308b40974f090c57d4ba585fa0bec37a4ba382b6044259bc7cf0cbe198459b4ba184860ad41514b9f8572251a5cecb6d0492209a249c49309f92e6e01f803d02292e6635b86c311e925b64b68874972f2e5448386bf11e92e5635a86b311e12e4e1da83b3084d2e462e288f8971f0d1c1a4862c971b0f541ec84fe97170ef42134b8988420eec2114b878d861b044784b85827a10825bbc4030246126c5bb848097072ddc26d4b81867e0cec2114b7f82fa0b8c1964b7d944e21d43598870944f1adc5134b7b8b8a18bc3444b7982fa05740884b77880611cc2104b75819e29725b9c4cf01f527a64f480fa96e305440a9869896df0f6c1ec869496db0cfc1a0860c85f3195c26982f896d7100c249842085f30be434c4b698cbe16c4344485f801e217a5b3c2e512f92d962638444967f219459f4b6388022d625b0c03f007a044a5afc2ed05de1b7a5aec3ed0da21d0a5a0c81116812d6e4178019001e005c3cf4b598192128c2104b57802a00340724b558926127c3a04b5387d60f9c59e4b518dbe1ccc1bb4b4f8a52157a5a6c35114392cce0078b32969716fc3434b3d8996134c4af41bf83ca14c40df4b31916a2cf45984b498fe21ff42de8b3b801e2cea5a3c0170ecd2d1620284209687204434386850b5a16f43308b418032005c0078770967f006400b800f0f19196632c82a0966b212c59e8b348e3b160c0f5c0070e3a07aa59ec6850d0e197c33085c9001d2cee00b80190ead2ce6313844c966f006400b87c8966b1a14343865f0cc21724599c019002e2112598c6850d0e197c33085c910bf006442f4b2f83ce1ce2596c4c709f92cae26386aa88770f5c21d837896530ae416787e4964f18443118430964b221c45d87a5127d2c8e3258a7b065a0cac33a815308e6136c0468b21840a1d6258fc3390e9a24fa58ec5250d42147258dc40f09c62c5256dc26115b6005a58cc41104c210bc21680ad162f18441564b158cda123a589c44f08a2190c1bf4a2f84c2097c1d4490b8c6a242a10bc0d9145d00e610b803896230914123893c961f19b40948a02961b0f341e4843494ab19b443e82ac938b19a415549878cd2261a272c40f0cda04a425984e4932f187c4cb489d8996133c3a086dd0dee1b8444cc52d0c19225631a8550912319e4339849d0962193439d488d8c22188c21948898c2e18ac21a488584820a02440c24104fd21f609583a890f322d40f781f1001e217e00b879a90530d0c21a41d794f224f4385873b0b3e075a405c86503e2003c43281ef03e2005c3c6401b8f66006a3d3c7a710511fae3db880a8f931dd43e4479f8f021faa3c6c7890f191dc63be87708f371e7c440476f8f461dba3b6c7af0ed91d9e3d587668ec31eec3b047578ef21d5a3a7c7950e9d1e463308a54875f1e6c1d7474d8f321d32395c03b0e550d16023834486731e3c19c438187be0e021bec3df06f90dfe1ef837e86f30f5c1bc437787ae0dda1bac3d706e90de619e837886ef0cf41bb4375867a0dd21d7c791075d006600c83ae801f003c1d74017802e0eba00dc895003520a6444801a9017226400d47c98f92006a3f5c82900351e3642f801a8ee3202c00d476f910a006a3b6c89100351d9e446801a8ec3227400d47578fd6006a3a7c87900351d3643e801a8e571e3400d43a98752006a1a2c34500350ce619c801a868f0d1c00d439f873e006a1a1c34300350d261a4801a8e4b1cac39247198e561c62388c72b0e211bb639586ec87371d5c1cd406b8eae01aa003c757000d1bae3ab86ea8db71d9c36d440b8eda102a38ac76d0e291c363b6870c8e031db438047338eda1cca3a5c77113891b4e3b886d28de31dc437846f38ede1bca3a4c76f0ec11cfe3b7874e88171d2420546fb8e9a102a37bc74b08150e6e39f839a80d71bec03546f38de601aa36fc6f700d5001e36f80068db71b6c003411f8586047a522c03f14891ce61ed873894970d0452549b3868626ca4f3c66d13cd246601e8918946312e45184a55881e295210ec5b504390c4612c83108d17) (ReplayFast.packedGroup 6 0x26cc34186210aa133360b5810892b711644ad4ccb89c6199c3554cc981aa031c3e84cc785b20b2c4394cc58c962992660c2530559304e20684590c6212ec6094a158cc619b45dd431b87be0f841f1863f0636115a1e8c3d1142932f616182a2995f0ebc00b8019068e0d143b784e70c7e115c2268461020d329e1208268984f18bc6134c8d949219c262ac64d0b3219ca617c5a1039e2be45004be18846181c2a14b3584822b1616a8950936f125c26584fc8f0b1cec37b86530c1902166468085108231544288785197a216442389b7144221324dbc9b7195d24ee2958be08f0b32f442c8c5510a21e14251884d0c6212440428841158a24ec1344ac5958a1f0c65e885918aa21443c284a3109a18c42538497092202143c18843109218143048b3504de15142a380b701a2165c1a58b11085e10d439d845d0c4615e4427868117ee2df259accbd10b2315442884a3109a18c4248808512762102562ccbd10b231544288785094621343188491010a2104063826f1277073c3f289b716691e1662a88510f06210c3c287c3018e061c65f826f0222051427e8245048e074c5f5847f12751e166538085108229ac4268cbd10b21e1461787e48f0b154c62a88511982208c535884d0f0a1e0c4218849039e27ac4b8826904de0ef42cd860b048a091c0688c8f127a0e0c39d837f158a213c661c1010c8e11744ac4cc1810a210465e8859048209a413581cf01aa1f944268c2f936e30ba65fc0c704d524ee49d8124997b02144208c5510a2316414d87c299772a1c0e581d3017e075a62cc4a905b2031c5434c558f06210c4248c5510b20b6465c81cb03a6316413580bf127a22442cf85990e7631b624e8c6c98b30b6430289cb1622316265cc2d904de09a405f80d10c0a09144e5893d18b319cc24e84b118b132de0e785a1140218143394c55996e31543e14cb7810a325e14d884098ab021442086c3018e32dc0e781cb03a61f94617884d192e212c3c188431092124425e84b50842109c599840508060d5c62a4c97810a325c4204cb784de09b465786090c1621342a28421196b165c2488686996704e409f8500958b13245624cb18bce2642657c2d5185e1f92647ca790e5a0d72604c2cb0e47128c5354085991a021223cc08913f102163918085108e323c1658783108609a413785470a8a091412380b701aa031c068834b069e24f442687c30b2e18143c18843109211e4428818d065a293424884a9092e10bc42c873b08ba18c42bc884f086a215c5fb862310b61acc3404a4d844e140427e809102be1b7a391c085191e0b2c39e885104d209bc2a380b701aa031c1a5884d0f8611e6232842f092212ec4e58858810b211c64787850396074c653855306fe32bc426808505961cf4428878310862124199832b02f606140c487c308ca11e44118c09109e0dcc2ad855f0462077438a86de88f30b2c120847904d602fc49e447986660cac0bd818905ce1b7a042ccaf109a074c0e58c8f05961e0c4218849010a02dc05f80c7000e24f43e1872308f202440448391071e0d2c2a08373109e293422e84330c62224442c4479991e32a464e40859952074c165826b048e2c443838721193a018c0c480850282052423c8124995f0b2c06a8cad86a2275a495c631125532ae273863f089932a611482250ab929361ff840d109a03545264ca790aa15ac42b49a18d6618f44d04c8f90ae14a46474ca58396074c58886d3194702fc1354ca184d218242a34c9f839624f264ec1cf0479326e06a8a1a984318c46104c998c5e1a1264bc6c31696215a617c631185d32560bb811098c7318c3394c9389ce1ae43534c918116021c27f4c8f8ad621525f8c84b17e132362ba885693b30d444ec4c8b838e317a643c1b104d11c7e17382e9040a1bcc38f8c87092a12943a0823d191319342ce8672990f1bcc38f86750cf21934327895f0b4a08f2642c3890a85320e0c9833296032c0408a4c8186e6112263fc75109b931f624a84a50e9531ee0b9810698f3095412b884498ef182c2234aa781e62a9a63ac0b7022d31ce079811498e302e449e4c6f892a31b6327867498d719d433983bf092a1cea634c32b06663074173819512bd319e0ca833298cb1344264895e97f3131c5fc4c638c02150a630c26f04d2032c5884c5f8dea1b7c3698b11017609aa62ecaf904d1316e628854298b3166439d4c5785da0bbc4af4c558aee24ba629c187121931463008670989f0d2c2a14c4d85a20caa625c6850bf61a224f7c63d0bd61ae44f785628157114c22681730156041a624c2cb065931063298c40988f10042214c4586aa2c42621c40d0859310632a895e987f03a42274c3d8c0e156a61dc5350c5930e625b8430986f03cc51e860b088930d61b9855a98671984616c4b70d0930ae59a87e49843212c61585ad0b7a30846168b329863188c3414c2f98562cd42da8c20985b19843424c2b8d061a1c32f8c21909612dc6104c29830e0442613c84b1852198432f8c27166612f43434c298d0a1a0c25a8c2697f32fe43534c27909616c42e18b32984b03a42638b12984706b45db4c21897e2cca60fc8230ca220f260ec2e9183706041964c1983a609b2574c25f15d1305e12082eb05011bc602b86f10de930561ba87330e75304e2168c118862303e01b8370911b22341e38b269247))) (q (q (ReplayFast.packedGroup 6 0x11063cb83d30cea272c30086030506157c68c84410ed613f46b2c1950409357646488d10ae215ac2ba88c1118a22846ae882f05a614a443d879707a6315460e8d65092a129463487410e9632a43a88763040a178c0ca80910ab613fc1b984de9acb307462a852910f61e5c1e986790cea33ec2cf864f12be32a46344d6186a22a5a6aec3e107c61ca4533884a9aab13d4432866f0642070446483dd07c61a3436485fe90cb070446483dd07c621942ff86bb0d8a1b0446888bd119a219414a88111aa30b6466240338066087a21fc43f0abd2ab622e857c94ef0d442a5441d81d2115a0fdc2cd13c9070646481fb074a2ec469081c11aaa354441785bb118215ac462852903fe165c43d83d3074a0e9c1ce89eb0ce6181432486510c9e193459985430cf200bc1dd86d10e761c2c20e881103aa094c0ec8a7705551076248802f069621ec3cb81cb126a24f405b841d013a22d444288891559355646481fb074a2ec46908d51105e16ec460856b118a165c6b08d5510ca0a5416c88109aa3165c2fd8d509aaf0e941d383e1073a0f8c328864b16661ca44684d519aa219cc6ab82cd1ab93546324864b1aa223426b1c6470af935862fd88c89ab708ec1914d598476257a567c57111811abe12082eb04fd07ee3f888c903f60e9c1ce86ae86371d2c11c823b0de907ee464856b118a07041d283a7168e07ec18d8d59105e165c2fd8ace9ab315ac46285971ab10c9e32e86b3064d35664f581cf1aaf0a2c4084d538aea22826a8c641064d2b3e4258865056e01f403d83e107c609d412482df063a1ab4468865705420cac10089ea863715ac46285971a9a35420fdc5971a9a204414a86631a9a204412982b1055618cc03e807b04e627f414586850d660c7a0e0c8c9074a01f41d38acf17622d245a381fb03f207046a980150cc6165c03e807b0bf615d44508d4d102218cc6258273052a27f41458299055a20bc3e7810705ba0c7c18d88b9154b28f40798aa49a9b073c4f54aa58c162a92567c8c9074e0e7435788cd119216ec4608d4d1ab2165c2fd8d5b105e2b3c4328d558a5207fc464887b07a60f841f185751142150c1a782d30ce6279462a86050c9e23443a086ad0e4a0b7413f832d06560894046823c959f165c2dd85fb1ab620bc460852910f61e5c1e98acf11a2192c2ba829511422044120860d13d628942a18d0513ca19c40e58267069e355c23a81771aaa1f3c08880eb01e6102c36d8784959f0f841f18ace9abf093407582829ab70f841f1872911a2356c6aec28f10c9356e16989e49ab323142b588c89aaf12441ee83e10a42353a6aac1a11a9f12a445e4d4d919a212c6a68d4f10c9354e2b588c49a9f353c6a8c295102135061248d409a9f0a6c49187ce9a9b212c15d86511a75352e302827e950b2a1434c4a7994f21b926a4c2411479351e2e485b5003135160c283329a871a0c1e686849a830bd413f4d3f81a22c4256cc25315b102f605e8b44938b0c244e24d3d84ba156a69dc5970ce534e61b688889a6f07345884be186a22f822f9c56b0be534d60e7826e9a67179c3564bcf84aa2f3a698c69904621a52697c06b0ed134b631086aa878f15c441b436f8aa20f1c1b74ae78b1a2b9a695c5ad0d0534a637c870301f5349e47e82eb106d34961668c609a47167c252867899db16e42d58bba94ff097c29b8a7e815710342be80ab02e633b40058106942b223450a4d218b8216bc5dd45e583e216bc2f285949a3f19ac2c682b299fb06b4603c631096e1a0238fcb6d0e3d2486064892084bb0cf412e4a55802229524adc40d12b5227629c8c068bab19a43328667166517362e683a30ba91c7e1ec889c86470c8c38f4a4d971a293267ac33b19e92d4e1ec8b5298cb0f646324c03807e300a602c3d918092b361ec8acc96ef196c5bb4b1f8e562c7a59ec3d9167909761ec825c99bb18e466e4c8f8676323a605c33f18152f5e4678bd694cf0b1c5334bf38c9e2fca491c243124506fe12781be94ab19b452a495b8c62256a66bc6bb19ad324e31f8c92980f097c6034b1b89662c6a21dc0430875085e20a821696932ec45a44bb38c8e33f25b4c62f16d12ec62da8bb2973316c45d8496d973225b25d5cb91175534763608b4a96771fc459d4b3390962cca50ac66b142931e61298c788703011c1c0437f808e0dfa66dc8d1001e336a68dc5bf120d3466306855d0b02178a68bc1ed0555345624184f29a27165c5124d118a520d442a34d0f83e20ac2686c5b50d05342e0798c289a13165c33c4d07896612e400c4d0586aa074c2a34cdb91a2006400b876094ab04ac130801500160eb452a8cdb056130f618281f8982b30f4223439388ae0e4c228425d899e132c60a425b84b609743b84d038c921a22680c5b10d050df6023837c99ff032450f4cfd882a040c22b4cfb87d606542804cf987d613fa67bc529147533d61a78355125d33ce325869499e319a418986a882eb1aa4353817509dd33be248867899db10cc21883c706e133ae328867699d3071c49e4ccd815e3332673c2ed0bbe1a5a672c6631981338e2488bc699c30b444cd4cdf8e4a1d0266ec431085a036c1a14cdb846607e266cc58d03f1335e1868cd58bda1aa2669cba50dea33462698698999f095c3c6432787c60f8435341b3832a0c9c15081b3044624fa4d9c62f0b6e) (ReplayFast.packedGroup 6 0x2c1a4d9c4b7136537761da890f12bd36ae15c8daa939b0b2c4e6494b908235b44a54ddb877a323a6ccc2cf0d0a1a246cc87e09bb3198c318862c939b0634267833318360cb427f83b5121e27326ebc09109fd124e26584929bab1d8c2f14dd3881202742234dd18362157a6e7c2cb102937362ec81dd0ab9372e369871303b936a63258da89b9320646e3c571103927361768091188227344af4dc5859609aa414c3471051370e34485fb0d9537063318db49b7f1a5c67385d9167936f6300868f0ab936ee604881a9b73080c2a24db7867a0cfc44184cf088536d631786890d0a16dc3654db3807e010c2244db184760cca6d7c5bd168136b63808b5e9b5735b44024da985a629925f7c2bb0ca22fba6d3c4a3153d33e604288528317062c67c4da582f6062436f4ca3848e328a60dc2ef1835368e2678c4696a30f5c5a84da1807e010c54a87a09b3f0b4c54843dd87ba09a26cec2e5173d366e34286891b3316fc36549a99352207c16887e0935f26bc40282b70fc12b2e1a88acb1431365e0c084fc9b2b198c3414d93961a173a61dc65f1875364606d80e1171d363e35c88fe9b1b072c3694d8b8ad61f6a6c4c38d13b601326c3c4bf1afb003c00c8d7c9b0b124427e49f18c6a0db44f84d8386da22520cec4570cc213c20cbc19d032e01fa6c0c66709d61a9a6bfc2dd065935f600b87c89af7003c00b80190ecd35e607f831c91a3003c4684d7785ba175c6bac4c70d592fa62bc8be89ae7138466d4d718cba1ad4353494f8966253a6b6c2cb1ad935be477856b11e135b615f88409ad715c447f4d698ad620ea6b3c57111ed3576437856b10e1355e35986849aab12fc6574d538626353e12c82869a8f12fc69fc4b719b5253e25c8459129e003c00b83450af928c622c8a309a33117c2914bb58c5e12f45da4d07801e005c00c876e995f005c00780190f4d0d9e1b6836718f70ebc633c01700320d0a607c0170032003c3b64bb58b86268a5c2c5eb19252b6e35a86b912092b461b2842e957719a455d4acf80321d3a55dc2590c5929be43885ad176929863598bb694470114023845289db0c6435586a909da27fe2f6807e93fb02dc08849ed844e317a4e0c2dd137926ce25f8b3e815710340558452935b31ec22649a5922a137a408c40d102101ce0398d46929f01cc683493f80e626ca468c073195d003e039800e802f01cc00b48cd80e62b6a00cc07300310c660398318919301cc4e048c580e626b2460c073157522f60398a6e917301cc4ff413780e604da45ac073129d0c1e039830680ff01cc03f48a192020b34437436986d210ba43dca61121121960398abf002e003c1d78b8e8a9315241a5842e9097072c0eb482f819e288a01bc42d006e10c22f2c42d0862269460745358a6a19ac2f2481188b6242a3f8c4910d110ed627e83b509fd1e5e17282b506591c3e16f832a8adf0b5449a4441949e113a20ec0070e1e07521f1c37308850f860d8893e87bf12c433c43dd9a7e09ba1e9c13917090be63318688838303a4224407d89520b6c5484073838223241ee83e30882233403986bf0bfd01ee1658a6a80e7232422088cd10ca07042b7807305f22044319807b11a21974359868280f720bc190807d00f61a3418f81c1117a18cc46483d307be1a2403d83e1198227f452f43e1973e212a1efc3df07c2188c30c86490cc626d442588b9083a1a2a1e9c3e107c60b7417588d10d661ab21cec2df173d0be64328441119a232445e856f00e620bc17c81c1073a18c434186b311a20e9e17583a58596251a17cc6630cba212c17c88d0873b22f44328c09116901ce466828b00e62042193c0c704dd01ce1d383a5073a232445e832711a20be459982590cc607041d2807b00e60e7410f805d0596002c4a382dd15a10be643d879707a606ce12182f913da297415a82e50cae0a8c015832b065a027c0d943278c820c9a2b7c8650fe20b3c45e88650882233446487f10ade20440c681c111920f741f1832d0bfe1acc46882eb051620ba2b7c8bd10f61e5c1e983a5074e0f841ce83e3059215bc41785711182073c134826f13da18143048af91666151c2d1859b0e5200b44688b110e76132c34c8b5f0f9f08ec633456f8592329c0e78ace8883219468c881108821fc416688c9196e2b3a220c8651a32204416688c903fe1104462856f0f9e034413747cf83a62b3a2b7c2cd1aaa23440fd83bf119213d443d87970f9e09ac5888c6d0ea6192c43d83d30add1f3e3e780d511691f3e1668d5511a207ec450882f09ea07fc63683bf0c960b34464887b0f2e0f4c3e7826916221d4c2b7c73b0af215bc34b869505de136a3e7c3bf119221ec3cb83df07a6031c3e78cc3117215bc5ee80bf039624ba462c8651a3220440ff8d4f08830b346ae88bd11920f841f18a870cf219d454889cb0c92180c327864d1aae2344134882f183a359c16e82e70d6218f431f88c51172110413e844706e6354a6b3c02b10f61e5c1e98881110a06c404e81d69abb355454888d09a33219468c88bd051635744174b398c6e297a2b1cb390ac5228643d879707a622826aec87b0f2e0f4c16988a198da3554468864b05d627d434b89e515220cb42bc8229077e2dc4046895e8adf15ec2bc8599118215bc2b288a1186a23126aac1c111920f741f186b90bfd34664328d551ab9)) (q (ReplayFast.packedGroup 6 0x307465382c10cea193c1d382e7031a328c02b8332874f00ac442809d074d11ee031847b08fb0a64410447b8526018c41f8875048223d4467889b0f721f3c46f863114c6063440582e905ce0b7c42d8663160627c431888cf11361ee420682df05ce0ba40c6824104d6328c19980b701a210c4653849109fa015c526847b08fa2f4449e4b0380c621d4149883f0f9e237c531880b05be216c33182e705d223d40c686310482233c44d87b908ba27c61358ca3066623ac0688ca7121e0f8402b8beb1001202e1d288f48f9f018c6f543e1838e1b4c3e786f4874f0cac1968881011a08941f043638c960bac1b18885087a29ea1b1c24105d6183435785570d2d018e03181e900c621ac149883506c609041758ca7110a1abc195832d04d602740d8822502f602340688b2486c70b2c43541e98532205a031c29903d2201c0318de910e503f60e78ca680c707a407e8869099e018c3188293104a1e1c42e886313e22c0c40582f505fa0bec420866317ca218438d83a718220ffc219843106c6124443684f909fa023c2a04c1185262094120866313e21c6c1d382690c6211140748573023621b40bb81cf09fa1f9c5f5c4911b351c6e318840f18710e9e1d3871a97cb0a4c0f48825101603f443484cf17ca3572405c06303d203f443489f1052620942678881136a1a6c30184430ab221bc2b6880a93e30a4c4f888249607018c23381e9101721840f48293104a03f443484cf04821e1c42e886300c6202c135826916060bf417d8be5031615046fe8df910d92f961b98449088609f45f24b038056133c44088850d3606c407a80f7045e1b4c0c586f4901718c4412880b05ea210433182d50fce366c559c4b7074f12fc1d3480b899e1e1c42e8863110222144da869b01ee180c3298655045e110c1b9818b1bba0fa409e84f88e3718c434286890d9616f41d340fd80c60a4c0f4882513e207a44c580630c62103422e8431097e07a425b8b3f05260e9c2488825087209043c4878710ba042c1358ca301a209a438d82f51082202c07e889d0f1927c605b80d901ba1e3470989348df71b8437d40fd881a117413080fd1c52085a405c631081a117421884bf096e2cfc21989f1006a21b410e81cf0fcd1c6e440888503622fac58143a7967e0b546b687e7101616d410d41e9853207a46f3829303d20e9c38d49cd8aea241238dcd51107907a6031829303d2273438d8e1c939b0a643188dab059e198c3f08d99096e12fc4a5cb410eb716d40f8821a8e370634384c2eb06591c0e14c88148773304462141e9874e0a4c41688270efe07a441989cd1ad220e20f4c29300c607a420683b88ddf370c34245418dea1b7c65283dc8773063431882cb105a209c3bf8ca318920ccc0d982ef05da37b433189b700ae12442188db51b3602dc41b8d350fc5015e2808a4d01220f7437c86f30e121bbc0928145028e03441dc820900ad07a6149882d104e1dfc031863108ba20cc0d984cf1046198c165818d09fa12443448db51b36165c41b87e3039e3172031c06303d2219c6d488dc83d3018c14981e90a8221cc55989748a830bac0c68c49160e0a6440f41e9904a36a441e40639c2e018c433829905d60e9440940638e0625d46d387031c2e1d6c17a82fb04821e1c42e88630216388c3f384a301aa2d144c7897716d6108401786030c0e252c43681cb06ae150403186e1127a1b4c14187410e361c4c0f481df1c5717642c2475b9b4e2214440878710ba218c085875b094603545a2898f12ee00bc031475b848206c43ad470385321c0a713c2eb1c4a37ec70d8e268e07385c6048703094638aa713c2eb1b2e09fc0c683311c4e1402715cd9703fe203c3bd82eb031a0cc469e85010d2e389c6a54e2993be2c4a6cbc4d31b2d34f61988501045234f2713c2251a79378e0ca833117db02442804b5581ae3062381c2eb0532386c3f0406981862fb2031c6e10db61b4c38180f900d2018c5f58cd30ca62d524a5c62f0b8a03544a58de31b2938961ed83d90d35388e16a87229c4315c42b388fe9c3f1fec2b587fc9c2f0a4c4188e171c3b0a644014e1b831a3866167832c9c2f30244124e15998e24d2542ca85110912062038480984b309434c4e138c620b546b687e70cc6097c6cd81ef096e3812708c8970c962db2702c2ab1c0a0ac2707c53704be3762706c18d1c170b4c19643e98bc21ce43b583e90409158e4ce837b0ac538263ff82bb0fc92f6e1db8bda9c0f100420280f8968b030c5a24e0582da04ba07fc0ff089d380e2d6885e9c0316b45a44dc1892212846e04dff844a08a4606827e9a7b024448e468f8a52132c4b8835106ae1a3c34b8dbf0bb237fc0ca823b06611a3e329868f1a792a3e30f823f0c562a3c140456381d2190c140860513a61a5c26385d70ac537fe4f5897106ae2f6e5ed85a89aab12dc6aa4dfd8f0e218c102876b099e217424884b7097e13e459f83e70aee31042f08bf69acb06046b24dfb807e01041424df98c6236d45b486230cc20d9c21a4df78cc6366a6fac03506e137066e088729287094c4a14df38b8a36526ebc08d1bad37c63fc83510fd937be30686910ab937b617582e5104531f6644867518fa1bd26f5c875181223d26f4ccc71989379e6d4881e9bcb277422483731145378e2b886ca9bc30d440e78a1c9bbf18141344b0785a6) (ReplayFast.packedGroup 6 0x1bcc3a183ee9caf038406d87a69cab031c52e4c7781e631da729c2d10fc5309632b8c250d1531de63b8a3c99bb00dc66e4e5181c2036c00d4e4f88e6101c2214b7b8cc62dea568c0dd15a1393635f8bb69c970db406e842e9c93071c4974e4786ce10b2722c5bd166d384e07080db0f91010e02180410abd381e703860c8e3309246a089d50d2e08bc2c18e130bc21c643b54e438c8a0a1a0aac155014a124a5b9c60516dd1c1e17782cb1c7603240c28b730e0e2d7c02881410292390624d8124973b210c32b8b9c8b27164c0e1853a981b303451e4e3f801e00645c74e378c5e18cc40c4e29857236ac14c87c29c27092432b8e131a81389e06a82cb126905660ac815513a60a021f0c1cd07c10e9e13383a6982308e46084031818a00c26f9c62f1be52f6e3198bda927718cc49d4dab864236aa02bc22700ad0f8616483e098230b44608480b85a2202a70bc33b1c6d00c61aa803087d30f6c1f445e58c6217926f9cdf31c2d388e35f8e2897b71afc713493b8d7e388a1eac3d517b50d061a0893a89db19042764d918c7236425a8c04316a1250e31989429aaf19746ab4abb8c822aea6f9c62f1be5355625d8d54976b1ad45da4d818c7e36026a9c6411aa534862df8d2099db16dc6764df5879637d25e7c251179d38f614587be9c77030c71cc24704d5109616580d504d6182c17582e51046198c3bf8827105a0bbc176868d16be150471b83dd1a4e2c4421281cd09222dec3f14105808a041403f4e3787ba37e41354c49830a312271acc010501305e0c280c902212c8e583890480a7305c196893500a6329a48fc64b0d2e00a427a891f065608a4591491f95221264255864b14f61a5c195832d09b208a4608891e9c6716fc6ca40bd82fa02f2718c24115f538be2e18b3a9c2f198c70b4acf802e003c5674e2d897a1724343448985ba37b4331825319ca0aac34286831a8612242c68b5a9c531a0c3428d430b5a12d46bd4e278cc61a0c3428d430b5a12d46be4e238b7e273c34384bd166d385e34186851a8616c425a82cf16752f0e0be8bc29c270a840dc81de9bfb0cec1a085429bf300bc5884053829e0e9a018c05303a201240184deb897a1a026f4c4ad06ae107a6e1c2cf0312370a6f3c9cd115d3776044838e9b8708ec197414b85a6052a6e0c33d0682156a6c5c40107c534a66c587d890f715d43e5468f8ae21f5a014c0290d1a0c8403187d50d1e21ec615c1851c3121ee014868d0642105c23d8dc1102d1a3e014868d0642105c23d881700c61f543fb8b07185623ca05ec18f0de900a63468321082e11ec03180bd0d1e1efc3bd887b0d1e1a34190841708f6018c3df8b07103e0b7417282eb100a200c3318259055a04740c980c90946050c4bb80291b85285e372804e8d1f02f43478d29142d21ee064887b0326252410383309a53064c5cd832d0662081c064887b8326128c524887a942f0c8434680630d1e2c1c3ee863306421a340318773082e11ec0c684a31c3621ec50b80b714911a3e347868d017a2c1c17582531a52064c69e863304e602dc08b80230946370e0c986ec9a7b0a2c41e4d298642018c69e468f851637b205ec68d0642105c05e4493807e34a205ec0630d1e124c6da84a30179124e2498db490f71a641ec887a8927064c2494db5960e1f7205ec193173602f26cbc5990ce121ee6cb887a9b330f3c10f468f9b321a3c6da818518561fdc167832d1b830bac6d6c28b106930ae5b388510cc606140648111022e1e9445d86331b3612442108a491452182c201828b106a0bac0778bfb04fe278c34b84db045e2c8207dc6850cc630aa05ec2ef05d6064c05e8b8d09fa140426780c90222045c07d808b1b5936fe114891c89272e6c2518193092638945e68d970a02378c06489771726045c1c483ed0e8a1d0c3a586f30ca617726dac47b102e36663478d69832635660648d378946340e4bb8117004a1bb2630c57510192b2e2b888188f9f16f4343468f80c61f6c23d87bf0faa34dc6ac86330ee61f1c3e6868f092215c43eb8d030ad61f62347c0b70ee61f1c3e6866f1bc6108463086030fae1a64565868f0f9e1f2a6acc2eb1a7b0a2c3e04d3780c61f543df86330946285a681c66f13d61a3c2cb8d030d31318605b84210c061a643b987c70aca1f646df8b93031a140250bc7bf04e60a2c11f8e270f8111ee23d886b10ce018c50b87c5094621ac0678c6095ab08b42ae4a1788f6219c438806310d61f140678ad504da182c1218a17108237044368ca586a22a72630c427005e061c376c4270a02045c0458b9307120fb402786ed0e8d24c60e589309873198c3424c11991235625f5cc9102292f96588840b0c192c963428d4316492dce57d8d3714092c9655f84c096070d5c2134a638b921a2243dcd3d0d2d11ee031847b0faa22ec44387a511aa033c165826b04de182c50b802f162206141968333022e02245af447b80c611ec23e82cb183630243e888b30326252419982ed10f6031c1358117048a27c6044802318bd21ee175819304d209bc6308245048e032c5af86d30112375c37f8b73022920be58882688f9f15b43ec447d867e0cec43f8a170f8d11ee01f879d105e1dca18dcc1d063631a2031c06308fa018c43a8293107e11ec484887b11ea12a43e7480b983a32246ac8c688f9f233c44d87b9150e)))) (q (q (q (ReplayFast.packedGroup 6 0x1d0c2cd84df09fe2f841f64db985ba248431f84171b7215c447d86b30c661aac6ab8dbd89d613026dcc57111f61acc3198d429b4318fc47986b30c66352e35586a91a8613ac2f38cae9a4f337c56d89bd11d2205447386331a861a0c6ab85ad1a1f12d46834cdf8cba19a442c4c7582de12342774bd582a227e25e4c5eb0d612e8e21c8da0972709647214b8982be2e220a8c15117452e260ad8444964722dc5914b79811231d24ffc6b90d561aa427489fe96e732246088bd512bd2dbe45d81931719258e2468962837b1be436f86f50eaa24f460084dd037a193c3064b2391061e844af4b0789562bee2d28678837b06f41414425910e226c4418425112524860a58603124112265f98c550912257a554c59f0cf1285e2638b04940b0ccc04481168e0f2c8c08b448989560d5c54b44258d7226f2107c5711791055648e823d0f16337a072c0e50db20bbc176820f160e055421280e50f6a207c44b80cf140a2bec4eb8245005e122462f8bc30666022421b44899bf22812212cb6f0c96232a127c3410a8d083e0aa80e5030a2c1c656832c82ab12240aa8b67142e1c1c40241e5849e07944ea41558912198c14e80e5005206140648c17142e0cb41998b9b022e03a416e82eb05de0bb40448aa9084a0964721820f014a1c1c40786f502aa1c147208a288e0f03245c08185173603941968afb16e61c1a107c0c902820514107820909222814726881913d6206a212c2eb084a200a554c0c9170206145cd80e5065a231c383881c942f03940c280c9065a0ccc5cd811705de0bb4044823d123a1c845c9880e891318cc0728029030a0cb4175828b10761afc24440e580522aa40c282cf0192305c0728633142e198c5bc87fd0d7e1a1434184b51c012de631981171736273c14588c710760bac077833113c624745bc82251a95285e15c8b2910ae1afc4e78e2d0cbe198459940e585a60b3c07288fb119603245c08185022e2e6c5548cad0662278c5bc86030ca619542118b890da20d441ad8a1696f31a5c5bc8698995b0bac69e4c27845e1a5a5bccb791b7d2f6e3358d0e9647022448e4aa980520b2c16780c91b56270c40e87e10cc61afc2df89cf1cf638b43098617092212d45a08a4903e20aac554859493870b4c6e140e581ca15c459145679c120d4e16889c281cb14f40148417021618bc1a982cb103a0ae4167885717561ff452f82f90eb612f425a800f002e03921a9c6bf1be62d9c613400789b61c645ed8701115a39cc46387b1112603545358ca315622e4c4eb826b095a126c39d83530c0a18241228567000e23fc38b8ce71b992f6e2b984da9727035470b89d6929715c43ed47198fb61c062b884da8aaf24f458881c71401136e09c87d11a4e136c16582991025136e26d88b30f3a236c195832d031205ec48e822504521a5c34d8dbd0ad6236226dc8d710fe1e7445982991026073c195832d07ba08e46d242018aea228a09cc13911f232b441b8e6f04021fe458388fb09b6389c40c44db8d7e18cc5a589cf1c5a12d432f8d7a840304e46568837117e222c3d48d27059e08040298818840304e47378d27195a20dc58388fb059e23e445f87a90402214c38c82490cae0b3c195832d047205ec6d287010d16350434b85571c0d080631986631c4504e626d8d27195a0804737813905960b3c7148e730d7e0a644a5413997b6349c6dc8e7117b6349c65682011cde13d409c857505322ac440647198cae1c6209cc351027237ec7128b929ce3349c6568bdb1cee08025c9c32d1ce22e4a73bc8c70f62224c0298e738532207226dcbdb1a4e32b41008e6f160e136c6dc8e458532370e165881e9b7338946fd832b065a06240bd8dff1239136e58388971c4a37ec1678dc306560cb411c817b0df201ac37a87550ed236e426d86969b73180462083570b46150a26dc89709ea1a646dc85e1073214ac4f084db06b61004600860c9b7336d46f34bdb9a4e32b41008e831c392f6624c8bd8840308043e0493b859203f248fcbc71c8a1a1a100ce6f1cee1f6c48f8bdb12761f0c59487bd0cae092438c89d50a520cac1008db8923f1f743b987c70f9a0b4c48f4cad852632b24a5ce7b0fc212f425a894a972705ec0c483511b6a08e46d2843b0dd20e2c6c48e5901a62e4a738c351143604ec557413986560cc409c813d084d32b66568d271cde1f5c73b87db17b624ec3e187bd056e0cac2b587d910f636d6512820b1a2132b66da8e73164639c406a82cb195a2c1c73cc575115d39c61468b07103d39b600880090f91349e69382eb1ce220c2693ce6d05d639bc3468e791a4e20ec35f8e7f10063a0e41d80d5059632b4740c575105539fe1758633091139f604288049cf30a4c73c4e7b96961f8273cce6d05ca39bc3eb87c30fb62f6c73bc7bf19921f6c1658cad10f539d62488d9e9ce72c1c47d4e6f8d1a0c8403180290fa139b673682eb1cde20c44018b09107939be7378e7185261f42737c2931cda1f7458487be9cdb0bac7368831160e20f2736ce6d051a1f42736c28d1b6939ae13f828103b607645224e69899e30da63dc037085a0d8463d4e678c4e14dc66e4d85898e3612547c4c7151d3996025838e9c8f188c32f86611c8d398e32f8d549cc3092451e4e5f88ae25042474be993ca2a441df847317d139762d2859d0e81396e1fd851c9cb3) (ReplayFast.packedGroup 6 0x23ac24f86471242242420c82dd135e208450882c9056a1a146a186831002216c57485b504b22192508c43701ca26bc410849f04ea233c3dc8a1108f3064c23c4a11886e03944d78821019e23ac490890911ea284448385ad0b7a336c25a88b09423039421b89af1042033c490890908322a3434049af8516127a458c0e5124210dc4848a11120e16b46b985970b6e23f45758be1116122de1fc851a893f10dc0728921121220fc24f8633116d127e0728437107e0b7c42d89211212106416e8417093e26bc41082cb01ca10dc41f841705ba2484484841905be216c24f89af1c6220824d7c2531649127e21b80e5107e0b7c42d892112120b7420c849f116f20841658e30893f094c3428d430d0612d45738cda886f061424f80cf116e10dc13182dd142e0ad40888a2901d203cc2488b6f15c226bc5b1885696df127c0678a2909220b2421b87e310762d8e3598b4a942f22dc50b849e928b12444a24ae18c82353a50bce31174611e41eb83d9188d22de07284370832127c06782dd021622dc1928a17137e38c41358833047e090c320884f055a2b6e6668286942f0b7421b80e5116e0c940c9818f02fa127c06787a5117609ac3048241048627e4118822d0aba23bc4d088f0916f127c1318a171b9e285c45b87a1093e38c423c4a17893e0b2c56d8a17093e2e6c5c6847895b7127c56d82cb04ea0b740728437083226fc45d87a5093e11e606780e508f12b6e16e80e5086e10644df849f106a0b2c50bce31093d10de24f8921086e2dd466f4437893e0c8450b8275198e2b6c06784011712061449088cb0f6a03941358d450486089c21b4adb84ea248446587b5093e033c0728adb11e6064c23cc26b0666090c1138151086f11e421b4adb924223a416e8ada942f127c06789210642385441e449f893e2b845b182b9100a2dbc12c8a1710052dbe5b1849f059e1f8406482b9100a2b84200843901ca2f5420c82dd02160aac15681f103da333460b8b59145203cc40b849110061ad473d8641172617c43544b6395c22f545b18b6e9997214416f883496df18cc072841916de305c0798dac96df1ad43428491164303245144ae195c20b7424f8bd501ca10645908617102a26fc40b863f064a20743598d571b0a1aaa590cae105ba03945ea8419102a26fc40b863f093e0c9415c8805059e207415586b31cf62afc35986ab0d52131c2c884fd168212443e74ae1893e248416e8ae10c3e094c15c8cca95c30a2c24f82b905ba2484570884f0c7e2dba570c2dd093e2f54072892115c20c94672811d19c61e8445b88e1164220ca671c49f17aa039416e892115c23394192811d082e106459286b3173618cc072841905ba338c6a588c716430b9c1748b590192128c4aa8403022e050c26f80831641332e4278b6f96de215a570c419137e2b8415c884e97ab2f54490881f093e0c9468788f31a7a128c064892111961ed407282e705d2332c08b4d0f9242127c15c82dd1a4d332e5b589550a02137c0458b20901f0b7c41e449f81ca127c6878dbd1c02203c40b81931b9a200c320841905ba1aac26389dd09fa03a42488e070d09203e24f8d0f1b7a3804401864101ca106420082dd0d6a332c35586a9098e1114074881d101e381e30b8286901f1ad42f3880f1681380650b849e9233022448c4dcd8d6620726dec28b1b9a36f26fcc0b714bd37362008b59172936f616e8dbd1b9a187c6fc82df01ca10642008417164a2d644284b258c662c926fcc40116b220d26e6c0e508320b7435584c7160a255441a4dc38b2208d42f84dbd9b7a039420c82dd142e18cc41d80c91b86373425a84e30d0217d43564dcd90762d6c2d689a3092228a26e1c4bd14e536f6072863308320b7435586a91996131c582883b0bce203c5ad4db9875e36e2687c49f17ab248440f8d0f04ea2f52687c921107a285e0798c1689db285c355449f893e0b7c16e8d0f09da205441988e701ca190431984190d661aac35484c70bce36f44aa88e09b7b1acc6658d07101f16f425e89a289db343c24f8dbd05ba039420c89bf102e064c16f88030ef6203c3be863f05c60b8440e86b3134213b435586a91036020426384eb0bce08145a0874707620ccc27f84fd07da12445a58c230fc236d440c4dbf880610826dec2dd05be0a2c6714db9802e38fa6a5c9bf0c7e2e546a588f099c7039420c89bf0c7e20ec41a86b303261aac6718b2c9a1f248440f849f05be2f564908d3c95b72b6c4de4ae184a623a435a86331a861a0c34282ab0b1a343a24fc2dd1242349c24f8ae117030a2c40e4b0389460512570c64112420b745818ae116df337c42c88050d6618cc35586a909d6179c6a18b3295c3032416e80e504b22b844908cdf04ea0a2c40f880f0ef6205c359819309da0204199822717a9127e16e89211a4e127c41d82e705d223c406481930666231c3d880e5022e2dac04486f90eaa137c4aa449f85ba24845818d2717022dbc064849e9b4315ac0ec890097031e940c98b9a9607337c4748815109e1acc31982531aae350c3418abf0b5a341a24fc2dd1242349c66f892105ba105c5818b81093d2c0e31f883d10061acc31986ab1aae350c6de449f85d20b9c5818817093e2b2a581c2e905ce248416e8da11b72127e6df849f160536fe0c980e50666045c5b580890df21bcc4af891d0eaa)) (q (ReplayFast.packedGroup 6 0x224c46389c111cd06f60de87770fde1f8c3fa80f3030a083a508c24905be28f2107c11506660cb404482e705d224720dec1bd030a1944536820e837b06140de49c181e626f637c82050eaa26f433a86731cba101c2398444937b180c32784dd08890f1e1738239189906f634681bd0efe20b44198333047608e419689f902b6057c2228603041f19cc2d083c6837b36c419682e705d2322427a868d037a16842d28c6d041d06f633986790c0a180c3278bcb09622c8c079844702220454222833d07ae008405c81bc8ac30c840858a0102ca26a40c28561129f29b441d456190ae2704196416588b2139c206897b0c7e288c07286390ac205944a78665137a1a9c49c8171046e01fa0b2c45909ce10344bd8b0b0a3605945ea456189ce18fc3348253137a1a9c31683150b1e15842f84a0189ce18fc0728be3129e28445ba48b38d1a007c459879d10fe1fcc46e8c951a0620c466a88d514020a2c4094a0183260b44199823b047225246448a010dbe27e45b780cb148528060c9815f02a20ed427e8a01019602ec24a8e4899ab007c66a4d03803e1fcc43f879d1166327c671c8d519ab1ae446d4ccd8ae2236a63ecb7f18f9325600f88dd0fe6325440988db185e32be2b888d6992b0a2c64a49c18cd2270264ac01f11ba1fcc43f879d116620c464f801f1062325451b884c992b007c46a883111ba1fcc1688c951912061400f88d301e6236c3ce88b30d1a0ccc1968111022a08ec11c82dd05d2008410289190ed60e0c2f1837d13de23641b98c14993f0b440c9833304760c8c4a44c958cd226f416e86d89927365434284b71761311e2758790961711645854c178c7219a41298a5f14fe36425fec0c712692f5604b81a48ba30f342e84bbf8e76193c6354b6f96222dba500c2d114023494302873b092a19d2530c65d14c12dbe13580bb0aad26fe6418893118e1ec46ad49218b423532041ca47038e020a072c45917f9020e52381cd18bd007e072801f1162248404149b983a6327a490c01f1162039449082b910b5248649080e5003e35a447a492181ca007c45882d3121218cc16788011372273c483401f9162007c6d588b1003e2ca40728921083218cc24f88b10572215a21bc2b510ad007e4df80e51242106400f88b1086e096418982ad0c821acc3558963015e0a1a4dfc28b003f061400f88b116de2ecc49084370d6616fc343849101920b2c6818816886f0b2c40e401f91622dbc16588b11242039420c8bb30d6a2efc71682cf0cde207400f8e7b087226fc64984b5086d2efe3428683096a2ec25d9c2cf05961f825b7cbb3124218cc0728419177e2dbc24f80b71a6e23c25dfc8b1059e35643fb4bb3924218cc072841911621ad43428683096a0b3c2764bad96aa1bb25b7c63314bd2486458892105a60ae442c492191620c84663892116de0a2c40f4b6f924203240c28b6f1a6e23ca5b7c921107a305c490890501e62dbc4744b858c2a183c02384570f452d962508d029693394c41e4aa7849a10723f8c315055608d435844ed97622d242d687fc893f1acc4c140cd920218cc40d40bd844a0caa00fcb8508021844307801f0c66200c07980bd103617ac5b28d70817b2a9c630401f8d72100441e80f309da127c066801f120217ac5b286a6803f03cc3db889711961ed400f8a3d050a38d4553824903b61b9c42c80bd11921fc408a449f81e61ae420b810b160a131c5148491192a127a5d1ce37177e207a5c2c8150c6623a24ffc575115526be03f88c919a924a606489289267190418c89fe825b2ecc096439388ae0e4c1bf48d1937e139c31f8d71046e2f8c5c28b9311a2059c18e89af02e20dfc22b862b082636e2468cb930c7e139c5f189bf08720c5c49988d0972716f46f54b758ad60dfa458c18511612dbe3348b851202324c2eb8b6f0c12157413d8c1696df225c46580c9030a007c73c8b6390ca045a592c93510692bb6120824310452b8649a883a95b3104c2758e5e945732bc2d688f0942f2e645a385ad11f1059e0b3831c934f0d445f089a7084d284635c8aec935f1ae41fc84e71a31233e3aa84dc886f0c5c21b48b1803e0cb2432c04b009239aa3f8c081009d1bc668988e28cff15d46f8449f975a11ac28f44798ae214ea21bc5e711a10c9635c883a81070b2c410401f803e10dc07289211212032448380830922128c5cb8c2311fa286c51540839642007e0728921086e242400f86330105007e21b80e5003e020e410849f0596039421b8921121238c423c8b96803f020c0728921086e242400f82cf1421020e24f828b0192061421b80e51242242416e883f05be216c672811d16062e5a00fc43701ca007c41082cb086e039400f8821019e03944908437121210643f88a3e803f039416e84371242242420c867f10ca13d4344828b086e039424883251242242446787b905ba105c41f82df05ce0ba442d8ce504a62afc08e84c101920b3c0a183b1022e020c00f86f090cb1a2447a84b5097a0ae41678cdb10b62b64400467f851610dc072892112120b7441f82df10b6339417c811d092206140648144893f10dc07288eb1242242424f88650c662084165843701ca248448486331042033c13a847911ea26bc33f88b09423346c400447981ca10dc46787b908f126be21b80e51042033c4908909151a1a1a432c43701ca) (ReplayFast.packedGroup 6 0x223c3d68435016e09ac1378245048e074c24e892e9a5f105c458c8b1000d349e336866b181d2da65b4836d13ee003a692c5ab0b72003a68dc90300c6192c25d890093e306140638c4904d60ccc17782ed048a09bc4f881169a3326e46924d17818e0614502854080a70bac0294d138d821a0a553c52913d6150c0178aa71cd52f061b98bc09a1f02ec71c4c5198a2151265dc4750c19319e33c85a10cea19346368cba8e3b32245838bf30e7503e6141827f02b603e204ec22b00560bd43458d4113aa1a5c04e81b10e3929663078a5886c30d941b08c669a07258c1544cd58f121df416687b6993f0b2469a4c9592da2f1a645c3af0032003c00b8343068e10b2641c61d1b71317e015826718bd32066ef8672984b0bd46124bdf8cae2f7a63ec6a9046616525f4c6510c192f562638c809793031c68549af919226bc355816f05592f060798c77182a35dc224447b88f621d25dcc2db0cf12dd63268d9696df19a41558dc30d5115261378269016e18242a44b498c9629ec34b8be906552cae321840d0c5a095466e4b23899e1122585c9c10d09290e3ea871906421a3452187bf0c722c8c5a487dd161637dc5954b0b94861efc58587d4969336a43ea4b2394861efc3ea84911b3e1c643ee89c116462cae6ce87c296471f6c29a8b0b93de1ef2521c7d50f8e1dcc3e681b30f861c64190868d059606346518d51074a306c19989b70fba015c31884911bee1ef4521823b07ba2d7a182c6110c2e0c1468b4a4393de1efc0e7894b92961f5a4f7c28b1c360bac3e049c1896e361a4dfc6c1127d26f66448679134b129439d497b8486073c15e8268923306341678332922f0324685491583ea0aaa17bc1f5150108ae17b82a104561a5a039c6870d0a198403948cb8cd63812416c45918851fbe222844301ee2d422c7c63901b6297a2b3c4e3096a245a0e0c6410d5218940e082868ac7064c16984a91522320c1138b9b14ce31b433c867518a614045c683b70c0619340af809112be1be44fc833d0eaa26922b0c2530c62190c7078d9104e514461fd8bb90a4511e62d08a06889715c43d943d98d621444354437d8ace21cc3f382c510810cfe62a8c890ff10c9633a86510fca2a644294277858a168449642038cce123a0a6c6510542053419586730446080c48e421582ba2212107c40d08b6158a0dcc0e913f905960b2808316921f8c192882c81070594041820f05a61a340dc83d8841f020c0b2868d05a20cfc35c89c081070b4c459840d0c7e059419080830eee1fa43f781b90d9a1fdc0c983331292083c16e82df064603a43f28dd70cd2131c4bd845708b608520dcc6b90ff905f61dd8542810722cc0b2832103721b340be818f13de0b9c17480830ac22e6c5c68c9f101203f42b8888a82fb30ac0c28c890e6a0f1c0c781b90d1a2e6c0de817c842b18fc2258bc906fd05f631c863f05be2e6c0be8669081a094c3168527042a15ac1be421584a6157413e8937022106f61ed8d2f0bc506e635c8459081a139c4bd80e9030a1cd41e3818f173604540888893118e008405c86f5040a31b460086d316e6397414181b90362015410a41659166059413b87ff107a23cc167819308f206f447480f3120a1ed444b88cb031e0ccc11c8913022a044437a8021180202e41418da10da511e60c987b5112e232c40f8241066609ac11c80bb0e6a0f8465341bd920a0cb431c840d0c7e0b7416f885919be094c35486ab0c5a06f431c863f081a18b42c785eb08f109de0b282770fc62d24416c8351292320c11c823b032620b43bf8827122a208c60f8c7c922b20b43bf868d053a27e4424c15f121909de0b2868d04ee0b4c1ecc33f0eee1fbc3fa87f701e6064c107433f8e6a0f1c0c7833f07b11cd61748bc0867f064c5c68b9b193e0cf419f891511050f6644387a511c203cc1ec418f831e36c213bc1650c7e09dc4d489190e6a27bc17389bf1092205c44388bb0f4a26f248cc63f12321cd639a87f6923327bc16f89190cd21e0c0be49ef878e25246fd832d102e221c45d89bd937a2f0a48cc3c705ba0ba435485d70bd624640c780838326205c44388bb0f4a020a48ccb9b06660df411d8561171a370419145619736205c44388bb0ac109de0b282770ffa2464168894911e124660c2884985a22e6c1998893118e356c478427782ca22cc31f82770fee0b4c39ac7ef0fd21ddc4a48c8305ba0b7c19187e51bae19a45954277830a0f1c1688639081a18fc1998b9b065a08ec16e82df05d205f433482530d521aac31685d70bd6179c27585271b720ec41be8849022a044401087351b82156c13b81d907ae1bd460886d30c9e028c30648498c7218fc334840d04a618b429382dd0d52175c13e855c86fb23bc44788c3193d06f600a81c312c60aca0bec8511086212464f4165916606f446588970f6a1ffc41e81651352207c120891911d20df40be818f04d6032c6a48ca705ce322a48cca01120905960de883d0ffe22cc190810b02ca0b3c0c2837d91d203cc3da889711960ccc08a8111065a241411d823900420b7417486df0dea2464600838305060df44f7890106e607642238409127905965008164937b2dbc0e68d2487b326f41eb83d908911586199823b04720cb41748082837b22cc2b082d3037a1ff44e0c4f50d1a061441d83c706660cb411d82e90f62))) (q (q (ReplayFast.packedGroup 6 0x1cfc085813911de18bc34181ad0712356425e84651c8d1eb647f80831036215436b85b7139d1b5e47f87ad1206197409c88ef0d6a1fec041881b0b7e24ac36b88d88f5b1fec041881b056a1cfc085813911de35642328631097623fc35f85bf0d022c9c05b8a5c8e7f04e4477873f11b21eb46cb89008f5b020c498886f10361f6409c88ef1186223c3d682cd11fe239435c8af491cb1cfc46c87ad111e230c041881b0fb224c443782cd1ad623dc4ff88e5027223bc47f8a0115eb27c448149ff818e35141358c49044e182c5c48d16926323fc39f88d9027223bc3628931051e20e457a89010c621a1c4ff868495eb020c40d8d2f0fb124c639f88d90fb204e447780831036352c498473f8e7e24043ec80831036033c57a473f827223bc3ec801f10de1b0c041881b0e7e2d143178d73174d2d1639f87d9003e21bc041881b019e23dc47f8d1d0ff6073c4c78931851e20e239fc13911de1f6400f886f0d86020c40d80cf1186223c3d68491097a12d460785770e7e23dc52084271b7e2d140e989308e7f04e4477862f0e7d36e606385990b3e343c135826f048a074c4978db1893a2a1a6cbcd4f027223bc25d86311b2e30e442a4d978106206c49187d8974f2e9c6cb88549ae704e4477873f1ae536b6320865d06161adc355409d8cae0272043c087071d363618182590555275e06b89d7005e09ba38ec5570e392e964c78d8d1749366e4dc873a9b2f18bc61c4d738106206c3428c390d0e0e2442a85c9057a1fea09cc13911fd264635b89909acf18c417c49ff8b7a0e224d7c6690c2e183c4d7413993fe366c041881b1b2e04e44378d731b360a6c3ec80831036359c62c8cff12022364041881b0cc618c4342868305aa368625b84ec9b37366c41c80831036090409c886f1b420a6c3ec4da1810632fc40d4d9b82720a3c4374d97857e21526c2c40d08ba10c26b9c13910de020c40d86c10d7624046a88902827304e404182cb103504e6041881b1186223c3d681390fb2356e06389ec827304e4518c293107127b6135824504de064c0888117065a0ccc0ad8089004627b209cc1390106206c461888f0f5a014a09cc1391205273e4bd88f68273273c359865d0272236431880831036307412088c3111e1eb41d282e705be215464987fb19460f8413449cf8106206c60e8aeb074a1eb444788c30106206c4808135031a23462548ca318da015a09cc0831b75033616e8e1a81070a5443788d10272020c4808263019a28c461c89cf14ef353c47749cf852a21bc0c682630106033409c8a5f0106240409c89cf0cc60a54437825314ee35fc1554a7781c2036c3b68263010603344808139146230e414a886f051620e40f787fb11fe1acc48182eb1c3528c609c80831202198c13180cd096e12fc6078a7714621a0a53bc0831ab62402518c083120212ec477829510de06344e7828b107223fc359832d05d6240a4e7c139010624043318263019a0a54437825314ee273c25b84bf181e0b3c3fd81f11c0a036c13949cf84c6020c06689010272273c331829510de0b3c3fd8a311b3529de14a886f14ee0b3c3fd4a778106240409c8663052a21bc4e788d90052240c13180cd1463127c47f49cf8272020c480866304c6033414a886f059e1fec4adc9cf11fd020e14a886f0106234646c801f05321f62041c29510de0b4c337828b0272094c41c863905321f640c2832d05ba0bac4818669010609cc2c78ae91ae5177625086788273215409c85dc916f0efc280488d8d66268a2eec29510de23bc145839d107104e647f885514620a54437828b1072215409a8901116e165c13180cd0272177447b41398d7e1f64446813911b12236495846501be22341c441398a7a1afc145829510de105c09c89030832268c4688da10802239245bc263052a21bc145883910aa04d4066890105be0924461888f0f5a3614477895b11b2007c3ec8d9711ee04e448184190d6a23fc4688b9311ca10046d089a30b5a303c23884e3050209fc07a88b71156269c53b835101a606c420f8be7095a24ba45bc469116d3686248841f06a227fa6cbcd8511de0a54437828b1072215409a8263019a240447f85dd8d7e1772518c29510de0a2c51b883892b70a54437828b107204d448084bb05be09244ad80df0fb228f447284591461256e14a886f051620e409a890105be09244ad88e5053228f43ec4d85852a21bc1458839073a2152696c64f092a19c24b0c65712c1292612989c48e7f12f425a83891a02303a0bcc0ef02f2044230dc61b1a5917762db86830d0e12f41c4c6610cbe303a1afc4a30192045c088897716d6292427e8d850712022c077802507660d7c396873f0de61b4426f82fb0bb9361e31f86a89b0b128c51c4d778d8612ec5e34d7381c21db26b8c651058e19d26b4c2d118c716846314d5b8b5a23fa6acc00711b1304e2b18e0c95d706341658332826b194415d82df04920a8c19681350ce928c63188a3111ee391c72688fe946314f44ad80df0fb202dc318882d081a1ebc47f86bf15d617941bf8c130c3228c42298177149d2bae35f8aeb09c20d8432f85ad1255353e35f88fe9a9712ec4808d2f818e2bc21e5c663120221bc334890305a634bc46c8d6b11ee192433985970b421fec6a583cb043d352e3248675092235ac47b86730b320ec431186111186) (ReplayFast.packedGroup 6 0x39b20c8c0210872267c23640e783222faa05dc9eb005e150a010c0210176004c0738e6d001200443d38047008a0abc05b83f0804302ec00980e71cda002400887a7008e011401082af8f46113c263818709f9008605d81390026039c736800900221e9c03b807500da1e3c3cc803b01e60abc4b784f70326244c08881150a02008404583f5050a38d419882250de90fd609c807700ea01b416e82df1516158c3db871b07e913de00980e71cda04e400480110f4e1e2414a8bc90ef913960658c1889170dcc04143e5825e27ec4c042af8026039c2728e6c849f1adc5e340bb8272004c0738e6d001200443d38491055e1e8c1f880b70176122c27b824f0c3a10c41f244f78026002400887a70f4602dc09c849100ee01d40368a3d186e39a46a4824909ee1d843be8a8b0a1625bc4c084a9027e04bc3db832d19ca0c243c4450b8f46004c272c00900221e9c48b81388917124409c801300120044593879b09422c143db84cf0831093e009800900221e9c0738e6d02720abc3d180bb07e202dc248824f13020f963cd801f019e128458287890efa1edc2678bc70d6e1d82127c2dd0026002400887a701ce39b409c82af0f460fc4079807509de093c1f283f580ea004409780c719ca1df21f2c013001200443d384a90f6d093e16e813900260024008884505be1a2c3c4876107ea1eca05dc13907e202dc079849100ee01d4036878f0f3200ec1f2896f0c7218c431a842f0efa1edc3d5834b0482032c05d84a5092a254c1a08283049e150c0d8859903ad0fd635d86aa87cb033c250877d0c661eda157c047008a0abc307861508a50abe2488013001200443d383f50f36007c25087890f6e0f945118619055d0fd60238045089e131c09c807700ea01b44ac8c430c7e0d2c3dd89df12c22a2c1fa8a7b0d321edc3d9860105f2165c2db85430f550fd616e899687e3342c09c43e580ea011c022861d0c4622f41c4c6b70d0906ae077817f0221039e00483f103560044022838901ce046a1c4c013002200241f8879b0f4e011c022817707ea13f428084c707ca113c3d18aaf06960e543ca835107110fd6009801100120fc43cd84a30f4d06ae14b8013002200241f8879b0f4e011c022878d0356046c05b89550946131c514844f0f4506ae03a806d03550fc614c83f10536018a1f8c1390efa0904009800900220fd413582cb057e0b6416a83f10f121edc66f8757097e12dc31886b71a1a0eba1fac045016e046c03a806d053606aa1f8c2cb057e0b6416a87890f6e1adc31880fa8797355c3d9438988961eaa1b4c6190c1e1b044c143119a3a1eca157c6850d821eca09cc78106220abc0098e6d124604e2188c2930f010abe145877c800f004c00480110f36007c00384db0f661afc6f941398f0201d4036807715160a3c09c80451aa61eec1458013002200243c6878f0f3200ec3be81fd859627c209cc2930ee904de62987b6825300640fe40838e7e020c14d886e81070e24480808310aa1cfc09a8a30818709ac06b80c30e3902c662a8c6d126a329c06880bf18ce072c258892e815f19a435486ab015e2a0415582a904c2258a057c01504be258c1564083815e1fec6b583891202020c40d8321114232dc47b40af8106206c1c489010642228439f813911de223c3d780b1015e0b741f8846509721ad4464819f07ea2c72057c3f106421cfc09c88ef0106206c3d7846509720f2c57481290eda036413082ab055a07b40578137023504a606e836881630e24190873f027223bc3d78d2701620abc272850b08ca144448186c709160bac41c825906222b741568137181e04a42598e5b00fd144609c8d8f11dd142e1c4808310360c84450873f021604e447788d9000e363c48144e585ba04e44778d8f09170e24480808310360c84450888f0d690abe05883891202020c40d83211142223c15782dd0d421ad2157c0b1027223bc283850b1a4e0c84041881b0712228439f810b0f5e159c271848d0916240c1568d590c2e00dc51740b18e7e04e447783f108ca23fc05884e50a22159c15784b3033e1492288c73f027223bc232832105ba1cdc0cf85250966303c55a89031a361442272c0b107e204e447788ff0106206c1c489010642228444787af07f61b5c157c13911de1ebc2b384e5091a0abc03f4567981e23340f88d028163349c1f8873f027223bc23288ff07122404041881b064222843d785670f5a02c428f8491096619d46078d331a3502c6574873f027223bc23287af026e145c0f682ab0552185c31580b1006e1db23d6c4650a46146c09b8199096607b446689fb0551159e09c88ef0e7e11942b387378106206c1c489010642228444787af0daf0b7446486b59692240a2b3c19f0e6d0fc61c489010106206c19088a115c623621c4c08310360b2c1c488d907e21fec39f810b027223bc041881b000e240c35a88ff0b7e1a1c06a8a8c87130e241f887fb0cc604e4477863112b50fc609c88ef1a9e0fc447f8389027223bc331892b097618c439f8465172639342d68c0f081e15d42f243f191fe020c40d82c911b21cfc085800712060e241f886d710710fc6041881b027223bc35a80d50cc61cfc3d7893315ae067c2b38c0f097a2ed41f888f71bc222aa36bc0831562206a1c4c389027229da1c4c7ad0106206c42a86d7139e020c40d8855056a)) (q (ReplayFast.packedGroup 6 0x1e6c3a6872b06722a444f28491077e20a405b81851a8a31b40888117065a089c078808916e62472321c007003e1e6c1908347069218c42b68943108a28445e78b8f0cba2d9c3b0463d8b261f222eac0070f92007c3cd85ef016e1d841a38349073e0ea41d58b330baa038c0c286391b222aec31f879f146a1dba2f8c2cd04d517be13880e28bd713d42328d5519150e2600388450cba0e7c1d483ab0712093c3c685931c7e28dc5e745938c8218fc3cf8a110edd0e2632e83890adb1dc43c680c70ada2974422456d800e1dc43c680c7068e0d243a6872b06720b2c4f88761157624d43cf41c19aea07022b5c5710ecd15a64d684528acf001c1a2834708b232ac3b084f5075618e466e84911aaa367c3f54565996a109a2b0c5ed061a1ab22a9c5530b25083e2a98dc28107083c041453b9486020a29bcb2b010514d62a98b6e8a23158404143938aa60e4a27bcc170105122e7338082889f390c041444b9c1e020a1facc3b01050fc629a808287cb271c04143d994fe020a1d7c9a101050e0653a808286ff2674041437b86f6020a191c5ef01050c4629b8082843b18f404141398c86020a09bc56d0105046e322808280ef15a404140758aa617c2036c5eb0105014e2a9853a808f154c1c040458aa60dfa01dc56b010500862b280828027094c4c340118c661a0a004c6331391001e10e81370272001c3be8241004201dc03a806d0f1e1e6401d80130012011400882cb04d6014c55880b7018e1d844b7877508ca046c0bb832d05ba0c440238b1b0cd2265c15683d90c5610c425c82a90b220eba188c007027208743be82cb00da01dc03a8ab112de1e3c3cc803b0c6218d43db80b10f55087609b80070efa00840368013001200443c4832305b20b543db87570d8638b402e821d075e12d418843cb893236fa191c7890272001c3be8241004209ac05b807700ea01b402280d5018e25bc3ba846512fd04de09c80070efa004c0048011108a04dc3cd82bf15610abe0a7832c826f004c0048011108a04e4003877d048200840098009008a004449182bf0eea09ac23280b7023605dc0d08a6d0f19001e0038136808f01d400883e4800f01b403b8075000e25bc27b8139008e1e8c0798a11001231e40c8c639113d044e31c8272808f01b403b8075000e25bc0108139008e0114008840d08b2288c22786190c7e131c4b187bb02261e246bb87b712c22a2c460899682270084036807700ea001c4b78459081a288c31f87bb0022011c022844f12c6131c09c827506422fec18f864b0cae1edc6728a8a800f008409c807700ea01b40238045082e044c3d184f7003e1dd4230844f098e139c3dd82eb12c229ec54580070f6d044e00980110012044c3c6801f026f0a643ba411382260a5c3ba41138802008409c80130012004407980c9125210843db84910d8618cc1578c390d162112010c1370026004400480210f361e9c089878d18120a643be4021804204de14d81128043004c00480110f4e04e409b877d0042044c22e87a30f1a244c12084670f2a1e3c3cc803b03221edc66a826b04d20e9c57581390f1e1e6401d832307d602243d98371871e09362b5848a8323044c0318013002200243c681370efa008422e87a30f4e18c41e5813912261e3c3cc803b092206341d282cb15d6243c16f8ca300ad04de14c8113826e004c004801103221e8c3058e6d00421e9c089845b16b21e6a089c139026e004c004801102261d840c887a30c7e09043be8e6d00421e9c023804508de103431c8457098e061c48684fd0f6e12441e54113827204dc126824b0c1618140c887a3002639b4010800900221e9c1b88d310d320bf413c80e7163e031403b807500da044c02480250f2a108c22d896e86e301d40368077026e06443d180131cda008400480110f4e011c02284c709a60dc44b7840d08b6115c3ca864301060fc40c38139049a092c302801300120044088811704f2012402586970bbe2c7a1f8c191098e01145c28139026e09043be823f126d0dc60098139026e09043be8e6d003e13da09bc13707ea0082157c013001200443b08419049d0676331863f0d6e261209bc1370efa06443d1802108b60abc09c800907e206743d985bf0b5a16f42db8779075e1eac1b881cf15fe27da0cec63103221e8c2068139002639b400480110f4e09d403b807500da011c02287b3033a124425b84bf09fa04bc1d784c71246197c22b8a8b0d0618fc4cb86c1063d067603a8047008a2234344861903390fc609b80090022004c3d3877d1cda31643db4137852a004c00880090f1a0fc431c81910f46008422d8795081a0abc73687a7008e011409b8491085613f413984c7158504de31c840d0026002400887a700ea011c022844b010604dc09c878f0f32187c31f82730f7602dc1758b62889718e42068013001200443d38075008e0114321813788ae131c27887b31aae04da1f8c63903221e8c010840d008e01141f8842b0906115c30f827287e30e840c887a30026002400882950f1a14440098e6d055e06443d1802108b61e5422581390f1e1e6443283f08897004c004863903221e8c010845b1cda045c05b8a6908960dc2288c3a1027209d402380130012004417582df0ec21754285c63f15b113de14a878887eb267c23743f18f5e15ac3d942af8012004400987a7030e) (q (ReplayFast.packedGroup 6 0x2aac44440dd85b2065a01cc3a110e2241c06e8038801b00341298e510225037631885ef18720cd43318d8d0c6217bc61c8b87055618ac01b864301ba18f43ed8187136d190e33182ab0c5617bc3188435161a0db401a82190b9d0e86483887100720a3c2c685ef0cc60034005864307420f242e484ed03f201e4119812f055a3394444881d016e191616a8ae08c8716342f786311546103c01b8471107630e45c3801d0b2e231c3d888930c7a2da421a88f906960d9452f88ad103a150c300852d05361f6c06381870222045c075804b174a291461388808c7b20ec00e8597118e1ec444980b701ba03843ed881d030e2b8416a8bab131e342c1c481170396239c075845b115a012c5d28a45110208bc34b86010ca633d42a145ef897e12dc5514197816e24d201cc00d120e00e40cb881d08ab094c153ce5104e5065e482859705b2279201cc9050c96165c31c881d05b219ca009c59710e2215c0ce81970d6e1af448288f108aa00e400982a6800f001c4d74537800e14da1b0c00706c117ae0038c248a23001c28844f7800e13da245c007091517560038cdc8b97001c414456b800e36422a7c00710f90d0e00383428693001c1a44347800e0d1a1cfc007073d14360038b128633001c18c4509800e2322183c007118902ce003830680ff001c03f403991e2163448285090166002c01c40b3800e165c00d887d015a02cc00b850d1619142648284a90b2e07bc5dc87fc8073241401c80dd01c2142201cc9050b2e00e4286c639054f207416c8566807300344b182a70b1a0c24334850d0c3a103c3f88aa303f20f2401c45098a122072286cb0d1546172c55f895688ab1adc48285971492207416c856a832f21c41848669032e2714154861f04c2258c3554235961a2a8a0cbc871061219a40cb86ad0d56083c10e419790e20c240ce819715a6123455183cd079208d458c8962846b21c418482350a1a0cda11ac8710612065c24684c711e231d431f80af1762241419b81771219065e003830915a619a44cb82ad00261aa42a7861704be207411a8c391502241422a88f1066e065c284454f879a2b94551419d90e2067423fc295103911560f68454833b236c438854f10762ac416c82d5120a1ff435b819d11ce11fc24884a3187223c41828454833b1adc184863f033a02bc2758bb08b2712bc33c456d948e24d444881cd017e155a2b5c6bd11e2159e25486788a9f0a3c4384455800e22d422a450998b21f6a23fc29b16421f6a220c6310d12285c47c854f13ed063e15e818f04860af413481c704d62dfc62f82e104720caa215c03f13d10eae2698b7109f90ea622d844c8713031c61442c181960a543c641fb814a1f240fd82990ee107ee00383a9073e0eac05287c903f61e9c31880cb0ec20d1c3a6872b06720d0c1658aeb074a089c160884514ba0b8c05b84331052119c248874f19f6006c2a0856a8583001c1d28aeb0596328c0c680a50f920d1c1a4874d0e560ce41a1829d15761e7c120826b183a02dc219882908ba12443b7890f00ad032e00380a50f920c841cf83a907561a3403180cb03f718c42f540cb81961dc43cd80e5859622c2065c007064202943e4868d00c60d241cf834307520eac31985eb09b614f450b8550814b032c3f581fb0149032e0fd87610216032c05b818505a60cb408882dd01d217bc2ea863d05be0a1c3cf40cb800e07ec00f879b01ca1dc431c8829019612444cc40e581ca0b3400f879b0e9a1cac19c81fb150e02dc1c482c10ece18d406540e5800e0b34248801f0f360d0c1a281fb0ec210ac414842f0c1e1844220864f092a19cc3d385970036039423186b90ede1d3c727837300da1a9c28485fe8883001c19c872b059a343c00f879b092207ec21588290c6a1d9c68c8c550e9a269400382cd003e1e6c24881fb085620a431a87670c1e1d843a6872b06720d143d380e513fe1dba215c10b016e29742ea438998aa343c61789cb0cea19e413484e50c9e212a065c00707560e7c1d48b33014a1fac3b0801f0f360d1c1a4874d0e560ce41a18829157612443cf83890ee20b345438ca71a1e19d433c80cb0c9a193c2cb88950ece16844254389800e0eac1cf83a914be2cca052c761071202dc0524389800e0c8400f879b0c6215b4414838918f209ca1c4c0070756007c3cd8d55064218c42b6865d07121dbc31f8b8f073a2f3a1c4c0070756007c3cd8d550c8619041ce879e814b001c3a683ab003e1e6c0fd83210c6215b41c48d550326124427e876108560cb40af872b0666089c28080910df21d5437a8705028a0444052847f09be04942c986428713001c00f879b0c621d84085838910520a742ea442b800e007c3cd8631068e0d241cf83a90756355415c8b3318f2250c55d863f0f3e09cc3b780b71a1507ee00f879b064207ec318856d0ace1104248842a8883001c00f879b0c620e7c1d483ab16ce0b3c59984ed05f110ae003801f0f3618c41d583451aaa064c27e86fd16ce131c3b78c7904e602dc21584408acf07ec190801f0f3618c42b68185065a0bac145879e83f7007c3cd874d0e560ce43f585670c7218d43b8876703f60b346dc4567800e1fac00f879b0e9a1cac19c83430c8a1dbc2b38771059a2a44248882d10521e9c05b89ec8acf1fac322876f003e1e6c2b38c130f4d19161698007003e) (ReplayFast.packedGroup 6 0x25241998d0f044e0bac02b8db70712031c21c81170112124a02bc1750052064c5cd8b8d13e100a603181750f8e1dcc3e687df03661f0c2a787dd1cde18c4014853b059606344db8ca3074a2bac60d8057044e12442538df70f7a08ec4af86df1882176429783dd17ee07345f246459b362f722a7c66f198e018c0ba8c59198a1f7a0f4c63901c2297a0bac1e910d6153c0ba82d903d221ac14d87d5051e031c592423584b20c4c320853483d323c411a87d503d215c432241978482329c13581970501191611a87d511da0a4c322883481630b34058464582ea0b3445d88870f4a02c211ac175030a0b4c3228817018e1e9445d8111046a07fc199832d044e056c383471d818e0b4c13586051b7219ca322c71d11ea007c46a8639046a05d4169828b0c8a279452f85971356395a38ec71d0516191238ec01f11aa18e411a817505a6061452f86691cae35fc574464590a2332c4be42358c8a205c0ba866f0e6e21ac38e87d50fee0b4411a88ed133623d414581648e9b0bac5a4473f889a1ab4022806c8e6f19142a7472b84922fa238ec64503d11b5e2a186c78a5200ea361c4b115f519166b787f711e205d44908a928c8708c42f140c385ae030a31eccd700fd189e16b80fc8b27087403686a88a730b642c941c380da1a9a0bac1c302ea07a20e1c7d502ea205c145883503862384478862710d6007c46a88f30a720a1607982eb18ee3034142855900750dfe22d837e83871f5431e862710d605d440b801f11aa070c72b88f30c6609ca29ccb97035a23c44798175102e18cc29c463d82ea205c478862710d6007c46a88f30c661894129885116ce14e647a8b971aae1a0c6a184b71455070e4798175102e23c412a862710d61f5400f88d5081a0a2c41a81c310a214e46ec863f11ea0bac61587f70b7e26aa29cc6330c4214e46aa8c4a8387189c435801f11aa0a745b388f511e619745ca8175102e095400a88f10c66103431f862d0a72355434085bd1456311c27581c28c4f05d42a7c295102d11062cb89eb0075070e4d886aa82eb070c3fb81750882153c41a87d505aa2ff22a7c28f10d511fe3188d5518f511060ba829b10d50e863608a708387070c479817510d623c431886c10b7e34747318682863b090c15f8268860719046784175838623cc4788d6f0c6205d442883031aae2e5432e8d2b1aa905d60ba87f705920c84318831d00c615c447681cf0742355444683a78b2e31721d0c32100c62e5433186311a550c760ba87f70faa031c2b88c9f11d905d631885bf02ea0be43ad8d5482eb16fc190863110a20c0c3468b950cba223467e8d55097e2ad42f38575008a0ff4038806f02ea0e8449187d482eb05d42778641063a1ab21d0cd87198624e219ac529055e15041708ca906550c0e19080631caa1f52157c2e302f60cb20e1c1c3055e21ac16588d510d6007c3ea826b04820a4c41a42af81aa235211ac57111e1070e11a88d5038623cc47882af051e20d2157c0cf131e24fc47681cf0fee347424884270aea0d44453423585361f5210bc2d51a6907ce3178d00838723cc0e18b8710d5070e46a88f300522e5a0cbc2af074d026e03480d70681020e0258a5280a7097c0f981c4802700540f78e048017215c43880130016065c4838303052a0e8429e86270a4e18c42f78c390b9a198c0068597103a070c00d8053013608d41588a03055a20ec16e864311ce085c3ed8083110222b42a18c3d118e1ec45d884710f22131c0638699131e06c43298cf4846b006c2a780ad0469070e0e1833505550e8647c8b91142e14cc52a801a8607004c483885710e218c400581970bde17340068663118e1ec41818bab1722285c52a840f003618b414a881d0742110413a8d8d161e191c16a81f311ce01fc267826b0102181430586991a6211140ad82fe8883198c32283a1816e1102181c63d08fe18c43ed8663001a231c44986c303fe1ad416e80b30606020441d82411a9213944738e6b07411b0e31885ef0b9a1f6c29e86630b2e1ff42e781cf079227ac1d088e7099e1b0c41d83031406046c56d46c3931e03cc05b844507fe10d231ec6310bde1734331800d0b2e0a5c40e863d11ce1b0c148883a8d87165c120864305ba2b1435ac00d0cc60ab43fe84ed15d2153a31ec40d0c7a18b2321c7b11126133c44280f7110226d434d86010c061954329822f088615641f4873902fa13e231ec45d027229642948c4e832f00344838597075a162c2c4858d15ce0b740cb8631142e13b42e6863d0fb6190c14b881c8c87073c4f583a111ce282c4da463d8b9a18c46c6883b052a20740e78e6911ce27ac1d0c40d027218b20cbc63d120a16342c58d8d10760a5401ccd2f1039003612f82610035002e483859710e20e8401c858b1b1a002c15882a904a60b7440e800d120a065c6a888f0832f207441d862b0c2e065c31ec29b0fb5065e0cb84591a92239a0cbc03701bb124457b400d8072162c1d0800b0562094c40e823f075a285c56284ec801721c41d08039075a002c00684ed01ba04bc0b188cb02da065c05b823f04a6207416a826a8b9b18c44788b87097630e20cbc8890cfa0cda06ec3ad001a13b450b800b0b2e0d2c1d688cb04a6207401ac1cf0a950036006836d006a08642e6400d8b16363441d8905001a207406e8907001624141d688cb05b2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f42152c8dd12ca127a056c253015a2f6c2b182a50cd2223c2718cc110be21bc28442a5898e02b414a82a510d6219c12982dd055a19a446f888785d60a2c418486b94f6237a2b1c2a5015a0a5443385630cd2330416e8e0c8ac7131c46f886714f60bac418828d0ac61f42432c19b034601fa152c8dd12ca21ac2418b30815b02b444788650a12221a056c48d015a0a9410d882d11b502b60b7848d09e221ac26380ad00fe1f5443388df0c960a2c5fd883090d72374331886a815b12340b780ad04a607b4155861114bd02b6056812e911f1a94443c66904a60ab4246816f055607c442f81ed00fe016446d882d043d21f617386f890cb1234334825310ca0aac43c886f957a236a432c48d0cd221ac16e830910ca219a435c8dd12ca1a0c6a185b510bd219646d8e0d105a20e242ac8dd10a2136c42a88631026259434248638f3a21fc0fe485591ba1984425868690a3006c5db484b8b7a380a3f5c8db13a21a0c3428d430b5a1faa422c3fb02e920e61fd85fe906b068c2498521096a2374248859715ee237c55b884d058e33aa414c307092620a419b482d8b8216bc42f48298926066c03f85ed0a9e138c2878ab50bfe170442f481b8a0617dc1fd86ad060e142443389271099205e31f84e70d55202e4dc853f048e1834051826a8ff71d942f047f7877e15e437a47f1896a12f406c47eb896a217a3ecc40f0966242a0a2c121017205123eac1a3066d070e10e81c280f304bc702807919b10ea609c840d07511f361ae87bb8e5e10da127c65d049d14de54d86828917122c29b413d827a2efa02bc13d00ad191609e8644832f04f40cb40b1827a02c238ec13d0e39030e09e80c2866b04f419a409b827a026a3dbc13d1b7107f609e81fc8f6704f446847af827a2a9a1afc13d06bd063e09e818e8adb04f42b647ad827a27b23d5c13d13791e9e09e8b5c829b04f40a647a5827a39723d1c13d125d055609e8154891304f4244479f827a39623ccc13d1cd51e5609e8c568f2304f45e14541827a15021f0c13d07c11e3e09e8c108f1304f448e431b827a0c6a3c2c13d10151e0609e8c40868304f41a0477d827a35923bcc13d1b491dd609e87848edb04f467a4767827a32e23aac13d19a51d3e09e8c6a8e9704f46344741827a302a39dc13d18050bce09e82f28e6f04f45af46f9827a257a37ac13d17b90e6e09e839a8da304f436846dd827a1b72379c13d0e951b7e09e8740840b04f410246c5827a1be233dc13d0de901ae09e806a8c4304f43794437827a1cea1e8c13d0dbd075e09e81d686d704f444842c1827a292a15ec13d14890a8e09e89f8823f04f408f40e387e6149205acb870d89006e0718dc70582198c310862f003626fc05a85c307a2087c42b82bd0ff902d6330865f0cc6188431780170032003c5998343057a15442e28b3a8037198432f86210c5e14f400d80170032003c1a18b470aa1006e310862f0b8615441a5801b0cc602d4135860b0486108c42640b58036198c05a8243086d02d6310862f0b8615441b5801b141e198c05b86490c461894310843719920a4c05a80d5106102d634582f501d20a8c150811d03c2071405a839e886f035442642c18ae221c42b8801b01c6283c33188db116210dc40e40e3852a283c310862f01c6170c33d83d10036198c1608a888cf7006c66642c19162087c59440e3941e198432f80170032003c16040d9967e005c00c800f0195006e32f866106ce283c31186210c5e15c42a885c30cf6005c00c800f086a006c065878d052a038a00dc65f0cc20d9c311862f086a036400d47078c1209ec51d46ef8f7a007c3f343b9881a0ee2366c3f30972146a365c3fb060d0ea61bd83a8812f147c04b851a8d9318fc2738be28d8b12f434346bf88f6146c1fc85b70bee179430e86a68d7b139c35346b988f61a121afc18706bd08ae32b822a8ac301046e5447f87ae11fa157c2b9055d153e35d856088cf119c56840298d8200a227ac4f50d9111be27a846e834f13d40d344c389ea130a260c4f5098111b627a846c8a7713d4365452389ea1b321fec4f507f906a627a81a889e313d427844ef89ea13ba0bac52302e9147628e81748a4314840ba451f8a3e05d228dc51b02e914962928174833f067c0ba41a3834605d20ccc19902e9066e0cd817489c313840ba44b5896a05d2259c4b302e9145628a8174834306840ba445988b205d2230c46102e9117e22f817488d311a40ba45178a2e05d2289c51302e9146628c817487f70fec0ba450f8a1e05d21fcc3f902e91416282817489d313a40ba44e389c605d2273c4e702e9141e283817487e70fcc0ba44b9897205d225ec4bd02e9140e35c81748977140c0ba44938d8a05d2232c46502e911ee25d817488c71afc0ba43db8d7a05d21ebc46302e900a635986bf005104f646383d7007504ee09e813b04d50f5e1eb8529117e15c446343d787ae0f6c2ad42ff8a0213f40488c6483670f9c252850080c7350c34285b51a7d00a62a7802910e611ec0318ab30052153c439847b0c621bbc03180290a9e21cc3318d6c80c700a40ba806310c61f1443a878710ba015e68783891246031c0c3826b022e09bc49a8605048a008c02b842b099e26d46488d3105fd015e0a88cd0805305d4014819317362e3402b889b0596356a02bc2cb02ea00a40c98b8d1836) (ReplayFast.packedGroup 6 0x147c1fc846a85070f5c1fc852484f3092417a8a3c8267124c19b4001826635440738001120a09e42aa8575115e0dcc51d827d164509e601d8904831704cc6a8813301ce2f243ee41338316039c00082eb026612a414141338316039c00082eb099e13f40c3813319e621cc14b87dc8267000417e84cf031636cc17d81df0c421d0c27c84391b6e04cc13c8b23088629f413e860707da0e5c2af83e884f3133c13c82fb05fa2d442aa8559087d04ce073800105f60bf4175813305070a544394133899e36cc21c8db7026633ca0c5c0e7103e20243bd896b101a192c5fb800105fa0bec099c64b099e12a44868cc503162bdc27c81330af20f9c24086f880f3005c00c807881cf000417586e51aba1b94073829b1a51077e46c84fc81cf133c079800104f20a0c37284450c062fdc17d82fd1b66039c03587690e2e181c0ef81b10bc215e42a28e21007623e2372c001099e1b940798279088a112414186030ab22fda13cc60b04f2111221fc43f0505155626786070aaa110a21fc43f1bdd1b9637284010002133c4ee8da304f209f46f785558c0215545fb46e580020bd417586e504821ce464b87c28e731ce431888910fa11ce639c878115111ce634687390f030a6c3e887db0d82365461c85ad13811ce643686630bf6219c6498ac50fcd1b9600082eb07761a6e4b987be87770a5414c87c486ef16dc34440019cd2133c21c8dfb1b6e24444da869b13a603dc30186550ca609fc221822f0ab20fa427c83770c4201ac3f787810dca1c5c1dd8391009a00040ef4377899e26d432a8dfb087236dc34d8653122203dc4e9827f045e180c221855907d213e41bb8c9107220eec39c48d9811e13e21bbc4cf136a1a6c301865308860ddc39987fa91ab133c6eb48d185d6065a1cfc0db01c20e7a465c49119f611ea464c0291c6504f6640859904d23284622813c80c706b403186828ad318ac12b8568918f07d441045fb805214ea2bdc7b90bf615ec0e581d30a730b6433986050c021934327826b0a8619e429c80bf07761db464745fb985e0b6444d87b90b32167c2fd889b0f721d9a3b0c59f0b320b642fdcc6d194619122bdc2d919010bfe32686730af615e461a42718cea193417f41f5851607d414a887483eb07d414c87df04e2231c46f883f0f720b4c09a82a50e6a0ccc42d82e711a220043c481e90b1e020446c876084e309c414c87df030a061c464887483eb24241388b9704e2242446388df052a21d431c853b1196216c12985fb05f207d413945fb8bf609c2465c83f052a0e7443a4271852a231c46f8639107e21d413888cb10b630e446a890891b307bc4c648d584a620fc14c87df10ea231c46f86390f72061416982a511a20ccc39a82e70f122de413948cb91be18e409a8909035a1a12138c875107e231c46f81f504e2216c16f88cb026a2422465cb9f08f509c646388df0c72297a0fac83f05321f7c46388df04e2036c07080a511aa216c0fa890911a2304c40084b90966004c3358cda83eb351c25b81f51195235651b87de91a320fc14c87df059e06141998735078e08ec3dc82051136322463687a507be2f5a463ca0d1376231a464c493120d231e14c87df003e03242138491095e128c4848419192923161b9852906a2362c54a8cf70ab6276c0ae822f13c206f245ec5a30b3622f2461c3510a862f842a58be70c0e14b401580c1083e1b8424d84ad0dbd23062578426917f107c2138403080a034c20d88bd83921e8a45dc6f31ba922d6017802d04dd030e71d8bf30cea2a5c33c89cb0c9a0ef413480c30c8922ae0e782c91941223e46f829f8c6211ec340424385be065a111c8db109a1fac40982af056a2974455832b065a023409887eb10260ad4121888f04460a7a19ac2b5066922ae3f5881314ba332416f82931061223e3ce887f0a8232ba3f5c7eb11b5125625284950f091fae2b887ea90ab138c0e147eb91b602b401d4201896a12f442f40ad91b60804056888e8ac70b1449642b781021e62056c28b0ac6234c1c1804511ae14a446d80ad0fe60a643e888ab11ba259442a82b7092222d43f586830326165c6428500916b1f4434187eb109611bc0c98483187e045215bc3210cc606b432f884d1bda1fc415b894890ab237442a88df035a18fc4468ad9109522ae3f9866f19c2059446f48a7898e253427345638516158a450c2db1335224614d88668ac7236c418856311be2244447489f86e60e0c0798c77182a1a4c6f24891850a136a2b1c8311782158a41ac1d106aa151a40dc3730a520b442d085430ce63154301864f0eda03d607a84468513048409187a2815b02b446e89650512165c40d40ad851602b44184829858e31b2056c0ad109a0a5409a8866851302b4426828911ba1944163867285130a24319881b8d061a1c32f86611b32217a144c28911ba16fc46d428991b6206c41880ad109a1944144892510cd206e44f88df112220b4056884d09c6206c09a8867106a20a21bdc13906f6121244fc0ad109a0b1c4f24891815a299c42640ad815a223e14a8866815b236c05688dd12ca38ca437c887054921ae05b8140854b0b4c36c40ad815a237c145883105d621aa056c0ad0cd20a9435586410c7e234c14a88671062183c14c8a5f0fa202dc0c28a34854b19a446d82a505ba0c24433886b85a60cb40c285638532)) (q (ReplayFast.packedGroup 6 0x2f7c4b085eb01d611641c88355069e1c7c2ec8e1e872308bc4f08b5307220e2c025855908751ce621587e3049e28dc3f3456d88561f8c0798a110d16200412787e68aab039c39c45338a66097c31642ff881e1164270850d12822c52087c9410a19039e3fe856d0fea0e0c21587e3021e18c417f85551002039c2328463090213b434342ff88561f8c4288a6108c60004400410f88561f8c3f487770ffe0bfc3fc836704820dac49a826903961de40878c550c9e00ac2b380bf03ad1de63bb842b0fc615b43fa82ff0ff20d9c120836b04d2072c49a802b016e042c3f48465085e0d2c01d8373017e29e46c4436b85b21ffa17fc2ff06cf0a643f042ff8ffe0b64010853d0ada1fd43f4837306d631b417f83670de915b621587e30ada18d46c280b701be1f8412087fd0ef22bbc3ff4779805221422b6c3830ff215b43ff845d081a1de421886390fc21fa43bb84f88adb117421587e30c62361462183b9016e037c1e487e1126a0afc2b686888ef310ac3f180b701be2bc43f0476989662cea1e5c63f09ce140c5f1806d0d9a360459d414b8796052c06a87e08cff1934327843682971fa414a87e705a612bc0a587fd18da19e454b864d077a1bd429e867e87970f2c2578c8c8ec30fe4234817487971da41e587610fd21ff437a853d0aea37c446047698b322b22215c28f08551d862558b8a8e77006c64c473992461ef2394c6310d6e350a1b5c2d90fd21ddc339860504d602dc06880c7017e0dac3de454f8d76153c43285208b971aec3328cb0845308a42f1442b85261ef42e58ac70ff21f9c13a842a8e3b1164621442b8e3a098c3f48bb3018e06146518c4904d609bc088811702a20ccc12281d30856022439d471d84c61c745d98d448e3b089c6244229846208a419540758ab601d42af41098aea1fb203ac22f03b9014e6878561048a321a00ac635002a14cc44e8abb00a6354c20681091c4205cc03a87288e3709a46508c5d048a091c45a8dda80f733dc03d8c348e0b26243f646af8ec21d9a2f8c0290ff9179606385f08b970a2c3f045b1897e2cea2b6c6630fc9155632e87fd0d66355c6d086828a9b140c40b45498b6238ba240c4b70cc2103c2f2444f896e27ca205c47b0bc9029e05380f3081505ae0b5848e87c3116424541b789c612d4290413d8de631fa098c81311622082092c5710019009e3cb80270262297203dc22f0ac1009e32b82e517410036013883b024a003409e88930f62063a013c555001b215c013890506b2198c03d88db036e003423d86310d1106de09e82c906b201ec46d88930f6211943ed80c703fa35146248935047208ec08dc1510545003601389050cc604f4164807b11b60d6423d8631036e23e450b87d9081e1c6c456842d006e02dc2a6800d0c5a2b8409e82c900f6236c01389050c62224c13a811b1576191c48388e704d618143048245048e339c51d826f039a15820dbc597004e241409e82c900f6236c1ac847b039e152209ec1b70fb604f442b87fd00f6236c013890506b218c444987b10cc6324c0fe8b9686b30d643ed83e1036f06dc39c43e185961cf424087b105960d643ed844f0472224c41d8ae1194e02fc1f0448186b20492227cc1d0e710d6616588930f62031c3d6413d836e20ec491812585261f6a087c675094a19cc2cc813d10161d3a013c027059a224c3d884a9031a19d41998e0d0ca221243d9402786b21f6c16688930f62031c0c28027054a0ccc2408d0f04de09ac16e883b036a08fc302844f0ce603a43db820b021e008c367402786b21f6c16680c704d61824302826f036a248c68784810f62224c38e8185066619cc1058a870d9e32a41528c6d0fee008c013855d021e05040ee815b0e261c140924367877a0edc1c54359859a0d9c1ac80b705262b821b3c07b11b612e42598aa30e7215dc44987b1036e09041668ca704d615b40e681c7017e169463687a286b301ec46d86af0c6a11947258359085e26042e5836705261da441d4199833e066403f4769913a04d442b46af859a224c3d888f9196e13e627c8766882310441a340e58942030a03dc07b15e6241203dc41900f603946048b9681cb105c0724419803e105c20c801b09b5119e31f8461102e1a9c04b86af0a3d01ee233849100f5119e00f87db0d0a18bc06a88f9193e119c39cc29310751ae631886b88dcb183c35ac6a70d561abe18c8509046e059a2f0c4bd096a2a8a2b9c509102d155644987b10485150611d823907a106de0db8e2711b506de1208267036e3712133c241059609a20dbc8930f6206dc1218856836f00ac13380b708ce14f444987b1017e1b3c0db81b10d5e241a0dbc4670ffa06dc4828b7b0a731d6c2f741b78f62224c233853d0d9e12043ed836b0ae622b429e8e21008a31b444981b7036228ec2ae88e70fee18fc4538aac86d718d433c836b092212a449e8465035e10c41ac8e4b068d119e12088930f6223e42338905059a09a427cc1cb03a61d8429c44678f62224c121885709f2198c3fe88f90596389c2408935032e236c3ed80b705ba0bac17382e90c622e5c2a08aeb011202443ad85ef14c60be455186b513ee119c1a58391115913e633187fd1c4e236c3188c9284870ad4121448185962ff2221c2250f1110fe0468788887324f43bc43e98c6218bc26d419181e6094c0c843978a42) (ReplayFast.packedGroup 6 0xb3c1a786f90b3627ac0e4820903ba24f428882eb09be13fc1c2855b08da028c0548140832b14a40218919047608e41028759031a10745a78cf70aba0e140ca84ff0d26137a2a4c2930f7d133670e87c088ef0e142ad43998a9214020ddc1bb180207720cac41d00ea0cc429f832c80eb15541cc85290086159438a8195037a1a4c34882eb09fa13fc23a83850c1a2d3c0dd8074832b14a4266819509fa13fc23b8475070a18340dd8b4e8acb1d9439b85e28aab33ec1f5854988e613fa0cac15f05d213fc1c28074830306040ca867a8a7f083410389ea8a230dcc2ad822f14fa010c0358913063619ec3698c01081211b2035c3730ab608bc02180750ac21c5c204806b09bb111c0ae83e2883b06341084403883e101420187a2846308c456a42118a52150c2a3821104160cca116c22d03b9105603a8d890dd61c5a1c8c52900862d3c2ad822f167a178c0de8763099a1bca1b5c5a30b360d445e688be86c311642f5433f8586195c65e81e5051109c6201849b083d07363d586730aae18140e6826881f31bfc07c41f38cbe07ca067c0cf17c105fe3cc803a829719ac12f891481cf0d840bf87f301aa26240a587ff01ce1f9c138862f0ff237c426e8423170e181c2b2854284e326240a587ff04e20afc3f2866301aa039c3f3833f09ba1ff45d58d12867f26243f6814b0ffe039c3f38b8706d6269c3fc417f87221ffc0bf8271067e1f8415f87e50cc6039c3f387fd083a1b04616439184e2039c3f382d9052a1f821b5c62f07210d7e0c384a3019e09045d6835e85fb198c3158413082a22e4702417f84e218e4318836b0fc103be0bf82fd01dd137629e8df112ed10ae27686828723039c3f38b870722006c341441d81ce1f9c3fe86c109da1a0c343865f0b610f2e2548a3884e309c41b0c7e1067f039c20e42858c720d94070843282df05bc277427188561f8c49a80e70fce031c14d87bc849f0eb427641eb8c9627942cc859f04d22a44405853f197610da084c40d02722a1207dc5250d421472073cac703d61ffc21587e30fd21ddc1698c6d067e039c40082eb0c9627d45488b49065a339c258808d02f61be2073c42b0fc607ac3ff824f01ce1ddc3fe80fb0fca19a431f82710fda042470684590796139c022857c82130b7417482e70a9a0b4c25481090e7909c60f587ff05a62b1c19f8c6d049e039c3f487fd070609c4254818d0a0219e419983b701221e9a138c45b07f2140c273847f0d9a1da428d424f83d6093c3ff40e783d61ffc073824f82961fca073c7f501f61f9421587e301ce1844311866b0cd219b44008b3b000212e414287ed06c20f5c21640e78fea1c140f587ff05a610ac3f187e90eee039c254818d0e7a38340d982e704e1039e0f587ff05a62b1c3fc87770fd213e43f080e710021ff428882dd054a1372073c1eb0ffe093c54887bd0922039a288c42b0fc6140c2c98bc109bb0a643de44d3881a1164218447f8a061b22236c5810afd0e462a484b50e750d9e174828083d707ac21587e31c4e07ac19083670ddd07ae07d87e50fe618c40f587fd00521f84129839101be09ca1c8c7f303d61ff4231842b0fc61acc40082eb031a1ddc3de83311bfe03bc0b0c78902b30634198832d13c60244659811681df03bc0ac84d302c10de61ae802d004a045a0f5c0fb0fca18c433181eb185a13b20f5c0fb0fca18c46ca410999f61e2207dc0fb0ffe10ac09a87e281f710ac3f1839d06f20a7407d8491096a12f423d8b3b0fe62ca44588801172a04243fe84ed0bce0fe42ff41098fe60a7459488b110022e5432f857708561f8c16f81f308561f8c12487e90eee1fe46f8827f083e109c1128603080a034c20d82a1036207aa07dc1090c46106432f86610fe603ec23f87ec8213042440087fd08c621441c887f30787007c26d43918ffa0e3623186b882132e5432e87fd14c21fe41c684ed0b5a138c08487f301f61afc1eb87ec8213070c34683210eee1bbc23387f5118a04221c6cb950d0d0de621587e3053a2ca4387424b80022cf417d84cb0d2e10dc11785df0e66357c13f8379049624f43b6804907190bfe5ba86710b3e1b7a142c3910fea03ec3ff87fd05fe10ac3f180e70f7a1074142816510010e4607d87ff158e1fe41c887fd0b3e166417f863908561f8c07387bd07061fa43bb840d08b21c742ea843107720f0c0d780b702f211b43f382a505a60b9c0c28c6d178a1be2236c4930a4a05dc4328111022e088421dc04900960af21c8c2ff01f61ffc1c882d3083b0a543f3439185fe18e407d87ff08561f8c07387bd158e1fe43f4833f13ca19cc30286010c06193c2a1834b069e1c7437987f50ea203cc51e844502be137217fc7e101f6039c3de842b0fc60dac5fe424f88561f8c0c5c2eb054903ee318839101f6062c2f887e0831718c41c8842b0fc6039c3de8ac70fca03ec331868907060bfc3fa80f3031620041278d57172a1f9c2e7846d03260f244fe842e831710ac3f1818b08c61ff217fc3910fca094c318842b01ce2b1c3fc86630d120e0c139841d05fe1c741e48b3a883b1034131842b0fc6039c3de86310cc61a242cb87e90eee02dc07080db0eae14440c381af0a5227ac08880bb01d610721c8c42b0fc6039c3de8ac70ff2105c1c187e90eee09245de85550fc215b43fa840d0e72200432b8d410d16))) (q (q (ReplayFast.packedGroup 6 0x202440380f1083a25ac406881d05a232241e382dd05be0bac1748805104219a4281859306e60e6433a86731c9e169437c831b010f023c043439986e618043018ac114750cbe16e8ad286370b44196833305d21e3a07dc46907ae0cba078c80710121dec40a83c701e203ec24a80fb09220b4422f839913ca2084273881d07f20c6a1ccc45f05a2168440c881d10220fe409884e70637140c28d40fb85a219e42d0896681e320346e4880705a2322440a80f110121dec2d086730cf2180432784910a860d2c1a7835106361c7440940f1903a201c1cc86110c1e0b440788815074218d440c85a11336158c33c86731042201424886050a0603ec20586aa81f70b74284832d147a0fec0bb87bf08ca03ea1d0c81507320b44404877b102604c45f98b070742131c20589dd05ba03dc3c7832a8743204c1cc881d05a204c42818b0717e6205420086110c1e20243bd81c30d560b74195832d0aea1e3c406815307c503c640383990c2a184430782d104ea0e8440c8635102604c400f84e70a061efc40b86a708c217b422880f11af10e861cc861105a207fc337853d0b420e844cd863b0ac619e44108459100a124428180970ae50e6616888090ef610bc4098635103216841e38d2d073219e21d0c66f074110be16885dd0b4a1674637831a883b0b4463783c70f0a129457d440b903a184430784c709ce140c40a85930d52175c2ba880d080f30d41f7c60707c50e86404877b103e039c4d48ce10b420f1c33c88210ce6139c3278399894a1e121c7c24905ea27520efcd3103be19ea1c5c37317f2362a1b0c2dd06120a041248804865f204c00f87be85ef0c6435542298b5a36ba081c4bf074103c6308860f0d560c542848199108902b620683608143248c67c406b818e085a026c529106a14a42a3837313b633dc1b985290ab608bc0e4807506e614a4021855b0a860e2c4f085a30e8213743cf403d80ea14a411c80a103a2072410585430a52010c67b837306760d3c035803d071e1e7c05683ef02be057471a8744807b14a419d8cf700d60dcc2ad803d009a02b4078846d0e0e111a078c60b081210f449e828105d20f42056c37307c61124204893d01ee0f42026c03d069e0cec1b98741009a30141f1404d807a1ba449e804d01da111a050c97101420d541a7833b04720dcc29480430ab627ac29f838f0b3602b402680f1159a08a40de876309ae02a2078c37307c6112420380f10df102b62cd834f06761b9c37480a9180a101c1f140a180ea0d3c1f787430e921d1419d823906e614a4021855b13d61e7c2cd80a90bc6135c32a82ef0d31014e2948103106a33dc199823b00a607241058dfd00d5014e056807b0142040c0dd80530a520dcc2ad8075064227ac3718597065e0bdc2318d3c865f02b403d8303851620ea17bc5d70bfe0fcc69e82b3853e197c33080d9035902b62948103106a33dc0e78ca704d225c41998245067608ec035407b8142040c0dd805306e614a42ad85d7106a33dc03a8809015a2074199823b00d607244f586e30b2e01ec23d863108c61a042ff83f3175102b603a832d083a207428180a1020606ec02983730a52156c2eb883519ee01d4056807b08f618c432e89a30b2e35344f585431bfa07241a5827717820cb43df82dd08ca2964354427786e6156c2eb880300d607040408318815b0dcc294855b0bae010c49085a1140e158c40281c90606206c401407b8a52225c40f81cf194e09a4123824500f5014e1b985290ab6175c41a807500a6237c671853d015a088c4098303039e329c418405390fe33dc03a853d1336136c46d88dd113e118c02980ad102506ee2948043082e22c44624103820636d419941958a92200a081c0750a520e0c021883506660cb411d81950206239c46981bb11d6266c17288e9109e118c33186b883770b7403a81ff0a0606ec13b86410d72059447442778a061aac35484e30bce341c13b85bd053d09de0ff88e9124205941458814837719a432e884f04ee23a2081c2dd00ea0e0c02281ff020618fc27381b911b622cc281865d102d06e622c857c82070b7411d8075070610740dc81f511be208465b897b020506e616e8529106a01d41c1873713360b94081883110fe0a2c19788128207011422c810310462164323847b0c6225640dc84d282070114081800d170220ea081c459056610340818463107a191c2be89590a0e03a44fe81ba8567186450a81b912b1040e206845903fe14f4205883d0c8e09642be895909c203a40818111016e06ec25c85051776258c68f82b305ee17fa0ddc42f08620d2c31c88ab103d0656022839903760b740ca8477106624ec381447788c218fc273857d089a236c311854c832b10740ca883f0e6e0cbc266441d92760bac46341bb85ba1f043e887d303761f6c175840d0fbe18fc27385030e7d0e6613a819505261f443e981bb0c8e15f4273828b0fbe1efc39b832f839e20ba0ddc7d108b21f4a050c529047202820cac82705261f1a054c59b0b461bca050c231065d01d670d891904720b3c0c6841d06aa0d3c19d852900ea02a460d8c1d02be055c27f8385169e156c05089eb0b361bcc3b186428143072410481dd0ac2050438980a1014611b437940758a520e6403a8476815314a4021841d06760d5448c823904760f4438a867b031a06540dd82050eb2) (ReplayFast.packedGroup 6 0x13460a6883a89932074006887086b30d6440e40f181e2039a0f6c1ed01cd08560af82148433086407344958526209223fc493098e2ae434c44418ca20b1c41486730cea15e425888ba876306640714361855a185c6ca41e58fd6204a00dc01b142e1a220b7c2050e8d048e15682ab041e279c0b786b082431f6c22080e70cc61f0c16183610cbe1b0409087d11382247c3df801b0fae1f0433187c304922542090c44101ce198c3e182c306c21f04124865d0fbe0bd459b83b100361f5c32481050ee61f1c2518cbd071e0794091812103ce1e8c1ad80d3084d110659b87db0b92366468e43f79a1a2c2a1c2c0730f890d861b0828f0f890d8603980bd8fbe1f6c3598575017a1f2a082c7db08c6041434383350fbe0d843e2891f0f7e3474073873b0fae073c220410588c612f40828b370b5a0e1423d8cc90fa212442ba85710f9628643eb43358cba118c19a83f70b5a179c4d186130c1e16545f186a9046613a423bc83900fd0fde19a83f708cf183c6ab43f788c6197419a83f70d4e17d434343f788c6131c27384e30fa635f42de83df0fa210041f4806d0aea0f8c3e543e987e617fa19ac5750f96118c19a80bd0f810cd6231849108f61f4408285ad08fe1f4c19a87c50cba389c1c2c0110f7d0cd60048a9f0f7d053612482df05760cb4387808d02990b263348633093d070659c8ae90ad506a603a81cf05921c6a082c4b507d102f634780bd062606a43e140bd820a1f7405e803b03821f1403a80e70b7e197432086ab0d52131c2eb85e714660dcc3e984eb1afa0f7c4aa87d0835304143ee803b03821f143b987c70632020419a8e3c820b02f408283130351041605e803b070a168407381050353299c3e14105817a190401d866904b233c435585d70bda179c5198373050e1f4c08284eb1afa0fdc02c828f035202621c2c6410a52150c53387c30cd233c435585d7098e28cc1c2891a88bb30bc3df40bd9c7a02f43ee83ef8ee61f1c15acc2f09f102f601d85290c821a3413a87730f8e19740e087c508ba0a7c3e88351118a0fbc3e987bf09ce205c03485471a0a1a9c16e83130396175c3e1855d056a02f42b0445d8cba00ec2cb85bf0b5a16f40738d7d1a9a12d45e387be887f0dcc51943ef8c6625720e0c65d007619041858dad0b9626442eb81c11afa13ac57287d314c20dcc51987d6838316f41ef80090f7e33243e881c10cba350c3178a1f0fad07066d685cb0076131c27384e30fa635f41f981c10fae16e42ff83ef087d07061b9830b0a52070421fc5d718690fa625e8d7c874b2af4073407380e61f0c1728b9f06c101ce21f87dd07d20d8438c868d064201cc3df85fb074a0b7417587c104b2198c61c868315ce2702039c07306c2117416e894688bb1c6422e80e703d210fc3ee82530cc60fa457482ab055a07ec0f8812b119a270453140cd819a2b9a22ec9ef06c101ce167807305721f0a039c0e7087e1f741f483610e321a34190866305961efc129845d002612dc0398d670b7e14ea22ec71905961efc709843f0fba0fa41658a5f0f7d10fe169864b14ca0d8621f836105a61f72227c64b19ce0bb45a4443f8f8e1dcc1b087dd089e10fc3e089e512961abc71e443f8c960bac3a689f5065a339c0bd843e889f0d843ee82d11336252a217c70f049208ec0a64361885e2cdc1b085bd0fb50d8638c847b06c21a1a21ec463176d10be3ed838d0e310e5623d804714c6165c2da80d90a860d2c227436188c61f6a057c5bb01cd01e631889c90cc618c418486b70e5202bc5698c390c3e265c25b8078808f11ec344402f8c1e184430a86a70d56070c2eb802f0aea203402283950f7e0d8431a8813003e201c1858803008e2f0440a43618f7e207c16e86150c1e20642948c35102a115c0748361054a201a1b0c30b06c2200a1cac611038615d4406860f0d4e175c01780450ae2185430788190c7614a461a881508ba1132017c611038618c40178611038619bc5d186311026183c35586151b5a15d440688030d1a1dec4628815008f011422b80e906c100be4038c61102600bc3598047102a0e54530881900ea10765a580e6872b0e541c180450d66197400f87bf0922107c453860b07fe18fc355845705ba03a4080828110050e56359865d0cde0d445d18baf0d05011e409802f0d66197434688090ef610044628d8b06e6206426484d1152a308c2488cfb14522abc0168dd3069a0b041c58a3b186a190411788030df21c1c236402f8d661a343bd802f092212d425e8b4108fe20540238401083e0d2c1ca880d118a07cc40c439581f609de1fc8394805f00ec2318851103214a432e8809083a204c318829f0b2e16fc11489eb0a86039c271802f0696072435f871d01f6119440a880d0f7e28ec5e08276883b00ec23188511032197434683210ef6007c3df841d07f22034462881509ce119a20ec01f0f7e118c428881900761a3420e81990bda10bc3078b42885f197423186a709c608a42ff441d90421dec290852509ce03ec40a88c51019102e149880287bf18c425f888c83c7176c0f1858482330ee426983f3023214721ebc2cd11a10e8600c800f002e0d120a9c01f0fad053e3e9801f11a503c600d8978811f20243bd880705a203c41e3808f065a0c6c0a9814f12210c6e626823b05a232241028c6d0f4a0f7c36f408f8ef6)) (q (ReplayFast.packedGroup 6 0xa40d682cb05aa0afc43a804703f2216c3418305039a003425a82fd19b500361b382d9121200a4165887505aa011c0fc82bf10b606b434183050c62073400684c0839b0e8c2f983c4801b0d9c16c8909057e216c1658875005206b416a80470d0618c4147883f0c2a185c0fc810b157e120c16e8d49110a15d447580e90019006e0e68c890aae006c3a7436786ce284a268c05300750d9e193836710ea031c24fc935051e20fa1b3c89b0f72343c4dc8721039e0ccc1968227047a022452840f781ee0d9a1efc68d19fa0f7c1fb42478fba007c46e422d8f96007c45140a381461bda046c1cb03a614a4021824716221b4c39087650e2608b4195832d1952023464e422d8c8608b42ae43f780320fda22ac62f0b8612f44d1442d896a2cfa210c4050182108201cc0390aa110a64128831003e1f020a9c15311ad104631181e9002610421fbc017001e0fc21fac5f502750fc605287c8871714a41c5415382a621b21e4c3c9079a10b2073c3f701cd0b2616480e687cb366407343e1905a039a1ecca6301cd018e03180e687a7232407343959c66039a009c01301cd0e061ec80e686fb0fc4073436986d2039a0ffc1ff0ba10c1618280e6864b07fc192435f83fe0df2197c49f01cd0c0e64980e685fb1d6c07342a783fe26a2019c03301cd08d669080e6843f2ba4073421b90f2039a107c8cd01cd07e668e80e680bf07fc02f41f183e2039a0fbc5b301cd07be0ff85d2838307bc073419d83fe07e20b2c1ff03ed016602c80e68297171c073413b8436039a091c21f01cd033e2d780e6819b170407340478b7e039a01cc5c501cd005631f86bc801b11bc286400b82461f6c0068871051e20ec00589050072011c006c00d103a0c0c09187db003e236c006881d00162414169801509a2224c13a80cd0e9a241a066c21d09ee0592005c1230fb60334438828f1076033c0c3813b103a031c4c781170046002c31888db09461bb2005c13b103a13440668871051e048c3ed883b019e031c57082d501ce1d6c6858663053a224c3d8835f11b6002c2f786888277033402340cf89a203344388663002a2e1c0ce88e702720bf406782530c662f1c1fa85e0819f13440668871170e067447382fd02461f6c00a828f0b9a236c064881d02762b8408882d501d2039c710875b11f21784343859709da033c27083e5115904ee09187db09a200540668871051e20ec2e688db01922074120813b084e388447c83510295067609187db09a20334438828f1076173446d80c9170e198c07984011452044424883d3178e2b8440e40cd89a2198c33781230fb60054006801f030a207446d89650516094c41d80cd08f60f84473893714690336066800d103a048c3ed828b10761344129866f003e259446d83210cc6005429d821d09ee38840ce83f5070217bc7288d9305f10676268825302461f6c20688e7126e342a066c4d1001a2074129866f02461f6c00f896511b6198c61c86b919261a0c2f780cd01cd052e4568015026d048e0918e72802b00543ed8e73002a1f6c091c00d053621c200dc5a50aae19fa00ac8930f62006c482801511f2052c40e80c705b2085c09181eb13ca1d9c123859f0b3236c4322412389a2052c40e800d10e2006c48282d918b2241c1ed82350245052e00d8905052a21c40c282d3065a007c46d863905ba2414268828b10760bac483866902ca2ba422a4123818e2b8200ac123002a061402341238036241440e82d9001a21c4063828f15c1005600a8047852a21c200ac63709a2007c46d8455003e236c00d890505a6042c26888930f620ccc19682dd008e18640918907002a2ba40b2412385a631b454889e505de12c42cb878f00f326ac073404785ba007c46d84d1120a011c48382eb0605011e129810b0cd200540e08164803713443318047120e0e5403c800d003e061440e88db033a048c34f814b1ca2083c29e8533081e10a400d420f808e13441ca8079001a207400f88db030a241c09182dd029639440d7850901020a2c41d88930f6223e419682cf01ce1ebc2cb89aa829713440068a5f1039048e02384d1072a01e400f88db001a2074129812305f217bc0a582a68247011c268839500f2241c006881d09ae0a2c41d8253003e236c0c281230c7e239c0798df90221048e33182ab041e048c4f3840d1732154c6ec419d89a2198c61c86830a220cbc2f74079920e1344331887116fa06746498078872b241c30b860f0c62236c00f887116fa0c2429a404789a2224c3d880470c6218cc31788db103a23e41e180c910e20a3c41d850704822d5410b8b8701ce0c14432833703230b7415b80b2808f1a34268866309ba0c84006801f030a207446d828b10760bac288853b008e147416780e7175614a40c888e708b20e5228ec4dd001a20740c2828b0e1220ea288c4d10cc6324c70c80e689bb1344331829d11261ec4438828f052a20ec40e84dd0a0e015c46d82d50016039c29c868889bb1344147883b170e137461c84b5142e2cd4276419d90e206744e4450780020d7a26ec6830d0e197c2f044d189a2215c28387db052a1372283c29b09a11376491881c89a321c4268818d10ae0ae44a7800d17011346438800d103a215c268890705322d9c3ed44d189ae2414006881d0f620a2c26844d7801a207432e8b950d72236c00f82990fb5) (ReplayFast.packedGroup 6 0x26426384e71a0e09dc5678d8b00750266276805f0cba01241cd8b3f08c6070c02d812d0c8218fc5ad84f7013215d4567409988c6217c7138b4101da15c404c412d8cba118c276805f167e0fdc00a86a70bda06642fc817480b7012400a865d08c6016a02fc049002a197423184e3096a016e28f80970dca2232024c01509da197423185bd00b610f459f84e30091016e01d805f008e16f42db8597002a13b409681cf0aea016c00c800f002e2b3c0fd8a250f35016e32e846309c612040f28a2500b504b601d859713d6017e2de85b7002a13b432e84631af6138c25a80498a3e025c23386b4802b13b432e8463002a139c27184bb176e01242de804714de341c1fb846908ca2b3c42580990075012600a84bb08c61a1a00ac4ed0cba118c0e1804907e60fec1fc8513176e017c00a846100b601c423386a70bae17dc2f6888d00fe18540b6848f1a0e10fc6bd40998a7235ea038c65d0d561ab430785f71345017e32082f6802b118c32e80490a26146403885d7002a017a038c4630cba01242898bb703860fe402283f309da01c44368b3f10c214a461a850b10d101c632e8463038601241fc80450a260fcc27683f70a160124231865d0a26146402fc3970bfa0e6a024c4ed0cba118c024854d0d561ab430e85d70bda04b402f807f00e214540cc816314e6123c1fb40718cba118c0e184ed0a4206dc25e84f707ee11a402d8c350ae214a46bd405f8cba012423186ab0d5a04b432084ed00e214840db84bd08f6003c42f8b5b1c4e02645a0805f01d901c632e804908c61aac356860f0a2a01c2096c60f08c613b421e80718bea268a024c65d08c613b40b38071087a14840bb819f00921ae44334049866a197423181c3085a21b4294885d01020b7420b80c9025a0c4c2148111022e03cc23b88690bae117c2ae886104f601243cc412d882e0cd432e8463038613b421e806f1272210449188070c66268c5378aa108be104c022812d040501c60b380710cba118c0e184ed0442007c082846908c2067c02d8521036e12f427b819d127219041c585711af5067600b80190cba0c4c5ad8e271682094c164819d1c0908860b384ed08c60884232819f04021482110c4ed08c608841ef82010d0d088632e84630b6e011c167822106261ae43f58813106203f40a942218cba08820b3c65d08c614240b382218d7214d20b3c5090cba118c0e184ed082e154400f810508d2118402d8167092212d425e84f7166600640078017153e0ae41a487710c6606ec6bd8a1706dd059e32e84630386154400f810508d2016c18c850905ba13b43468bb70a4205dc35a81670d4629cc2ff822108ee011c16784010a7220dc3d4885304920f8c07b8329047635ec3628471119d154618c850905ba197423181c309da21044128249085a21b421e85210d6a18fc35185ff10d2165c51e810508d22894430443d896a12f459f442d89da1974231843d08aa10b2276c65d08c6179c2d684ed0a6d14fe11688608a730d4402645358446219a276c5ad0bce118c2ff84e90b5a1974231850507f6223403f86130c1e31f223bc4630cba00542ba88a509da138c231865d002a11dc68385bd07d111de231865d09d216b429a888d0c26183c2ca86a9046611da29ac5ad08c614142ff44ed88c6197400a81c30d4e183c29a84ed09ed14d632e8bb70de2223227bc4b5097a341a276c65d08c616b429b447988c616f42ff442f9006023c40f42ad8d66002a125c3eb04950a0e2d08677092212c4141817700ee02e429482ac878b31b464485a1078a11e433984b103a218043e68542880707d4174833318da1b0c3c7436b85be10ba18dc36b118507d616983c7065a05ec18d406990aa003201ac53d001a105c1e1803510c214f420b83c3131500d61a8853d082e0f0c3c3885d039e01a46888035143a151c2cd85a301ae026c300852d080611cc49e86951a621fea031c5251a2a05d2006c063001906b62ba800a80c7002c031890909da284a031c53500c62e5c005851111fa06b427b81f5104224ec7138047111d018e506806311be07d44108c090a6b0a6c43a4533857e28fa031c1f5104214e416a8533121214d431884f703ea208443a85fb1276018a29cc533121218c427b81f5104209044a885390bf6018a29cc533121214d63188a2700c514ce0fa88210af6283228ec03b001514462b8800a89ef0034149883e89db07d42bd8820801b1f7c006800a89bb1f744748e6110b1135e04282951009127e249841190ca0cda14fcb87053d103e1ed8ab6878b0b4454c42ad8a8a150c0e881c9191d083e207841082571e4450241278c7e18b202cc26105560ab40f6812b024e01fc10780590245060e0c1844687372e5414f437f8c72297c1c080a581be036c07080a51c250d9e206837e839b18cc61c418382ba04f20bfc5a907361d7a086c617162d03b602386330d06197c33081ad083a0a541f280d8801b00340c3800d01da061443a40ed801a05dc09980ed121207d4410828f107e090416c800d05ba0a04086849e81e3149429084e108d503b60068185030e25b40d680ed11be03240fa882102fe23f40788bb705aa2a320bfc0ed11be07d4410800d030a21d40c1818702ee226c1478133107e0b741208b5502fd03b60068187030a25b40d686b8817303b405c8110801b231c1b382d91212)))) (q (q (q (ReplayFast.packedGroup 6 0x19e557841f102a0ffc093406585a6001c2508bcd17de22c433a8c6f0bba2a5c4e5864d077a06043798727032a0394032806714120c02072c4a1179a03920cac007094219d43268bcd18de177454b83bd0dbe06043bd819510063074173874b0efa2fb41024195800e007c2a441818942007c33a8c6f0bba2a5c302864d06760ef4196832b0de606040ca877305262f2a0cac01f01ca06520c0ca0904fe08940c040cb855a0032046cce90a8101661e9800a800f144400340338056071c17380bf0871001e005803b0016235c0038033001a21fc3ce805900ea017446e86b30352079202ec2d107890166005800711ae00cc00680090a06237461781e4800f235c00387d100160a4c4188299102621fc3ce8243109a00cc00684f9059623740cb80090d66011c1e982dd0d0e183c0918ae5079e1302003c8d7006600343ce805911ba197400580090d66011c0c981e504460e5430780070d0e020424884fd098e14dc35581c30bae0b7418985290aba0cc441881db042a1e2202cc00b11ae02340f28033001a304c28140338066144446b84db011a0c84019866f0d1a079427a8198806723740d280330a22136a019c8dd033a2134331868d10fe1e74190810b03fa204c0f289650a7606dc1458a5f008e2d5c3448123027600cc1e7805d03da032c037831f00b106de43f879d03fa204c4438e1a834b0024005419d85720b940ce894906420a7429a868d033a1c0429d419d86420a7429a89d111b90666409800b03ca140c0068199053201ca0ccc00b1026002446e81e50a0621bc006416f8a060032095c6f50b4e193c3ae8675127a11d45e8408d859a30bc046878b0bca04ac0c2816d98920ccc08b8151044e058e044878882570cec1328ca0811b17941668327059a181433989cb048a31546178d0f03a609945b08d1903ae11cc046800d089e29ec0958736811b0b3419082630992090462a868d011a00ea098c4e70019043e50b8682821b192c24983fb03461f5423f82dd0a421a5c24885d715ee165c41c410182de0fb2078ca1719da2412071c009115d018e270810f091d00d60f68410802314c46e84009820200443308463096a00d40b1857501e211ac00480e301661a1c342810d091a17f428d400982c615d408080f108d600d4004846300de0fec0d1806281c703c40b18009001a040408285750022198423184b5006a2f1c0fc885108e2028407140f181e217f40cc40f188c615d400884b502c60404078817708261984270810500762f1c096811101d20e4c3078684825b0324063881282030a6c01a40e390121dec40c81e5100a2054406865708020d4421180d3018222643708de91186166c36f403588c6004433086b90202118c00884b510a20024006816d01c600d426d83c3102620c41758c488203118c00884b510a2002400681010262058c09684db02162a82096c009001a118c00884b510a2058c071810102da201c43388690aea04b20b1c0110cc20e3203dc80d00f62062098c4630022198435c8463002212d420e813102da00240068463002212d4428819902c6219c431881282c7165c0b180e28333118c00884b50d0d058e1e18071100d04c6008810102da002423184b50aea0034428848101c6136c403886710d204b664d8860806b201c43380350839040600884e10826191c096810502021184228412d8216004425a84e10cc2104c2478463025a147c0b18096825b00242318011096a21440cc863102da107409682cf05aa201a096c45f001a038c098812d078627644304199802212d433084630d09025e28f8097034904c6098880682db118c00884b50cc22f1a0b3c465076100462b88010802b1e1c42e85291326150c0e888bc802315d4004800d002a118c00880d90fe21f3a008c009001a118c1d185ad0cbe0acc071812d078621840b38011100d059e1a8846301aa1a1c2488426825b219c3f588130f3a21fc0fe84da81c721b41e188d6802b005423185ad0d0e07cc32f829f002200ec147829b020a038c19b812d102620c443f88d7199209040508c19032104b623185ad0d0e038c19b865f00220a6c082803b0aea011434186150c1e12440f980c91452109c09685ff0b220fd402d881906a22032096c3fb0a0a144c059844d01422052071c8650a2e17a205ac52b0b36151202fc0c916ed005600a80b500bd026617a8249071e079c19f405f802a0a6c08284630aea2b3c3438571092211ec1008d7b0093032450c4015807616f45a380470b2e27ac0e7805e8013118c32e84ed0012165c0238049178e00542718b47045201c60e782d518b90056024801508c6153c36580708093002402385bd002a13b40248335096a11ec100849100b6017e14a8b4080b7032416a8a3e80930a6c00a4009802a0a6c00a865d0736118c19a805b15be219400485750091002619a805b08c6005456f8865036e002427684bd168215c46bd8923081e021202dc65d002a13b423183f307f60fe418383af0a9a016c28284b509ee36b45678bc116b5016e00a83fb060e1974231888d00e2183c274863c8093153c29284e708d5005632e8463002a01241cd805f097a11541f980e300b611e456f84e70bae01b40cc857502a614fc294868d01321e1c43388c510d1026661a814e80bf017c32e8049073600542768019001e005c42f8343068a) (ReplayFast.packedGroup 6 0x2be31c80af14bd04060c98331059e058207ac25504e5037e48c8e1b11aa08e4177810081bb116c0ce837b06110306023830a815f087c0524083810634f41758331053202ba041ccad0532001c47d89cd010602be0c287dc810722bc44b87b50c720cb414c8d3d0fba07cc48280af0076030452f885909ba2ef46a08bdf015a1e242ac8082818302dc0528117022206bc21d40af840e08ec106854b0a8a2be41aa852d057a0a02038c5a306f1010600c81750bfe120c183822480430b3c4f5832d066607240e882ed05de08ec10483d1028e052404f893c803315d400483cd003200b45dd858d0b12162c07888fb046a005c2cb84910672008414a8071103d00860048873059e002445785770f6a00ec022852913d602ec2a181c906960d3c0208d4d11d2008440f40418a5200f43a083e3186a1a4c19540218c72116420684330726037c05281c30389006600b85970922002425981630032124c1a44019805a006400b84b302c6120c0048873004206843b0402d802e165c06e4021802e165c2488af70966005c2cb849100120ce4057836f10e60a5407a40198966005c2cb8491001215d400c837715ee0a5419c87dd103e016c057401995ee237200bc57502de0f3402085ab0bea00b46928019002e0d1c0838d0701820082083c017074204c4101844d08ae118417b817106ae09dc08340c1808216ac1e6802d159e00245dd822f0bea02bc0b7840103ba0f8c16882c5098e2cfc0f78bf0805b08bc2fa8041015e05bc2cb8491001211c4241848700d20d0c0c18bb90f6a225c457883d11d228a42008aaf06e600b406083e3069a0b0454a8c3502ba1c1c236813c845f0104004822f01e212cc46e422f808208bc05740f581e2207c16a8394808317d41e68041068a03d446b88a9001212442cb833911161ea40b785970922060c4718a2908022abc016834d0076362c1b984c7088e374c17b834305ba20dc383827f03b224f433f86708083002407a83cd098a002407a804102de0f3419a85f5030622944518491145202dc200859706722b3c241806906060d0c57985290c1e20ac406872b14be211a19ac215041e2b3a020c0090922165c07a833902de165c2488dfd07360d441a781e50f3a05441cb8545039e072c1f084710906121c19a82d9106219dc578864d00810e5e2cb8491072d0e6e2cb849117ea150c0f283978c020b6433b4339915e23ec46e835117e9060e0988203060503d625983cd0b2e124407a80cf046a35ec1d0800f0032005c56781b906721dbc1cb86770c02180c326864f0a86060c01d439785b20b4c5a08295167d03d60048597092203d45dc88fa83df09ec17b40f580120f340f7857701ea08be16d81dd892234220c1c373069e060c1f140f58b2e00243da8897115e00ec0228529037223a467b8373186a27ac0d8822f0bc607443b28715127a077420480f4837304c410181b88633080418c4395892212cc53588dc87270944541438d8fba23ec45780c917c1058e0038163059e02ba1c5cd7f06010dde1c2801f06910dbe167816286c30ab414f807e868705bc1a1435787ee2cfa1a4caf710e50d1610a820f1af50d0e1008302866b080413b830082e720ac4018831106e27643e0416b82e605aa184c36706120ea2197c631186508a63188b43097e12dc5d482290d0501562d184a700aa0d3c1e043278c621b0462e85971b2a3082191c321063f002426442b190e20024439424d90d2218410cc24d18ed07ee2068459040604c40fd850c812b0ac42468521012a086218cc22305f50c5e20683c907710c56229830982e60c2206bc26f04d2035c12287a28627033c2ff430f84ca0bea186c5d7087e01b2185c68d0a750c2634684f0860f1a34279400d8d620032181c6a700190c06355800c85f71aa400642f78d5a003216bc4e900190b361ed800c85930c8c00642b9862a0032159c31700190ab6187800c853f0c34006429d89d6003213dc309001909de185800c84cb17b400642438bce0032036c06d00190896352800c84470c4c00642218d76003210ec6b30019085e10e800c842b199c006420f8cca0032101c63f00190806320800c83fb19a400641fb88b61b520fbc65d0019006e16b801a83bf0eac0ef411988ca046205dc529017507ce17d8dfe80af039402b40e78c62039a01ec23b0079079e19d87cc83c714bc0f141c78cc60d820e1c61f0ad106de3258696833b18e424541998c620c0a092c6390249040e3188102807318bc01c401384be004a0cac62f06ed063e31c85d481e314f4078418184a6083a0b6c63305f1001e1e1800682c722c40034151800e219a0a5c2d30cf104961cf8b0c80cf007c003810b00ce360a072c12501c9049e49e85408237138c00640e581ca046c3d48185018e0b2c0b6411b81ca222c3d48127030a031c1658333189209ac0c7823b0472090408d412781ca222c3d481fc81cb06141658333030a031c6248227042e045c0a88b6102c5019e0a581f707ed019631884bf07b1010606880bf0f4500fe01f804114b61dfa017c02f1812001a017c00700ca207c20c877b1012007c251818d12aa14042638dc709b6206400680e51232386c18d823b04720b740af800b0c421acc3a1802f0d56186c1f6861f06ae019a072c007003e371c26d800d12aa131c032881f0832002c359802f065d)) (q (ReplayFast.packedGroup 6 0x196c65e400f85e20bcc638811e801b0c8400e825304a200dc248803900ce00341af800f01f61b62007c32106be0c92006c067007200dc0c28321003e054400e810b04aa095c1f8849104a6189430f86290cde11ec25f84b70106003c1678089017216540b28233165a003205cc24300150226312861f0cfa161c6bf82fa80cf00dc085801d04aa095c1f88321003e0544314836d112a019c25b8b9880cf0074085825504ae0fc43148321003e05441b68895007200dc128825300ce12cc00c816d01e1019e12a825701720fc201cc321003e054400e810b04aa095c1f8803704a2094c314808906da019c01c84b3182621641ce883c8113042c00e825504ae0fc401b8321003e05443128617011219bc25f84b70106003c12780cb0d05022600e808904a2094c1698194811300dc0c28321003e054400e810b04aa095c1f8849104a2094c312861f047e1b6416e8ded0666089c5e580fb0cea193c60f86510e6a214c4218089096612e442b800f02de090c17d40fb901e216205cc2550c5618a41b68895024a130c1d6857103fd00de0d08175003a0954190801f02a20294085825707e234e41288135003a0944190801f02a2042c12a825707e218ac30b80370172094c0528d3911120d940ba81a101f637d41a5819d038635a4041883d02de0b7c4a441c3830a0cb416f883d124e165c091419d84a60d4c0ce40fb8642148c22c80fb01be20f209ac13511f5068605c8321003e0544085801d04aa095c1f880a51a7219bc04180ca82eb02e400e82550642007c0a880a50216095c1f88d3904a605d40d08083043a21620d0c321003e0544085801d04aa095c1f88253014a34e44298889069635a40d04175803a094c42b40b9803a094412980b902ea065642c8a37107905d60ba8195034300741298321003e0544085825504ae0fc40528d3910a622241b28df50696215c0cec1230b2e1b5a09ac135106d065632882bb003a05d412b82550642007c0a880a51112042c1f88d3906ca37d469d812282eb02e400e825306420d7c085825504ae0fc400f8151014a22241a5862b0c2e00dc69c8251047e05d442c883d05be0cb451e819308b223a20bac32106be05d46b487a906d620da0bacc6310a505b642b80fb826a20ea05cc6170c4a1a1200ec3210992039405c8805003a03ec5b3821c81f700740728321003e08a40a840b986421324072825910060074312861f0c2e00240c9816d05ba0bac10e830105f6131c4a284fc803b039440f80b91386007205cc0b9100a03ec12d880281f71dec0a640b984c2097c3b8401d81ca007440f82a504b2200c17580b905ce1cd4190842f05ba1dec312861f030a1324199816f05f60c0413282d700fe02043c440b981ca304c40f408998aa348c37986f90ea2375c0448c7309bd0076072881f100a299c190801f02a218ac30b80e5103e20143288675092200dc49383bf0b2e0a9417282e105ba00743bd88090c4a187c31480fb08b2203440a8185105202e4264844102de360c17d881900da0d0461a417180da0bea0b6c6d90cde03940b682610ee208fc51e88150642007c0a886250c2e18a40b8802106da05d438e8195061630e20bac321003e054425b82cf00cd05c6072816d04c21dc400e823f147a205414080e910120c8400f81510c4a18a40fd8171092212fc25b8de3001e0b3c3cc82c903e2093c2ca41718c2e30e410e835882db0c8400f815101ca08fc12a825f100a28f440a839d047e0a0407481fb08b2195c547869882b321a4072881481bf137442c82df10e503660f682aa80cb0a6c3ee4021810600843da8897103e0b2c07287dd11a2009e149883c8043020c0038021004e20640ac880d00121dec404818d136e05b406f80090642198c0608065092212dc46584fd0a0203641f3857706fa2cf43ca852919520cc20b6c80d0012058e03a803a82b30c8426440ef88b20c5a013c321064603bc264802710a60c840728385000e18c41e98e1b05d60562077c3210992058c1908007005201cc0e782cb074e03ba0b1c323031a1e5c04240ef8c621a0c343832f0cbe12fc06c40738c62058a010c08306420c7c003808301de01cc07288190042037e6ce8804804303943bd880903260e0c20b83210cc6037c01080650182124425b8501061203644db85290aee0f542a180bb027b0ecc0f34021832618c4190813d092212fc25b8501061203644db89191c3600842bb80910b461e5209ec45b14ae310c05b834b022203a4108836681bf03943bd81930642205426786fd09fe0ed424880df018318c417c80c102c503be04180ef027a0a4c003816d10060bac190818d0cc60cb416780650992011c6b384b705fa03620b6c18d02e20a4c3bf816c82e30b2c384416d864218c420b813703520f4c2644161859623420acc293106d04f604188190596222c3d4829311a220da077c2931bda042c7148946810704f4041816102ba002c004818d173e0cb41988783051638a4411815901de07cc3c4416182c2002a0b1c66300ca3654197824f01b105860418663000e04f40ae8639008e05b425b8013014a297a0aece1b034904f617582dd035a020c003863904c60a2c4158ded106e1dfc41384cd0cc6094c6728185023a02bc1678333001608ec00489b7027a08244358272827b0bbc176867b015202d42a5834f0f29) (ReplayFast.packedGroup 6 0x1f0c0fe801b03060c0404085d700da0b74294855d03b60b4c196817b0911065e165819680e3004407c80d7033e05842308131001615d4083814f04ca01b403f804500e1067e06b8161052611840988151001615d40a7801b05a612bc6b0816590561e4c0a68846829f067c42240d782a2007c0b28773029e002c01d88c50341030e00f87730f8e1efc16580c3093212ac71d89d718aa035c0e587a2836f002c0d0c575045905960a8829302ca23a40058575115e04140dd803a82cb0a6416984af00163584630800b059600fc71d8c5517e605942cf8575007606dc462882b10ee06820dbc83311060686322826682cb38ec6fe8c5d0cf219cc4dc84ab0cfd03e60d280f902ca0676145880682cb0594439819585b632dc00840f982c206540ce88250f8a004443880970aea21a40798861061a03e417b82dd04310676149882502ca004459a8974803704c410181fd0306006c180419582a20ac40b2885d0f0e0044257831b132905960b282b082eb046c180416582d6034c00882990f8a21c40b780970516209454e8869061a03cc0ba824902ca28f20bac383108207f40f4858f0f1a087c16e824c82d700440b3c78710ba0ad4403416585ba0bdc07ccbd50075034e0a8801110e22a74015c4af06a200ac3e280c9084d00ae2578351155e21743c3810b092a00ac20f842704e210842cc859f0c16034c20d81d70de606c407c416182de002a015c35117ea2f64255802a827f19441698069065a19cc171859918da1be2095c5830bc501a62588aa8806707f410b806906fa00cc5a084b902cd041e07f81830c46085411a83e9020d043e2ff8017046a046c28d410586a2286c09f8aae812f04c40fd840d08b21b3407f8357042a12cc0b5809681ff083c121818281e30b1c420409b820a1f72015c35117c2152c2a18be7005614b404d86d10e160752046c1fd0631016e10a8068803708dc159807e8023006c008805b11f603c440c8c5902e9006e078881910da00443d4888b00b623ec00d80fe806707f415c830e8037063425482d918de328c33a8a870a02181432680d107ce09a400d812b0cf10046008810f0066004641b805b11f603c440c80111a5e1f5a008c83700220a6c0b0401180220234087c28f10d90236008803381e2206407282930fad004641b801101e2206402d88fb05b224d443680f11032031c0ba401197a603c440c888b0f5200440468032802323e42ba888b0f52016c47d88f9029a214c0fe80f110320b64454810f02ca080c10b88e306e6099c49a8ca300560044367416586020bec26381310bae01b420388e282c303c440c888b0f520584436410f81e22064165888b0f520b740cb405b81e220640ca805b10da03c40b2802f0cde00840fb8631065e043a046c2cb032e24d413382e9017e0344046403385960ccc0cb89350066099a0cac02911f1016e02d86c111f1016e0ca88d700b60cbc50b4195832a0a3c41b419585361f5c07888191c6203c402d881905aa2eaa0bec1d9037d05b613d82fa80b7016c318816c80b7059402d83ad07461304343416d80b6197c341405b80b6235c0b68d7b097e1a1a02dc16d1af603c440c8165094623e414d87d700b60f940fc416d82fa05b20c7c661180d05f6147883702ca03c440c888b0f520cbc46b850702eb0a6c3eb416d81e220640b2866119fa235c06a84a30d0e1a0c241860f060209ec299885282cb002447c404180821492078c0f1052a21b2016c521005a17fa09ac3370a1e17fa06cc25301b1047e25782cf0cea100c1e3864f0c9a06240bd8b070df103fe4b488a881e30c8407f816511c60a643eb8185026a047c07882cf11161ea447c828b106e2844429816d080623ea0b6c21d0399059614c87d7026a047c31c816502620a7460988fb03ee23e450b821d0d01059609a820305321f5c0c2811f0c7203c4167816509a6304c47d81f711f208741c54165826a080c20682990fae06140068639016e02940b2845908b6304c47d81f70c5a0c440228a4f08ad0596101840d030a293c2284135826a0a643eb4135804203c4167888b0f52351454884b1093a0a94177878e823f0a6408f84b3097235ec23d88fb092203c4167888b0f521f5c0c28135068a19d4201865111f22f4c41b885304860c6209ac11f08f623ec0788491059e2a4208fc63905321f5c60988fb004207dc25b84bf1af623e410e8d2a81e303c4337811f10a60a2c09a411f81e20b4c08f8bff05161f5c41b8185065a054e16e82eb00a904960c086750ce612442cb8079031d047e19080ff8532054a06cc1fd05720362078c8fb004223e4065c21d01d902e6165888108860caa057c80d06e628cc565408990061efc0798448810f0b741b0827b04ee0fec40288030a421494124813108ca205451e87be81070224005881f0ef620240d6880d06e606dc34c85d90bbe15c440c85290106021c7058972811326d40d2408389b2135456682050b3e05f417f407188c20b5c07f406793d601c44b840398a7a008416e807500721f7412380e5103e015414580fa80ab07f405740398a5208c41c1804500ea14f444b87b5007233dc1b98293107a0ba413e8e450532111c40f840904ce26e41e8873d07d6377201cc02111d2080c3da8293107a0ba47228299005e2ab4263818d0666375c3c4403787ce015200ec7a30512))) (q (q (ReplayFast.packedGroup 6 0x14a40c6802f0c6206643408e7d1b561244196833300860abc1138bed0f11008e31889f71112320c21a401f801a000c008800b0196201c01187c5003e209410080a10712096411180e9050d007e0018011003e0032011c495003f2df400580470196201c0fb8275003e05443188199031e1a0425f89b3048615d42ff83fd00de24e417d82f7040613ba00fc0d5194a25da00dc04b0df1005e1ad81d312e1003600180110036008c072801f02a200b440f8d3d01ca207c31c87b503260034038897d10b20cb419881fd06fe060452f8017016e32a40d58100805b006c0118c130005008e00d80030022008c3ee802d004e002c3ee803b073a216401c8bff103d00e600588970f6a065c01c8e78805b008c3ee801b00060a6401740238036000c008800b005a21ec005802d0046167c2cc805b00ba102c2ba828d10550176169818d0666383411384a9183a31bc5f6815480b70b4c0c683331c1a089c0058c6f00b61b7c15a872500c208f202dc57510ed014e0f38542805b008c2cc859f09520634169873d1c1a243467d8c6f044e057c0aa40238952052a00dc003002221cc029805b00ba18e420b885d0952061c5338c5307962dd442081e90b1e297c3c680b7070201e408b859700da006c011802c80db06cc1f5838707210176029887318b2201a02dc00302a2061c0648b6480ab03d4667827280a71f1414c816710e501363188683065e29ba020c21702e100b6696850116ea04f462d401b9a5a31442a58545094a14ac3dd8378802f149c29482170c59000e0d28003051e005c41e8003052a0a6c40f87dd018e15bc0018017052a0a6c3ee802d103e006c050402d802e000c14d87dd052a207c13d80a0802f000c14780110006002c01d8017059a0a5414d804102662194132802c8083000c14d8295059a0104432826505ee04d408d80cf019a2d046be8d2f16b5010600182cd066d00f61868814805b0bdc2d089eb039e1efc401877b05b60b342638131102a03cc4ee8089088a07941b986030506203200dc1fd059a00d419b82ab0336187c0ba803c802f004400182cd06c2068c00b801b0b420b6c00583fb19de148200dc01700060d840d1829f04ee09ec166800b07f600b42908243003215d416e8011052a0a6c26b83e50ca20b1c09d81e102520a84259824902e5005e0018277026208941b081a3055a09ec00882cd052a0a6c00d84d7058e002c1fd85750bfe01042358017010e2bb465f401b85360a5413b822506c2068c3e087bf0016189c00d403d859a07f401a82ab05520984097401b859a0cdc1b083fb074a0c4c016811b1af9000e0d280f90006039401e801b1a7a207a00dc0030216006c00880f9007a0154005816f012e013420b805307060174145882680a716840c282d30666158c11c823b054a2e6c33982a30c06057c0ad803b088a014c452405582160134005816f012e15d4145818505a6016c6bf805480b706141698333054a089c5cd8827106620ac411813f009602441b8404d830a0b4c072810b10060a941998227001605bc04b8575102a002c404880d061a1b1c0468805088201b201ec0f90006042c008801b00b601341678185001605bc04b857511d203cc005816f021622bc18680df03fa00f419482dd05f60bdc5ea8216807b00f401d404d81f2000c02d801b035a0132038c27502a603ea026c10b01ca207c457800b02de025c474804d01bd016e07c80030022006c20b805b0b4201c41c18dfd00b901c6005818505a20ccc11c823b054a1cd45cd8c890ce60b7420181bd0c92180443b842500db30d401d405b835a042c1698185054a1cd41998b9b05ce0b7c02d8153108e002c3c4816f012e012c580405b830a2e6c072810b101a002c3c4816f012e012c63988148007004400187dd00b61f041f78e3c80b7000c3ee801101f2016c16885a10ee61f1c33c80690ce6100c0fa849d0c9a06240bd887c80b703e400187dd0ee6006c02d87bf0c720b4c005814d02de1f0c02a815303fa094c52f80d905660cb4052807f02ee070400984b30129016e00187dd00671dcc3e38005856a0042001c2990066102c0138011001615d401d852900860ad419e8003000a0cec20a8876806703e413a801101ae006c23280f9002200cc40f800b02de15d402d81b9020e0114036405b915e1ed444b800b04820b2c13a88e9061a329c0e581d304d602dc05f86e10ed6016c42c80fb145a00ec29481db186a178c095865880b705bc0fe805b05720acc03f83fb021d016e0b782fb05ee183c30e84310a0a043a019c16101f20b4c008801b00b620243bd800b029a15d4402880d006601a429480450372205451d8c5518da30d40ed88ba80b703e400d84650022002c2ba8071026206e407f86cd008a016c1d04071801601c401d824104ea00fc07b82b5067a0cec43b8b6d0732276c05c407191061e84058404d86fe054c552401b834a03e400d801102a201c400f809b010206da00dc07102a203e4008801b05260a6407e401b809a0a4c230813101f20044040800b02de053c00d857502c9013600880f90186379c4748351009a147207ec83d01af10bc15380fc818703e40088293001615d4040882b0f2621dc08f408186a235a2038c0f902a2007c00880d700e2026c040828b018502060a8801f01361dcc3e3813104061f04005814d02de) (ReplayFast.packedGroup 6 0xa5467f87be803b009c0d6801d0f9500ae6a88002804f0a6c00ac0250006002c0088007001a00ac00a40258016000c006802511ba054402381f906d21b0401d829b0aea0114237802d004e234c000828f1061009e2428026805b18546184027862a1132012c003000e00940058011005a25d4013802f19fe1f72017c01106a200340fc86c1092203b421380c90f7d00b60058975004e39e400686c101da3182013c003003a0e12012c01114420094001800700162a741478e80804b002c0088a21004a11f40018275007e141c43d40258536005600180071539003e13c80ad10d10036008800d0b42000c16d89e4801b003c001802105620a54006400f8016003c00a40238fd61b0446e4015801a0a540068003004200541458824802b000c010887310ba008c0a8802d001a2594008800110d2103400a813900ee218401b80251082094c331844b0ad6044a012c2c3004d00560018011000221a43c3885d02a214a400a802510c220d401b802f14be2102017c2c301310096206845b050a015200ac003030e00444db878710ba054405b80db01c2044408b878d01d606bc00a80250da615d4430876d0096166c32981e30ea900b6006800300420eea013c96104920e3c5ef84cb04562cba011c01d0006105c00383bb0019007606481871a6d00360018011001a007440e80091142207a00ec01100060b544cd801d001a026c0358010803b0654006800300420a6c158400d801a003e03e8002801b00340078803000600841478806801f004400680030042201c40e881f007600743df8187136e14a436088090ef6009c4f580b5001e008c2cb85a3102620d43188d951cfa0bd4124833e804f000c008800d0042201c40e881f003a1efc36081d10082061c25180c90dd9008e008803b101227ac05a800f00ce168c3dd401d801a000c08580210d3500360ca800300420b5400881cf0e46002c00e801f004601ac18e800c80471ed444b80570fb9007e42e878700ae0e1200ec00b003a0b543918011039e254418e8241052220f41938830803b000c01082d50022073c42e8787004600dc651826904de0f7405a8605048a034421b86d30996125c0ef400f802200ec6888c60801b0c9c3e84003803a009c40e800d0442003c00184a9004e007c0088575101a35c46298805098e07f413d830105ee080c01e4027803e003c62c8002803f003c006801105360fbc3df40178ee60ad2007c01d002e007c40f800f001a000c01680a103fa09ec01380c702160cdc147883d1a16002c4748203060205a414e81a7046a024c091402d801a005c032801f801e003451381f70c620cbc21540178006004400b88dd103e03544bb83511bcd005e017800f001a07dc513801710261f44005804703f21a0c30b80a104f60aac0918abf079e086a00bc00d051e000c007800d0022147425181f7144e14a40218bcd0842005c3df8803025a061c590811719fe2d640bc897716d62054012860b005a080c00f86d305f6076457e4017894610845e68529008607dc5138cc91b4e28fc5208a21002e0afc0e586d31cfa1cc4005837506d228cc2eb816c805f0a6c00640278442241200fc2dd056e0d82007c00f0a39007614a800c801f003414a801f00060044007802f124201ac3ee400f801600341478003003e004400680270f7e061c5138803003a165c007880504f6071c1148687023a079409684910286084c581400f8b46165c0c3880903ee289c5de80391026040c2ba880d0062003c0e4817c8073061c2518cff122e03244bb805f022e0d6c054802c803b0044001800d003e009c40187bf030e20243bd8a2713d607240e8822903ca04b42518cff122e10845b5811702f21b4c016400f8c62092416188090ef6063c3408b41092215dc0a28289003a051c028800e804f01ac05e8b350f81007e00f82970019007e00680030022007c013802f805e207a013c28f166a00bc41e401f801a289c00881ad0006002c00f80270ef6202401c80418452204a013c011000600340d6801f14422cd40fb8a27051e20c431880270b2e1a0a013cd4d0021007e4068b35004d0036001801f0022003401788730016007c0fb821d008201340a84041803e06b4430885d0f0e003400180110073128c18d402f8b420b6c2b3402d8dce1d4402784df011613ea011c7230e35007e0d68003001a0044005802d003e058c4578c130f95007e005802d035a000c008801f001a0b3c0c681f70c66087428e807500461e4c11687cb06660cb42cb841704161a0403384910e5e2932011c075045a105c011402d8532007a011c2cf031a14a44f58333065a07441048239047600b424884a70086150c340835d069616f42d6872d0046188405b8157028100b629482cf031a0cb44f581c903a208240a38149008637f40ab809f024d007e00680030022002c017801f005a1f74072881e805f002c10e81f7000600bc20b8011001a0b3c0c6803900a635fc02040538016000c00682cf031a15d403d4039843a07dc0ae8ac505ba18240208043035100b616885a1005e105c0168383007214a437186730cf20744327864d094a014a02dc7c101ca200a01cc137005b00b4168845d01ca064c268880c805b189c0474027852620aa00fc01f185e009c49d801f852610ba006c003002200340fb801f0016032c023821d0076)) (q (ReplayFast.packedGroup 5 0x147457b85990b3e006400e82950f7d007600880030a52001c02184a90c96061c280890d136e092c17f8711086e1cbc0038187002214a4004800d000609743d383790abe022c2a381b1022e03140ea401b800e000c06e866d0611006614a8802802b029c0518110801f009c0034009882e0054003c019001e002446e887f0f3a004400382b51025002600780190012236a003c295000d00660038295003600640058575095e000c0088b090f7e01244064019835a006c04d80c90022007450c8018803b006c04d80c9000e000c008800d093612b4005801d0032002424989d906a21ed444b838d169a0afc0828423051e165c0e981cb027602143018405107a1e8c49e803502f227843a982dd17061a7200ec1a5103d006e14d8007801e000c00382b1001a000c007800701a5006607188ac80270b4c078400f801615d4009800f0016006400d8299003a00ec001864b002214a4021802d00560d8c44183d6805b102c40a82eb0105007600182d308ca192c00e802d00560bac084402d8006102c404874c803b000c0088529008a010c73a801d098e29ec1758827056a200a00ec40d08ca2ab4286860f0231006e016800f00320a640b540138526003e0058575005a006400580090036004c01d8003070a0044006852900620394017800f05a607a42c789e5003a0fc2017c02f02b1004e004803b081a116400183850c96003402280330c7202ac007861903d2163c09282d30f1a004c25980628067004400183850a52010c019818b00b500ce001801110ba201c4128241198e07aa018c86110d220941b98c3501e600c2007c00f1bda0a92007c825001e210200dc02d0032002c004803b00060e1400885290086006c1458159006600be00880030a5200ba00dc011000614a41c28043008a192c22c864712b2358c07484c70d2a29ec69885d9051600cc00183850022201c404880d05de14a40218185138601a408a8c6d003500be4038809101a0dcc61a85d9030a00ba019c0e510ba0ad2017c003002214a402189c31c1601a463683330f2a0244732402d8536002c2ba8019001600b414a87bf051e0a544018003101a00ec022802f102a03cc1b980af006311243498c76805f000c249800d08b202b4402810d0166127c01a83050156187c30c82aa805b00640198d2f051e00ae00888270efe0ad200cc00b00060084158829b052a0a3c2ba803b0022002440f87dd107a000c4578241112e14a400c88e901e60dcc61a8a3d0d26112200cc24100221394249800d0142064424f8035060a04ec00c80ee804f00540a8802500560a54409401d8b2e01e200ac015004a0044013802b003a) (q (ReplayFast.packedGroup 4 0x3c000800504ea12541478005802a00443c38825000a21cc00980171081004e3188007001a004c00140058f0e001200bc0030482003415f831d013a24d200ac00100220a64403401185360006004800100221f440038c59004900460008007001a000c008828f003e331c15f86311082004e1e9830b00e500460008007000600441c2801f0026331a008c001001a004400a812101ce00a43ed401580020044009c631001a016405040118022004c00b87dc8027001c62c883d018e001c0c38003022203ac008824109ca31643da826d03961b6c00489b717921bec49e8905007614a430687750ca60052000c0010026067200ac01b094e150c1d9850080270a3c000c0130cde002400081511026008c46d4001800600641c280131aba0044294800d00062094438801d008e27ac05d8543027607842ba8861069e00043298e2a800300442948007030e000c4db80010012003421b86dd0e1a00540ea81b5036218342ae869104fd007600180070cde003400d85770af226cc5ef80c11081006e0038187000626dc006817f07aa22da00cc2950026002c36082288027004c4398295103d004e00380030022002432584a9003205443c38385100e20940c380010a0219d457b8869076e004c2cc801d18a6006c12588608033001c25480030022) (ReplayFast.packedGroup 1 0x2c2b880050002217414780050002000c413800910fe00345ce800710120904708863107a6224a003c00500020a5442e4005800e000c6d480208003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2313460 : (runProg 6 (evenMask 217) (s2313460,get4 s2313460 0) p2313460).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H4 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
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
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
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
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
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
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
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
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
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
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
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
  intro h14 h44 h56 h58 h59 h60 h64 h84 h92 h94 h116
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u20 := (R u84 Z970 84)
  have u83 := (R u116 (R u92 (R u84 Z1005 84) 92) 116)
  have u82 := (R u116 (R u92 (R u84 Z1011 84) 92) 116)
  have u88 := (R u116 (R u92 (R u84 Z1014 84) 92) 116)
  have u68 := (R u116 (R u92 (R u84 Z1016 84) 92) 116)
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) 60) u64 64)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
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
  have good : Claims4 f s2313460 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4016,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1077,(R u57 Z2067 57),(R u57 Z2923 57)⟩,⟨⟨Z334,Z4086,Z334,Z334⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),(R Z2299 u173 173),Z3205⟩,⟨⟨Z529,Z4160,Z529,Z529⟩,Z1579,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3425⟩,⟨Z768,Z1817,(R u37 Z2714 37),Z3906⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4033,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1129,(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z2939 121)⟩,⟨⟨(R u1 Z395 1),Z4104,(R u1 Z395 1),(R u1 Z395 1)⟩,(R Z1469 u157 157),Z2341,Z3247⟩,⟨(R u14 Z605 14),Z1606,Z2485,Z3547⟩,⟨Z803,(R u101 Z1891 101),Z2771,Z3923⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4050,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u57 Z1239 57),Z2188,(R u121 Z3038 121)⟩,⟨⟨(R u14 Z447 14),Z4121,(R u14 Z447 14),(R u14 Z447 14)⟩,Z1507,(R Z2377 u78 78),Z3305⟩,⟨(R (R u14 Z673 14) u142 142),(R u37 (R u1 Z1678 1) 37),Z2560,Z3670⟩,⟨(R u65 Z854 65),(R Z1931 u166 166),Z2795,Z3943⟩⟩,⟨⟨⟨(R u7 Z303 7),Z4067,(R u7 Z303 7),(R u7 Z303 7)⟩,(R u121 Z1280 121),Z2256,(R u121 Z3137 121)⟩,⟨⟨Z486,Z4140,Z486,Z486⟩,Z1555,Z2409,Z3327⟩,⟨(R Z728 u143 143),Z1749,Z2632,Z3818⟩,⟨Z1023,(R u101 (R u71 Z1999 71) 101),(R Z2829 u56 56),Z3999⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4020,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1088,(R u57 Z2080 57),(R u57 Z2927 57)⟩,⟨⟨(R u7 Z340 7),Z4090,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u92 Z1421 92),(R u101 Z2311 101),(R Z3209 u94 94)⟩,⟨⟨Z541,Z4167,Z541,Z541⟩,Z1583,Z2466,Z3446⟩,⟨(R u14 Z772 14),Z1831,(R u101 Z2732 101),Z3910⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4037,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u7 Z1139 7),Z2150,(R u121 Z2943 121)⟩,⟨⟨(R u1 Z405 1),Z4108,(R u1 Z405 1),(R u1 Z405 1)⟩,(R Z1494 u94 94),(R u14 Z2345 14),Z3259⟩,⟨Z641,(R (R Z1627 u28 28) u160 160),(R u57 Z2490 57),Z3610⟩,⟨(R Z807 u78 78),(R u101 Z1898 101),(R Z2777 u56 56),Z3927⟩⟩,⟨⟨⟨Z156,Z4054,Z156,Z156⟩,(R u57 Z1248 57),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3105⟩,⟨⟨(R u14 Z453 14),(R Z4125 u56 56),(R u14 Z453 14),(R u14 Z453 14)⟩,Z1511,Z2383,(R Z3313 u124 124)⟩,⟨(R (R u14 Z678 14) u142 142),(R u101 (R u65 Z1704 65) 101),(R (R Z2566 u58 58) u178 178),Z3701⟩,⟨Z871,(R u101 Z1937 101),Z2799,Z3947⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4071,(R u7 Z314 7),(R u7 Z314 7)⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2267,(R u121 Z3144 121)⟩,⟨⟨Z493,Z4145,Z493,Z493⟩,Z1559,Z2418,Z3353⟩,⟨(R u71 Z740 71),Z1756,(R u116 Z2679 116),Z3824⟩,⟨(R Z1044 u5 5),Z2026,Z2836,Z4003⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4024,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1094,(R u121 Z2100 121),(R u121 Z2931 121)⟩,⟨⟨(R u7 Z344 7),Z4094,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u92 Z1426 92),Z2329,Z3226⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z1590,Z2471,Z3496⟩,⟨Z776,(R (R (R Z1844 u44 44) u52 52) u164 164),(R u101 Z2742 101),Z3914⟩⟩,⟨⟨⟨(R Z61 u130 130),Z4041,(R Z61 u130 130),(R Z61 u130 130)⟩,(R u7 Z1149 7),Z2166,(R u121 Z2978 121)⟩,⟨⟨(R u65 Z430 65),Z4113,(R u65 Z430 65),(R u65 Z430 65)⟩,(R Z1498 u94 94),(R u14 Z2349 14),Z3263⟩,⟨(R u14 Z653 14),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u57 Z2503 57),Z3644⟩,⟨(R u1 Z814 1),Z1905,Z2784,(R Z3931 u56 56)⟩⟩,⟨⟨⟨(R u14 Z261 14),Z4058,(R u14 Z261 14),(R u14 Z261 14)⟩,(R u121 Z1265 121),Z2219,(R u57 Z3112 57)⟩,⟨⟨(R u14 Z457 14),Z4131,(R u14 Z457 14),(R u14 Z457 14)⟩,Z1515,Z2389,Z3318⟩,⟨(R u7 Z713 7),Z1726,(R Z2592 u82 82),Z3752⟩,⟨Z883,(R u101 Z1941 101),Z2803,Z3951⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z4075 u56 56),(R u71 Z321 71),(R u71 Z321 71)⟩,(R u92 Z1317 92),Z2276,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨⟨Z500,(R Z4149 u56 56),Z500,Z500⟩,Z1564,Z2432,Z3373⟩,⟨(R u71 Z748 71),Z1761,(R u116 (R u84 Z2686 84) 116),Z3868⟩,⟨Z1058,Z2048,Z2855,Z4007⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4028,(R u65 Z33 65),(R u65 Z33 65)⟩,(R (R (R Z1123 u82 82) u88 88) u94 94),Z2122,(R u121 Z2935 121)⟩,⟨⟨(R (R Z386 u68 68) u88 88),Z4100,(R (R Z386 u68 68) u88 88),(R (R Z386 u68 68) u88 88)⟩,(R u92 (R u84 Z1434 84) 92),Z2335,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z573,Z1597,Z2479,Z3506⟩,⟨Z791,(R u37 Z1885 37),Z2758,Z3919⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z4045,(R (R Z87 u68 68) u82 82),(R (R Z87 u68 68) u82 82)⟩,Z1184,Z2170,(R u121 Z2982 121)⟩,⟨⟨(R u14 Z441 14),Z4117,(R u14 Z441 14),(R u14 Z441 14)⟩,(R u14 Z1503 14),Z2366,Z3298⟩,⟨(R u14 Z664 14),Z1659,(R u121 Z2532 121),Z3663⟩,⟨(R u1 Z823 1),(R u37 Z1909 37),Z2791,Z3937⟩⟩,⟨⟨⟨Z289,Z4063,Z289,Z289⟩,(R u121 Z1274 121),Z2250,(R u57 Z3123 57)⟩,⟨⟨Z470,Z4135,Z470,Z470⟩,(R u14 Z1519 14),Z2401,Z3322⟩,⟨(R u7 Z720 7),Z1731,Z2613,Z3757⟩,⟨Z932,(R u37 (R u7 Z1973 7) 37),Z2817,Z3955⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4080,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1353,(R u37 Z2285 37),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨⟨Z515,(R Z4154 u56 56),Z515,Z515⟩,Z1569,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3386⟩,⟨(R u14 Z759 14),Z1791,(R u37 Z2703 37),Z3902⟩,⟨(R Z1072 u69 69),Z2054,(R u116 Z2891 116),Z4011⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4017,(R u1 Z7 1),(R u1 Z7 1)⟩,Z1080,(R u57 Z2070 57),(R u57 Z2924 57)⟩,⟨⟨(R u7 Z335 7),Z4087,(R u7 Z335 7),(R u7 Z335 7)⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),(R u101 Z2304 101),(R Z3206 u94 94)⟩,⟨⟨Z535,Z4161,Z535,Z535⟩,Z1580,Z2462,Z3427⟩,⟨(R u14 Z769 14),Z1818,(R u37 Z2716 37),Z3907⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4034,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u7 Z1132 7),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z2940 121)⟩,⟨⟨(R u1 Z396 1),Z4105,(R u1 Z396 1),(R u1 Z396 1)⟩,(R Z1470 u157 157),(R u14 Z2342 14),Z3255⟩,⟨(R u14 Z609 14),Z1608,Z2486,Z3550⟩,⟨Z804,(R u101 Z1892 101),Z2772,Z3924⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4051,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u57 Z1242 57),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u121 Z3039 121)⟩,⟨⟨Z450,Z4122,Z450,Z450⟩,(R u14 Z1508 14),(R Z2379 u78 78),Z3306⟩,⟨(R (R u14 Z674 14) u142 142),(R u101 (R u65 Z1692 65) 101),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3689⟩,⟨(R u65 Z856 65),(R u101 Z1932 101),Z2796,Z3944⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4068,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1288,Z2260,(R u121 Z3138 121)⟩,⟨⟨(R Z487 u78 78),Z4141,(R Z487 u78 78),(R Z487 u78 78)⟩,Z1556,Z2411,Z3328⟩,⟨(R u71 Z733 71),Z1752,(R Z2646 u83 83),Z3820⟩,⟨Z1027,(R u101 (R u71 Z2000 71) 101),(R Z2830 u56 56),Z4000⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4021,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1089,Z2086,(R u57 Z2928 57)⟩,⟨⟨(R u7 Z341 7),Z4091,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u92 (R u84 Z1422 84) 92),(R u101 Z2313 101),(R Z3210 u94 94)⟩,⟨Z546,Z1586,Z2467,Z3488⟩,⟨(R u14 Z773 14),(R (R (R Z1839 u44 44) u52 52) u164 164),(R u101 Z2734 101),Z3911⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4038,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u7 Z1145 7),Z2156,(R u121 Z2944 121)⟩,⟨⟨(R u65 Z415 65),Z4109,(R u65 Z415 65),(R u65 Z415 65)⟩,(R Z1495 u94 94),Z2346,Z3260⟩,⟨Z644,(R (R (R Z1628 u28 28) u64 64) u160 160),(R u57 Z2493 57),Z3613⟩,⟨(R Z808 u78 78),(R u101 Z1899 101),Z2780,Z3928⟩⟩,⟨⟨⟨Z159,Z4055,Z159,Z159⟩,(R u57 Z1250 57),Z2201,(R u57 Z3106 57)⟩,⟨⟨Z454,Z4128,Z454,Z454⟩,(R u14 Z1512 14),Z2385,(R Z3315 u124 124)⟩,⟨Z705,Z1712,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3703⟩,⟨Z873,(R u101 Z1938 101),Z2800,Z3948⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4072,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),(R Z2273 u124 124),(R u121 Z3149 121)⟩,⟨⟨Z496,Z4146,Z496,Z496⟩,Z1560,Z2420,Z3357⟩,⟨(R u71 Z742 71),Z1757,(R u116 (R u84 Z2680 84) 116),Z3825⟩,⟨(R Z1046 u5 5),Z2029,Z2837,Z4004⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4025,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1096,(R u121 Z2102 121),(R u121 Z2932 121)⟩,⟨⟨(R u71 Z362 71),(R Z4095 u56 56),(R u71 Z362 71),(R u71 Z362 71)⟩,(R u92 (R u84 Z1428 84) 92),Z2330,Z3231⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z1592,Z2472,Z3500⟩,⟨Z777,(R u116 Z1852 116),(R u101 Z2745 101),Z3915⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4042,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u71 Z1169 71),Z2167,(R u121 Z2979 121)⟩,⟨⟨(R u65 Z431 65),Z4114,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1499,Z2356,Z3292⟩,⟨(R u14 Z655 14),(R (R (R Z1632 u28 28) u64 64) u160 160),(R u121 Z2523 121),Z3645⟩,⟨(R u1 Z817 1),(R u37 Z1906 37),Z2786,(R Z3932 u56 56)⟩⟩,⟨⟨⟨(R u14 Z264 14),Z4059,(R u14 Z264 14),(R u14 Z264 14)⟩,(R u121 Z1268 121),Z2220,(R u57 Z3116 57)⟩,⟨⟨(R u14 Z458 14),Z4132,(R u14 Z458 14),(R u14 Z458 14)⟩,(R u14 Z1516 14),Z2392,Z3319⟩,⟨(R u7 Z714 7),Z1727,Z2594,Z3753⟩,⟨Z884,Z1958,Z2804,Z3952⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4077,(R u71 Z322 71),(R u71 Z322 71)⟩,(R (R Z1339 u82 82) u94 94),(R u37 Z2278 37),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨⟨Z503,Z4151,Z503,Z503⟩,Z1565,Z2434,Z3382⟩,⟨(R u71 Z749 71),Z1773,(R u116 (R u84 Z2689 84) 116),Z3895⟩,⟨Z1060,Z2051,Z2858,Z4008⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4029,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R (R (R Z1124 u82 82) u88 88) u94 94),Z2126,(R u121 Z2936 121)⟩,⟨⟨Z387,Z4101,Z387,Z387⟩,(R u92 (R u84 Z1437 84) 92),(R u14 Z2336 14),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R Z594 u68 68),Z1598,Z2482,Z3521⟩,⟨Z794,(R u37 (R Z1888 u5 5) 37),Z2760,Z3920⟩⟩,⟨⟨⟨Z88,(R Z4046 u56 56),Z88,Z88⟩,Z1196,Z2181,(R Z2998 u124 124)⟩,⟨⟨Z443,Z4118,Z443,Z443⟩,Z1504,Z2367,Z3299⟩,⟨(R u14 Z665 14),(R u37 (R u1 Z1666 1) 37),Z2537,Z3665⟩,⟨(R u1 Z825 1),(R u37 Z1910 37),Z2792,Z3938⟩⟩,⟨⟨⟨Z292,Z4064,Z292,Z292⟩,(R u121 Z1276 121),Z2251,(R u57 Z3124 57)⟩,⟨⟨Z476,(R Z4136 u56 56),Z476,Z476⟩,(R u14 Z1520 14),Z2404,Z3323⟩,⟨(R u7 Z722 7),Z1732,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3810⟩,⟨Z935,(R u37 (R u7 Z1974 7) 37),Z2819,(R Z3956 u56 56)⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4082,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1355,(R u37 Z2287 37),Z3192⟩,⟨⟨Z519,Z4156,Z519,Z519⟩,Z1571,(R (R Z2457 u44 44) u176 176),Z3388⟩,⟨(R u14 Z761 14),Z1799,(R u37 Z2706 37),Z3903⟩,⟨(R Z1073 u69 69),Z2057,(R u116 Z2896 116),Z4012⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4018,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1083,(R u57 Z2074 57),(R u57 Z2925 57)⟩,⟨⟨(R u7 Z337 7),Z4088,(R u7 Z337 7),(R u7 Z337 7)⟩,(R (R (R Z1366 u28 28) u59 59) u155 155),(R u101 Z2307 101),(R Z3207 u94 94)⟩,⟨⟨Z538,(R Z4163 u56 56),Z538,Z538⟩,Z1581,Z2463,Z3443⟩,⟨(R u14 Z770 14),Z1819,(R Z2722 u181 181),Z3908⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4035,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u7 Z1135 7),(R (R Z2142 u58 58) u170 170),(R u121 Z2941 121)⟩,⟨⟨(R u1 Z398 1),Z4106,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1487,Z2343,Z3257⟩,⟨(R Z625 u5 5),Z1609,Z2487,Z3551⟩,⟨(R Z805 u78 78),(R u101 Z1895 101),Z2773,Z3925⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4052,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u57 Z1244 57),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u121 Z3040 121)⟩,⟨⟨(R u14 Z451 14),Z4123,(R u14 Z451 14),(R u14 Z451 14)⟩,Z1509,(R Z2380 u78 78),Z3310⟩,⟨(R (R u14 Z675 14) u142 142),(R u101 (R u65 Z1698 65) 101),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3690⟩,⟨(R (R Z859 u82 82) u83 83),(R u101 Z1933 101),Z2797,Z3945⟩⟩,⟨⟨⟨(R u7 Z311 7),Z4069,(R u7 Z311 7),(R u7 Z311 7)⟩,Z1296,Z2262,(R u121 Z3142 121)⟩,⟨⟨(R Z488 u78 78),Z4142,(R Z488 u78 78),(R Z488 u78 78)⟩,Z1557,Z2412,Z3351⟩,⟨(R u71 Z736 71),Z1753,(R u116 Z2674 116),Z3821⟩,⟨Z1028,Z2011,Z2833,Z4001⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4022,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1091,(R u121 Z2093 121),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨(R u7 Z342 7),Z4092,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u92 Z1423 92),(R u101 Z2317 101),Z3211⟩,⟨Z547,Z1588,Z2468,Z3491⟩,⟨(R u14 Z774 14),(R (R (R Z1842 u44 44) u52 52) u164 164),(R u101 Z2736 101),Z3912⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4039,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u7 Z1146 7),Z2164,(R u121 Z2945 121)⟩,⟨⟨(R u65 Z418 65),(R Z4110 u56 56),(R u65 Z418 65),(R u65 Z418 65)⟩,(R Z1496 u94 94),(R u14 Z2347 14),Z3261⟩,⟨(R (R Z646 u69 69) u78 78),(R (R (R Z1629 u28 28) u64 64) u160 160),(R u57 Z2497 57),Z3632⟩,⟨(R Z810 u78 78),(R u101 Z1901 101),Z2781,Z3929⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4056,(R Z162 u20 20),(R Z162 u20 20)⟩,(R u57 Z1251 57),Z2217,(R u57 Z3110 57)⟩,⟨⟨Z455,Z4129,Z455,Z455⟩,Z1513,Z2386,(R Z3316 u124 124)⟩,⟨(R u7 Z707 7),Z1723,Z2573,Z3706⟩,⟨Z881,(R u101 Z1939 101),Z2801,Z3949⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4073,(R u71 Z319 71),(R u71 Z319 71)⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z2274 u124 124),(R u121 Z3150 121)⟩,⟨⟨Z497,Z4147,Z497,Z497⟩,Z1562,Z2427,Z3359⟩,⟨(R u71 Z745 71),Z1758,(R u116 (R u84 Z2683 84) 116),Z3854⟩,⟨Z1051,(R Z2034 u56 56),Z2841,Z4005⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4026,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1101 u150 150),(R u121 Z2106 121),(R u121 Z2933 121)⟩,⟨⟨(R u71 Z364 71),(R Z4096 u56 56),(R u71 Z364 71),(R u71 Z364 71)⟩,(R u92 (R u84 Z1431 84) 92),Z2332,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1594,Z2474,Z3501⟩,⟨Z778,(R Z1866 u68 68),Z2748,Z3916⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4043,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u71 Z1171 71),Z2168,(R u121 Z2980 121)⟩,⟨⟨Z436,Z4115,Z436,Z436⟩,Z1501,Z2358,Z3293⟩,⟨(R u14 Z656 14),(R u92 Z1639 92),(R u121 Z2525 121),Z3651⟩,⟨(R u1 Z819 1),(R u37 Z1907 37),Z2788,Z3935⟩⟩,⟨⟨⟨(R u14 Z267 14),Z4060,(R u14 Z267 14),(R u14 Z267 14)⟩,(R u121 Z1270 121),Z2221,(R u57 Z3117 57)⟩,⟨⟨(R u14 Z459 14),Z4133,(R u14 Z459 14),(R u14 Z459 14)⟩,(R u14 Z1517 14),Z2394,Z3320⟩,⟨(R u7 Z716 7),Z1728,Z2606,Z3754⟩,⟨(R Z885 u20 20),(R u37 (R u7 Z1962 7) 37),Z2805,Z3953⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4078,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1341,(R u37 Z2281 37),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨⟨Z509,Z4152,Z509,Z509⟩,Z1566,Z2435,Z3384⟩,⟨(R u71 Z751 71),Z1787,(R u116 (R u84 Z2692 84) 116),Z3896⟩,⟨Z1067,Z2052,(R u116 Z2886 116),Z4009⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4030 u56 56),Z35,Z35⟩,(R (R Z1127 u82 82) u94 94),Z2135,(R u121 Z2937 121)⟩,⟨⟨(R u1 Z389 1),Z4102,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1447,(R u14 Z2339 14),(R (R Z3237 u59 59) u191 191)⟩,⟨Z599,Z1600,Z2483,Z3524⟩,⟨Z801,(R u101 Z1889 101),Z2762,Z3921⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4048,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R (R Z1205 u20 20) u56 56),Z2183,(R u121 Z3036 121)⟩,⟨⟨Z444,Z4119,Z444,Z444⟩,Z1505,Z2369,Z3300⟩,⟨(R u14 Z668 14),(R u37 (R u1 Z1672 1) 37),Z2541,Z3666⟩,⟨(R u1 Z827 1),(R u37 Z1911 37),Z2793,Z3941⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u78 78),Z4065,(R (R Z295 u69 69) u78 78),(R (R Z295 u69 69) u78 78)⟩,(R u121 Z1277 121),Z2253,(R u121 Z3132 121)⟩,⟨⟨Z481,Z4138,Z481,Z481⟩,Z1553,Z2406,Z3324⟩,⟨(R u7 Z723 7),Z1734,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3813⟩,⟨(R Z938 u20 20),(R u101 (R u71 Z1988 71) 101),Z2821,Z3958⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4083,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1358,(R u37 Z2290 37),Z3198⟩,⟨⟨Z523,Z4157,Z523,Z523⟩,Z1572,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3390⟩,⟨Z764,Z1813,(R u37 Z2708 37),Z3904⟩,⟨(R Z1075 u69 69),Z2059,(R u116 Z2897 116),(R Z4013 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4019,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1087,(R u57 Z2076 57),(R u57 Z2926 57)⟩,⟨⟨(R u7 Z339 7),Z4089,(R u7 Z339 7),(R u7 Z339 7)⟩,(R Z1393 u83 83),(R u101 Z2310 101),(R Z3208 u94 94)⟩,⟨⟨Z540,(R Z4164 u56 56),Z540,Z540⟩,Z1582,Z2464,Z3445⟩,⟨(R u14 Z771 14),Z1825,(R u101 Z2729 101),Z3909⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4036,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u7 Z1137 7),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z2942 121)⟩,⟨⟨(R u1 Z402 1),Z4107,(R u1 Z402 1),(R u1 Z402 1)⟩,Z1490,(R u14 Z2344 14),Z3258⟩,⟨Z637,Z1614,Z2488,Z3608⟩,⟨(R Z806 u78 78),(R u101 Z1896 101),(R Z2776 u56 56),Z3926⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4053,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u57 Z1245 57),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u121 Z3041 121)⟩,⟨⟨(R u14 Z452 14),(R Z4124 u56 56),(R u14 Z452 14),(R u14 Z452 14)⟩,(R u14 Z1510 14),Z2382,(R Z3312 u124 124)⟩,⟨(R (R u14 Z676 14) u142 142),(R u101 (R u65 Z1703 65) 101),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3696⟩,⟨Z869,(R u101 Z1936 101),Z2798,Z3946⟩⟩,⟨⟨⟨(R u7 Z312 7),Z4070,(R u7 Z312 7),(R u7 Z312 7)⟩,Z1305,Z2264,(R u121 Z3143 121)⟩,⟨⟨(R Z491 u78 78),(R Z4143 u56 56),(R Z491 u78 78),(R Z491 u78 78)⟩,Z1558,Z2414,Z3352⟩,⟨(R u71 Z739 71),Z1755,(R u116 (R u84 Z2677 84) 116),Z3823⟩,⟨Z1032,Z2022,Z2834,Z4002⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4023,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1092,(R u121 Z2096 121),(R u121 Z2930 121)⟩,⟨⟨(R u7 Z343 7),Z4093,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u92 (R u84 Z1425 84) 92),Z2325,Z3225⟩,⟨(R (R Z567 u28 28) u140 140),Z1589,Z2470,Z3495⟩,⟨Z775,(R (R (R Z1843 u44 44) u52 52) u164 164),(R u101 Z2738 101),Z3913⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4040,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u7 Z1148 7),Z2165,(R u121 Z2977 121)⟩,⟨⟨(R u65 Z424 65),Z4112,(R u65 Z424 65),(R u65 Z424 65)⟩,(R Z1497 u94 94),(R u14 Z2348 14),Z3262⟩,⟨(R (R Z647 u69 69) u78 78),(R (R Z1630 u64 64) u160 160),(R u57 Z2499 57),Z3635⟩,⟨Z811,(R u101 (R Z1904 u69 69) 101),Z2783,Z3930⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4057,(R Z164 u20 20),(R Z164 u20 20)⟩,(R u57 Z1253 57),Z2218,(R u57 Z3111 57)⟩,⟨⟨Z456,Z4130,Z456,Z456⟩,(R u14 Z1514 14),Z2388,Z3317⟩,⟨(R u7 Z710 7),Z1724,(R u116 Z2579 116),Z3750⟩,⟨Z882,(R u101 Z1940 101),Z2802,Z3950⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4074,(R u71 Z320 71),(R u71 Z320 71)⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),(R Z2275 u124 124),Z3158⟩,⟨⟨Z499,Z4148,Z499,Z499⟩,Z1563,Z2430,Z3372⟩,⟨(R u71 Z746 71),Z1760,(R u116 Z2685 116),Z3866⟩,⟨Z1054,(R Z2035 u56 56),Z2843,Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4027,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1112,Z2117,(R u121 Z2934 121)⟩,⟨⟨(R u71 Z369 71),Z4099,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u92 Z1432 92),(R u14 Z2333 14),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z1595,Z2476,Z3505⟩,⟨Z790,(R u37 Z1876 37),Z2753,Z3918⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4044,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u71 Z1175 71),Z2169,(R u121 Z2981 121)⟩,⟨⟨Z440,Z4116,Z440,Z440⟩,Z1502,Z2361,Z3294⟩,⟨(R u14 Z659 14),(R (R Z1656 u88 88) u94 94),(R u121 Z2529 121),Z3661⟩,⟨(R u1 Z821 1),(R u37 Z1908 37),Z2790,Z3936⟩⟩,⟨⟨⟨(R Z270 u5 5),(R Z4061 u56 56),(R Z270 u5 5),(R Z270 u5 5)⟩,(R u121 Z1271 121),Z2222,(R u57 Z3118 57)⟩,⟨⟨Z460,Z4134,Z460,Z460⟩,Z1518,Z2395,Z3321⟩,⟨(R u7 Z719 7),Z1729,Z2607,Z3756⟩,⟨(R Z887 u20 20),(R u37 (R u7 Z1971 7) 37),Z2806,Z3954⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4079,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1352,(R u37 Z2284 37),(R (R Z3183 u58 58) u190 190)⟩,⟨⟨Z512,Z4153,Z512,Z512⟩,Z1568,Z2439,Z3385⟩,⟨Z758,Z1788,Z2700,Z3901⟩,⟨(R Z1070 u69 69),Z2053,Z2888,Z4010⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4032,(R u1 Z36 1),(R u1 Z36 1)⟩,(R (R (R Z1128 u82 82) u88 88) u94 94),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z2938 121)⟩,⟨⟨(R u1 Z392 1),Z4103,(R u1 Z392 1),(R u1 Z392 1)⟩,(R Z1468 u157 157),Z2340,Z3244⟩,⟨(R u14 Z602 14),Z1604,Z2484,Z3545⟩,⟨Z802,(R u101 Z1890 101),Z2770,Z3922⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4049,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1235,Z2185,(R u121 Z3037 121)⟩,⟨⟨(R u14 Z446 14),Z4120,(R u14 Z446 14),(R u14 Z446 14)⟩,(R u14 Z1506 14),Z2372,Z3304⟩,⟨(R u14 Z671 14),(R u37 (R u1 Z1677 1) 37),Z2548,Z3668⟩,⟨(R Z833 u145 145),(R u37 Z1913 37),Z2794,Z3942⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u78 78),Z4066,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,(R u121 Z1279 121),Z2254,(R u121 Z3136 121)⟩,⟨⟨Z482,Z4139,Z482,Z482⟩,Z1554,Z2408,Z3325⟩,⟨(R u7 Z725 7),Z1735,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3816⟩,⟨(R Z940 u20 20),(R u101 (R u71 Z1997 71) 101),Z2824,Z3959⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z4085,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),(R u37 Z2291 37),Z3201⟩,⟨⟨Z526,(R Z4158 u56 56),Z526,Z526⟩,Z1574,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3424⟩,⟨Z765,Z1814,(R u37 Z2712 37),Z3905⟩,⟨Z1076,Z2064,(R Z2909 u88 88),Z4015⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2313460 ok2313460)
