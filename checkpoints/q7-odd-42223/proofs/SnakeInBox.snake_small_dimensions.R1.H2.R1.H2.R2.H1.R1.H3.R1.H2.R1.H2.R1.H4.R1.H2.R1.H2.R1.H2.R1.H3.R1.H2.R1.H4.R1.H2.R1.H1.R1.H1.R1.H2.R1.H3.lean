import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s2446871 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 14228774996) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 16040468655) (lf 69825498701911) (lf 115457138711704186634747998)) (node (lf 927837191354318982) (lf 34638576148527) (lf 9076843046387410583718) (lf 3178785)) (node (lf 3959676955) (lf 1925327) (lf 140203773485287) (lf 3359091)) (node (lf 1026913085091496068) (lf 1098999269653250196) (lf 8121131093) (lf 131951596797976))) (node (node (node (lf 4630814725) (lf 17047347326) (lf 4630814725) (lf 4630814725)) (lf 16174686383) (lf 141302345490653) (lf 2105473)) (node (lf 10403111059) (lf 1564833) (lf 1117024664621465768) (lf 3178809)) (node (lf 86441664369572614550798358) (lf 15906480269) (lf 141303419363561) (lf 3473789)) (node (lf 127005338443943) (lf 794711) (lf 8523800663) (lf 136350717116456))) (node (node (node (lf 1368199) (lf 125359358771296) (lf 1368199) (lf 1368199)) (lf 12282388627) (lf 15504023779) (lf 17249067249)) (node (lf 14295408773) (lf 1613893) (lf 8389501035) (lf 3342675)) (node (lf 123705863954585) (lf 6510223377) (lf 9445818463007429755056) (lf 475143)) (node (lf 92919941079177) (lf 1794139) (lf 8121147449) (lf 139650191573046))) (node (node (node (lf 139277) (lf 16107143280) (lf 139277) (lf 139277)) (lf 105015642742935) (lf 128108474179749) (lf 3522821)) (node (lf 118209782210711) (lf 5436399685) (lf 62129856929895) (lf 3424615)) (node (lf 8338730055520019054755) (lf 14430150867) (lf 2007251) (lf 16643981319)) (node (lf 15704875170) (lf 8389369947) (lf 8523833403) (lf 14227767363)))) (node (node (node (node (lf 1597573) (lf 15034081376) (lf 1597573) (lf 1597573)) (lf 16040452263) (lf 140202833862875) (lf 115457138711701987074490430)) (node (lf 11879456905) (lf 69823216705567) (lf 136904835916005) (lf 3227943)) (node (lf 119857371898002) (lf 1053962173398220994) (lf 9372026984762365821102) (lf 3375481)) (node (lf 30239724216359) (lf 122609976533143) (lf 16712114405) (lf 100066832859176))) (node (node (node (lf 13221568645) (lf 126458065109076) (lf 13221568645) (lf 13221568645)) (lf 16174686353) (lf 123709890896033) (lf 70927023808625)) (node (lf 1220629) (lf 1450145) (lf 7449960491) (lf 3391803)) (node (lf 10671579287) (lf 909391) (lf 141303419347177) (lf 3383707)) (node (lf 127005875298467) (lf 712729) (lf 7986667575) (lf 12214362166))) (node (node (node (lf 1677795333) (lf 15033401440) (lf 1677795333) (lf 1677795333)) (lf 2007205) (lf 15504007331) (lf 17248952545)) (node (lf 30238650343447) (lf 6778560517) (lf 8389533805) (lf 3244383)) (node (lf 15100813465) (lf 123709085556881) (lf 958515) (lf 1695879)) (node (lf 128104447385737) (lf 6107586587) (lf 1153058410315284712) (lf 1695802))) (node (node (node (lf 647185) (lf 17046683772) (lf 647185) (lf 647185)) (lf 1107986125593821334) (lf 9003056068993060733092) (lf 3244303)) (node (lf 7896026205551422750854) (lf 663621) (lf 69826572574767) (lf 3211631)) (node (lf 6778298403) (lf 14430134419) (lf 2023635) (lf 92369177608216)) (node (lf 7315267621) (lf 8389402717) (lf 17114816731) (lf 15033172035)))) (node (node (node (node (lf 1597587) (lf 15436734566) (lf 1597587) (lf 1597587)) (lf 3288719401) (lf 140202699612375) (lf 140204310257855)) (node (lf 14027202705) (lf 12819292319) (lf 136904835915945) (lf 3522857)) (node (lf 1279072873855795220) (lf 14027432133) (lf 13577380161132323242032) (lf 3473785)) (node (lf 56628540203047) (lf 1108007568553951382) (lf 2007269) (lf 11274936360))) (node (node (node (lf 11074183301) (lf 139652204838996) (lf 11074183301) (lf 11074183301)) (lf 3691405347) (lf 9445746397716005126304) (lf 70926889590881)) (node (lf 5704458261) (lf 565315) (lf 16846266603) (lf 3547567)) (node (lf 14966841503) (lf 1958095) (lf 132507057660081) (lf 3539327)) (node (lf 8486322024707295297670) (lf 6510256153) (lf 16712130743) (lf 116560447045686))) (node (node (node (lf 2751668233) (lf 136354743648356) (lf 2751668233) (lf 2751668233)) (lf 34638441930791) (lf 13134604257418382426148) (lf 3227907)) (node (lf 87421443301523) (lf 125907840311429) (lf 8389501005) (lf 3514795)) (node (lf 2886000675) (lf 1080978823360118928) (lf 1007715) (lf 14362402902)) (node (lf 1044931881915957384) (lf 16846135515) (lf 140754200461544) (lf 15301640250))) (node (node (lf 1187975) (lf 66524279136281) (lf 13208400242012121219110) (lf 3358995)) (node (lf 84122774184073) (lf 745551) (lf 110621361578709332567638062) (lf 3309935)) (node (lf 6778298373) (lf 102762974726246480931749908) (lf 2056371) (lf 13087473688)) (node (lf 1351139265060569100) (lf 123709890928845) (lf 14020102025499227619420) (lf 16107044931)))) (node (node (node (node (lf 1409359877) (lf 16644694136) (lf 1409359877) (lf 1409359877)) (lf 7583703057) (lf 9371954918371161129118) (lf 9445881521099733975230)) (node (lf 5570207763) (lf 140200551833775) (lf 136905372803241) (lf 3408183)) (node (lf 6375612447) (lf 15906480325) (lf 132507192107241) (lf 3375485)) (node (lf 96218610196643) (lf 6510272597) (lf 8121147495) (lf 123156577386536))) (node (node (node (lf 319495) (lf 131955757547606) (lf 319495) (lf 319495)) (lf 1499315) (lf 6913040483) (lf 141304358969585)) (node (lf 14295408787) (lf 1614019) (lf 9224444023324234498218) (lf 3342667)) (node (lf 2214797329) (lf 62128917192781) (lf 9445818464107210014896) (lf 10201653272)) (node (lf 10920724715757726105608) (lf 991329) (lf 16577781975) (lf 126456051843126))) (node (node (node (lf 92919001391241) (lf 136354877866086) (lf 92919001391241) (lf 92919001391241)) (lf 93696104703966975552176150) (lf 13134604257418382180388) (lf 3326211)) (node (lf 118208171548823) (lf 1630279) (lf 131957302051020) (lf 3457381)) (node (lf 12013838499) (lf 5704933395) (lf 111830139851395718072385586) (lf 15435874311)) (node (lf 3959775267) (lf 14698569883) (lf 8389615707) (lf 1015866))) (node (node (lf 1433735) (lf 11585104751532957909034) (lf 128108608413863) (lf 3277079)) (node (lf 87971199107220) (lf 1679555) (lf 132507192090799) (lf 3441009)) (node (lf 11342749829) (lf 990909030104334484) (lf 9224480056518695862450) (lf 117657945423896)) (node (lf 4228243495) (lf 121510666338508) (lf 2089087) (lf 1015875))))) (node (node (node (node (node (lf 1106053) (lf 14362001487) (lf 1106053) (lf 1106053)) (lf 11745452199) (lf 69825498701855) (lf 115457138711704186634747966)) (node (lf 1187857) (lf 34638576148511) (lf 9076870068535266164902) (lf 3277089)) (node (lf 3959644179) (lf 1794243) (lf 140203773485231) (lf 3424627)) (node (lf 1368103) (lf 1761367) (lf 8389566565) (lf 136349643374616))) (node (node (node (lf 78582687194285503361908741) (lf 117661971955796) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 11879653521) (lf 123710025212065) (lf 70927023841401)) (node (lf 12013723795) (lf 2105535) (lf 1117024664621449384) (lf 3227961)) (node (lf 10805829783) (lf 663631) (lf 132507192074449) (lf 3506557)) (node (lf 127005875314855) (lf 8120967255) (lf 8523800631) (lf 11275305000))) (node (node (node (lf 1630343) (lf 126458870415456) (lf 1630343) (lf 1630343)) (lf 1466533) (lf 15772459235) (lf 17249067233)) (node (lf 954846693886673028) (lf 6778626117) (lf 68727060930661) (lf 3424597)) (node (lf 15100813471) (lf 7583965201) (lf 974965) (lf 1105978)) (node (lf 128104447402149) (lf 6241869907) (lf 8658034745) (lf 548922))) (node (node (node (lf 106501) (lf 139654083887216) (lf 106501) (lf 106501)) (lf 855784546461073558) (lf 130307497435301) (lf 3547567)) (node (lf 6715326495144419672198) (lf 581701) (lf 69826572574827) (lf 3457383)) (node (lf 1351717) (lf 14698586323) (lf 2007219) (lf 16644104312)) (node (lf 3288686629) (lf 68725987057749) (lf 8255266875) (lf 14228676692)))) (node (node (node (node (lf 1204359) (lf 15301640271) (lf 1204359) (lf 1204359)) (lf 16040583343) (lf 140202833862871) (lf 115457101795695841518534718)) (node (lf 14026940553) (lf 69823216672815) (lf 128108608659625) (lf 3375401)) (node (lf 2214813709) (lf 5167947789) (lf 9372022478413690945710) (lf 3408249)) (node (lf 56628003282983) (lf 135804653068439) (lf 16712114389) (lf 11274764328))) (node (node (node (lf 10000375941) (lf 131955623329876) (lf 10000375941) (lf 10000375941)) (lf 1080961229026295952) (lf 1153045214564942032) (lf 70927023808609)) (node (lf 1677893651) (lf 2105521) (lf 109412288176133265261609002) (lf 3440955)) (node (lf 12819095707) (lf 1712335) (lf 132507057856721) (lf 3408255)) (node (lf 127005875364007) (lf 8120885273) (lf 17114800375) (lf 13087719478))) (node (node (node (lf 2751537157) (lf 139653010145376) (lf 2751537157) (lf 2751537157)) (lf 2007189) (lf 15772442787) (lf 1157564758855909600)) (node (lf 47830836387863) (lf 55531042086981) (lf 68726792429645) (lf 3277151)) (node (lf 15100813457) (lf 132505178579089) (lf 1007735) (lf 14227767303)) (node (lf 792726454291169416) (lf 104576584825608357357961242) (lf 140754200477940) (lf 14227767354))) (node (node (lf 647199) (lf 1107989974220062870) (lf 9003074083391570215076) (lf 3260687)) (node (lf 1253401) (lf 5436383241) (lf 69826438324327) (lf 3244399)) (node (lf 2751766533) (lf 14698569875) (lf 2023603) (lf 100065759117336)) (node (lf 7315267597) (lf 8389369941) (lf 139654822969562) (lf 15033983072)))) (node (node (node (node (lf 1597603) (lf 16107044943) (lf 1597603) (lf 1597603)) (lf 7583703087) (lf 140202699612319) (lf 140203773386943)) (node (lf 7674638256168252833928) (lf 17114325175) (lf 136905372803301) (lf 3457325)) (node (lf 1279072873855795212) (lf 14832771277) (lf 13577312605488510795824) (lf 3539321)) (node (lf 88858040197222780681601030) (lf 1108003719927611542) (lf 2007253) (lf 13892911144))) (node (node (node (lf 13221666949) (lf 123159664394326) (lf 13221666949) (lf 13221666949)) (lf 3691405331) (lf 1153045214564843680) (lf 70926889525345)) (node (lf 10182981044251920580612) (lf 581699) (lf 15906726059) (lf 3195211)) (node (lf 8191210140627843104918) (lf 1712209) (lf 141303419314353) (lf 3211649)) (node (lf 1384489) (lf 991317) (lf 17114783975) (lf 117659958689846))) (node (node (node (lf 84122371432581) (lf 15301836900) (lf 84122371432581) (lf 84122371432581)) (lf 93694038668630720082395158) (lf 13134568224772871192612) (lf 3252619)) (node (lf 100615582834835) (lf 125908377182341) (lf 132507057873125) (lf 3375461)) (node (lf 87650737709102135901454371) (lf 1728595) (lf 1007667) (lf 15033171975)) (node (lf 1044931881915941000) (lf 14832853147) (lf 2056315) (lf 15435874362))) (node (node (lf 1302673) (lf 66524279021593) (lf 13208400238163494748198) (lf 3178773)) (node (lf 88520954929289) (lf 876623) (lf 110621361574202983892762670) (lf 3342703)) (node (lf 11342749859) (lf 121510330785941) (lf 1859795) (lf 10201194520)) (node (lf 7449485359) (lf 1008927827197329612) (lf 14020102025499227553884) (lf 16107724912)))) (node (node (node (node (lf 2483101701) (lf 1015887) (lf 2483101701) (lf 2483101701)) (lf 62125695639569) (lf 9371950412022486253726) (lf 9445881521099197104318)) (node (lf 1812127763) (lf 140200551833759) (lf 1117024664621465828) (lf 3424567)) (node (lf 6375596059) (lf 13758931085) (lf 141303419363565) (lf 3391869)) (node (lf 100616656707747) (lf 712789) (lf 8121147479) (lf 125355600674856))) (node (node (node (lf 581639) (lf 136353804124246) (lf 581639) (lf 581639)) (lf 1466531) (lf 7181475939) (lf 141304358969569)) (node (lf 10268876933) (lf 1630403) (lf 1941613) (lf 3457357)) (node (lf 6509830169) (lf 53331750395921) (lf 8892402629997261095088) (lf 11275395112)) (node (lf 10920724719606218145800) (lf 794649) (lf 16577781943) (lf 131953610063926))) (node (node (node (lf 684626317392527492) (lf 15436054630) (lf 684626317392527492) (lf 684626317392527492)) (lf 93696104730989123407757334) (lf 130307766132963) (lf 3350935)) (node (lf 118209782161559) (lf 6912925767) (lf 130307833233612) (lf 3539301)) (node (lf 15235063971) (lf 6107619411) (lf 2023669) (lf 15436144742)) (node (lf 7181131819) (lf 16846119067) (lf 8389615675) (lf 17046683706))) (node (node (lf 1433759) (lf 11585104751532957909018) (lf 9076870068535266394310) (lf 3326231)) (node (lf 84122707067016) (lf 1794253) (lf 140203907735783) (lf 3457393)) (node (lf 15369314469) (lf 1098999269653364884) (lf 2007157) (lf 123155503644696)) (node (lf 7449468967) (lf 123160135106764) (lf 70927023726687) (lf 1597564))))) (node (node (node (node (node (lf 1204357) (lf 14362992726) (lf 1204357) (lf 1204357)) (lf 12819226795) (lf 105784551419033653416149022) (lf 115457138711704186634616894)) (node (lf 5435957261) (lf 69823216705591) (lf 9076870067985174806694) (lf 3359011)) (node (lf 6107389979) (lf 1925315) (lf 140203773452463) (lf 3473779)) (node (lf 30239321546787) (lf 5839151175) (lf 8389566549) (lf 10201563160))) (node (node (node (lf 10000343173) (lf 123159530176596) (lf 10000343173) (lf 10000343173)) (lf 16174686377) (lf 123710025113761) (lf 70927023841393)) (node (lf 14161207443) (lf 12819243169) (lf 1925227) (lf 3277113)) (node (lf 12819112095) (lf 647239) (lf 132507192074417) (lf 3539325)) (node (lf 100617059360931) (lf 6510272537) (lf 7986798679) (lf 139649252048936))) (node (node (node (lf 1122313) (lf 131956428636256) (lf 1122313) (lf 1122313)) (lf 1466517) (lf 15369789603) (lf 17249018097)) (node (lf 1237015) (lf 5167947781) (lf 7584194661) (lf 3359067)) (node (lf 10805780625) (lf 62128917192721) (lf 1007733) (lf 1597575)) (node (lf 97318121824393) (lf 6241869851) (lf 13872528070710259515448) (lf 1597498))) (node (node (node (lf 630797) (lf 16644014200) (lf 630797) (lf 630797)) (lf 1107989974220161190) (lf 9003074085041039229124) (lf 3162383)) (node (lf 7895918115861830975622) (lf 5436399625) (lf 69826572574823) (lf 3539303)) (node (lf 2751766563) (lf 14295916691) (lf 2056439) (lf 1106044)) (node (lf 7315267627) (lf 6510321749) (lf 8255135803) (lf 14362001475)))) (node (node (node (node (lf 1335431) (lf 15302516836) (lf 1335431) (lf 1335431)) (lf 8781505959783715651750) (lf 123710025162911) (lf 141304358756543)) (node (lf 11879587985) (lf 69823216672799) (lf 136905372803303) (lf 3408169)) (node (lf 1812111373) (lf 7315628109) (lf 1974385) (lf 3424633)) (node (lf 56628540153895) (lf 1108007568553951430) (lf 2040053) (lf 11274838056))) (node (node (node (lf 11074117765) (lf 136353669906516) (lf 11074117765) (lf 11074117765)) (lf 1466419) (lf 1013431976714698912) (lf 70927023743073)) (node (lf 46730922074131) (lf 2105505) (lf 16040960235) (lf 3522875)) (node (lf 12819095703) (lf 1695943) (lf 132507057856689) (lf 3441023)) (node (lf 6715398561535624495238) (lf 794709) (lf 16712130791) (lf 12214460470))) (node (node (node (lf 22541666230281) (lf 126459138850916) (lf 22541666230281) (lf 22541666230281)) (lf 134152365310100) (lf 1876069) (lf 3162371)) (node (lf 47832447000599) (lf 55530505150469) (lf 8389501029) (lf 3318163)) (node (lf 1008894837821472912) (lf 132506252353681) (lf 974947) (lf 14228185172)) (node (lf 1044931881915957412) (lf 14967087323) (lf 136905708437736) (lf 14362001466))) (node (node (lf 647215) (lf 31339772715033) (lf 1892455) (lf 3293455)) (node (lf 2214797321) (lf 663561) (lf 69826438291503) (lf 3260783)) (node (lf 6778331173) (lf 1744981) (lf 2056419) (lf 10201022488)) (node (lf 1351139265060618276) (lf 8389369933) (lf 114852675792889672658419804) (lf 15302418532)))) (node (node (node (node (lf 873787397950718084) (lf 16107823216) (lf 873787397950718084) (lf 873787397950718084)) (lf 3288670225) (lf 140202699579551) (lf 9445881521099734106334)) (node (lf 1204243) (lf 17114325167) (lf 132506789388457) (lf 3522861)) (node (lf 1279072873855746060) (lf 15906513101) (lf 13577380161132323012656) (lf 3187075)) (node (lf 88859811084653856798556166) (lf 1108007568553853078) (lf 2023543) (lf 116559507521576))) (node (node (node (lf 13221798021) (lf 125358687682646) (lf 13221798021) (lf 13221798021)) (lf 3959840803) (lf 1153045214430625952) (lf 70926621089889)) (node (lf 10268876947) (lf 680003) (lf 16846282987) (lf 3244363)) (node (lf 1318945) (lf 6510223437) (lf 132506789224625) (lf 3244417)) (node (lf 10920724719606218145828) (lf 696345) (lf 17114783959) (lf 123157516910646))) (node (node (node (lf 92918464454789) (lf 139653278580836) (lf 92918464454789) (lf 92918464454789)) (lf 93696104730989123407855654) (lf 13134604253569890156580) (lf 3260675)) (node (lf 118207768879251) (lf 954875284410613892) (lf 132507057823949) (lf 3391845)) (node (lf 11208532131) (lf 5839167571) (lf 811091) (lf 15033491552)) (node (lf 1400875) (lf 14967070931) (lf 8523849851) (lf 16107044922))) (node (node (lf 1433745) (lf 1405154423445192728) (lf 13208400242012120989734) (lf 3211543)) (node (lf 88520954912905) (lf 12175328519692063703106) (lf 132507192090855) (lf 3375473)) (node (lf 125905424130211) (lf 121510330671253) (lf 1859763) (lf 13892780056)) (node (lf 3154468903) (lf 123160135155924) (lf 14020088513050675347548) (lf 16643981379)))) (node (node (node (node (lf 4630618117) (lf 1695868) (lf 4630618117) (lf 4630618117)) (lf 11879702697) (lf 1843297) (lf 9445881518900173848766)) (node (lf 82814444134824463330082835) (lf 1144019320927797406) (lf 1080992019110461608) (lf 3473719)) (node (lf 6375596055) (lf 15906611405) (lf 132507192107217) (lf 3416479)) (node (lf 127004935774371) (lf 8120885333) (lf 8121147447) (lf 126455112319016))) (node (node (node (lf 1122439) (lf 14362312790) (lf 1122439) (lf 1122439)) (lf 1466515) (lf 6778806307) (lf 17249067257)) (node (lf 117108257235077) (lf 1728707) (lf 68727060930667) (lf 3490125)) (node (lf 10625756950164884619280) (lf 62127843418129) (lf 9445818464107209818288) (lf 12214255623)) (node (lf 10920724719606218129416) (lf 8120967193) (lf 16577650871) (lf 136351656640566))) (node (node (node (lf 756683911430455428) (lf 139653412798566) (lf 756683911430455428) (lf 756683911430455428)) (lf 93696104730988573316399126) (lf 128108474425541) (lf 3482023)) (node (lf 100615985488019) (lf 963883583311200390) (lf 131957302001868) (lf 3359079)) (node (lf 11476983971) (lf 5839151123) (lf 2056437) (lf 16107044871)) (node (lf 129204361715875) (lf 1810525) (lf 8523833451) (lf 1597519))) (node (node (lf 1695903) (lf 11585104749883086422042) (lf 9076870068535266394278) (lf 3522845)) (node (lf 87971199107208) (lf 1925325) (lf 132507192058031) (lf 3482023)) (node (lf 125905424130181) (lf 1098995421161226388) (lf 8389599349) (lf 125354526933016)) (node (lf 7449600047) (lf 1826911) (lf 70927023726655) (lf 17047249022))))) (node (node (node (node (node (lf 1335429) (lf 15033172047) (lf 1335429) (lf 1335429)) (lf 12819226791) (lf 123710025195735) (lf 115457138711704186097745982)) (node (lf 10805715081) (lf 69823216705583) (lf 132506789404901) (lf 3162407)) (node (lf 14631026843) (lf 1925339) (lf 8855513644349823500462) (lf 3252619)) (node (lf 56627600613411) (lf 52232641372183) (lf 7852564565) (lf 139648178307096))) (node (node (node (lf 11074084997) (lf 125358553464916) (lf 11074084997) (lf 11074084997)) (lf 132503030800529) (lf 141302345474257) (lf 70927023841377)) (node (lf 7748434236364146507923) (lf 17248542897) (lf 7449976939) (lf 3359035)) (node (lf 14966595743) (lf 778319) (lf 132507191877809) (lf 3359103)) (node (lf 127005338427555) (lf 991319) (lf 7986798647) (lf 12214288438))) (node (node (node (lf 22541666164741) (lf 136354475212896) (lf 22541666164741) (lf 22541666164741)) (lf 1351829) (lf 15772475619) (lf 17249018081)) (node (lf 30238247673875) (lf 6778691653) (lf 68727060930637) (lf 3211615)) (node (lf 123705863905425) (lf 132506252353741) (lf 958563) (lf 1105999)) (node (lf 128104447402121) (lf 6376087579) (lf 1153058410315284712) (lf 647226))) (node (node (node (lf 13691363460) (lf 139654620758136) (lf 13691363460) (lf 13691363460)) (lf 1107989974220161174) (lf 9003074085041039229092) (lf 3211535)) (node (lf 7896026205551489900678) (lf 581641) (lf 62129856897071) (lf 3539307)) (node (lf 55528088969251) (lf 14698602707) (lf 2023651) (lf 17046757502)) (node (lf 7315218469) (lf 6510321741) (lf 17114816747) (lf 14362894422)))) (node (node (node (node (lf 1335443) (lf 15435874383) (lf 1335443) (lf 1335443)) (lf 1450033) (lf 140202833862815) (lf 140204578693311)) (node (lf 14027071633) (lf 12819292335) (lf 132506789404841) (lf 3457321)) (node (lf 6241345549) (lf 100344827939109294114897932) (lf 13577380161132323242064) (lf 3449251)) (node (lf 56628540137507) (lf 999917328870719638) (lf 16443547861) (lf 13087604776))) (node (node (node (lf 13221601413) (lf 14228095060) (lf 13221601413) (lf 13221601413)) (lf 3959873587) (lf 1153045214564941984) (lf 70926889590897)) (node (lf 1677893637) (lf 140750240481440) (lf 15906726115) (lf 3350935)) (node (lf 14966579351) (lf 1827023) (lf 141303419347121) (lf 3473791)) (node (lf 8486285992611741450374) (lf 8120967253) (lf 16712130775) (lf 13893025846))) (node (node (node (lf 2751602697) (lf 131956697071716) (lf 2751602697) (lf 2751602697)) (lf 1499191) (lf 13134604257418382426180) (lf 3195139)) (node (lf 84023517438318590189256710) (lf 125908377247941) (lf 7315693645) (lf 3342687)) (node (lf 1335331) (lf 1008921229322190992) (lf 974899) (lf 14362001415)) (node (lf 1044928033423917192) (lf 14832853203) (lf 140754200477928) (lf 15033172026))) (node (node (lf 9961593105864873607174) (lf 66524279136297) (lf 13208400242012121219142) (lf 3326223)) (node (lf 88520954929301) (lf 647245) (lf 110620845065368920025317422) (lf 3285391)) (node (lf 55528088969221) (lf 5704933445) (lf 2056403) (lf 10201096216)) (node (lf 1351139264657915916) (lf 123709890978005) (lf 14020102025499227619436) (lf 15435874371)))) (node (node (node (node (lf 1089541) (lf 16643981391) (lf 1089541) (lf 1089541)) (lf 7583703081) (lf 8265145767599913156766) (lf 9445881521099734106302)) (node (lf 1543675923) (lf 17114325151) (lf 136904835899561) (lf 3359031)) (node (lf 4228128799) (lf 14832738501) (lf 13577380161132188794928) (lf 3219847)) (node (lf 88859811120685952352403462) (lf 9076798001593970114710) (lf 8523817079) (lf 117659019165736))) (node (node (node (lf 188423) (lf 126458199326806) (lf 188423) (lf 188423)) (lf 3959840787) (lf 1859683) (lf 14167680482238152966240)) (node (lf 117108257235091) (lf 811075) (lf 16846250155) (lf 3260747)) (node (lf 2214846489) (lf 7583965261) (lf 9445818464107210014928) (lf 10200743943)) (node (lf 10920688686960707141640) (lf 8120868889) (lf 17114783927) (lf 125356540198966))) (node (node (node (lf 92919001325701) (lf 131956831289446) (lf 92919001325701) (lf 92919001325701)) (lf 93696104730989123407855638) (lf 107598678076771388835266596) (lf 3285391)) (node (lf 100615985504407) (lf 1026932878448541828) (lf 131957302051044) (lf 3424613)) (node (lf 11476967587) (lf 6107603027) (lf 811059) (lf 15301927012)) (node (lf 3959808043) (lf 16846151899) (lf 8389615723) (lf 16643981370))) (node (node (lf 1302663) (lf 1405189058262794264) (lf 131407277777063) (lf 3227927)) (node (lf 720660063086346376) (lf 1695949) (lf 140203907735787) (lf 3408241)) (node (lf 15369281699) (lf 1098999269653364932) (lf 1728691) (lf 116558433779736)) (node (lf 7449468971) (lf 123160135155916) (lf 14020102025498824900700) (lf 16644595832)))) (node (node (node (node (lf 2483200005) (lf 17046683727) (lf 2483200005) (lf 2483200005)) (lf 132503030849705) (lf 123710025212113) (lf 9408965512754617893054)) (node (lf 10134659219) (lf 1564849) (lf 1117020816129425576) (lf 3522871)) (node (lf 6375858207) (lf 14832738445) (lf 132507192107185) (lf 3441021)) (node (lf 100617059377319) (lf 5839167513) (lf 8523800679) (lf 131952670539816))) (node (node (node (lf 1237127) (lf 139652339056726) (lf 1237127) (lf 1237127)) (lf 12282388643) (lf 6913024035) (lf 141304358904033)) (node (lf 14295441557) (lf 1859779) (lf 7315742821) (lf 3277139)) (node (lf 10805829785) (lf 7584096337) (lf 9445818464106941382832) (lf 12214919222)) (node (lf 97318121824421) (lf 991257) (lf 2039929) (lf 12214829110))) (node (node (node (lf 756688309476966532) (lf 136355548954736) (lf 756688309476966532) (lf 756688309476966532)) (lf 105015642841239) (lf 130307497681061) (lf 3490053)) (node (lf 118209782145171) (lf 1035941177349128326) (lf 1957999) (lf 3408231)) (node (lf 12013854883) (lf 102157552558725185994768402) (lf 2007267) (lf 16107233392)) (node (lf 15704899755) (lf 53332555817045) (lf 8523833435) (lf 1695939))) (node (node (lf 1695919) (lf 1564735) (lf 8781695141208057757862) (lf 3473695)) (node (lf 87971199090824) (lf 1794255) (lf 140203907735727) (lf 3539313)) (node (lf 15369281669) (lf 9003002017000365523092) (lf 8121131109) (lf 126454038577176)) (node (lf 11879702695) (lf 69825498701915) (lf 69826438225983) (lf 14227767375))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x21ae1dc83a71065 0x21b61d183bd0ef1 0x139e0c884e708e1 0x21be24781a303a1) (w 0x21c62f385e90611 0x1c6c439c71d0e15 0x17bc43bc5c510eb 0x21ee2ed85ee90f3)) (q (w 0x136c43ec30707f1 0x194438386b490ff 0x1b62440c00105ea 0x194c32848838dfa) (w 0x1c5c33346538002 0x2216000806f0c9e 0x44403181030202 0x12642e44887822a))) (q (q (w 0x1400781809113 0x1a5e39486969117 0x1b4c446c7290db9 0x224634b8708911f) (w 0x172a449c34d0861 0x1c7438d48958b16 0x225e2c688888e37 0x22660a1814b0101)) (q (w 0x196e037865b0cdd 0x169c238855704b1 0x6d40b184668cdf 0x226e10785250a3e) (w 0x17c244ec7010ab1 0xd941bd489f87d6 0x1ca438c48a1816e 0x15642f887011147)))) (q (q (q (w 0x22961b0838c8e03 0x150c453c18d08e1 0x1c3c34d48a98a8e 0x22ae1fe86008d37) (w 0x1c22456c4e50a21 0x1c3c38648af911a 0x22ce11c82669163 0x1c9a45ac70f0e59)) (q (w 0x198c34f47278e52 0x1b8638786e08d3f 0x180445bc7270de9 0x1c6c37b48b98a22) (w 0x22f61b083929177 0x172245fc46106f9 0x1742460c5ad0912 0x15ac12648c3917e))) (q (q (w 0x9a409680e4918b 0x1c5c35948c784ca 0x232603782f50cce 0x1bd2465c2850c09) (w 0x16bc2e548cd8e52 0x234634b868a919f 0x1742469c57508d1 0x16c42e548d5892e)) (q (w 0x2366112853e91af 0x5246dc593105d 0x1b5a46ec7c50e86 0xd9405346d78e1e) (w 0x238605b801491bf 0x238e3a688010101 0x237a3f1c7e30029 0x16d41c848e58172))))) (q (q (q (q (w 0x1114470837c91cf 0x1b52470c58f0ae6 0x23ae37b88e98e3a 0x202476c51708b2) (w 0x21cc36a48ef843a 0x1c8437e86928dab 0x198e331867c8d27 0x20233ec28f04c5)) (q (w 0x8fc1314873824a 0x15ac13548f18336 0x19f633e828f11e7 0x16dc30b48f5833e) (w 0x52407e48f78526 0x23ee21c845491f3 0x17ba47ec6fd0e41 0x17c2349c1f10d26))) (q (q (w 0x13342f748ff8bb6 0x197438849018baa 0x1732481c6d90b8a 0xa6c13349058b12) (w 0x110423249078b6e 0x173c2ad85d09213 0x17462d885cc8b9f 0x1b72485c19f0101)) (q (w 0x5540e946dd919a 0xa5c04048cd83a2 0x1c9c38c490d852a 0x1812488c605121f) (w 0x16dc13349138802 0x245e35982f4922b 0x99a48cc44508cd 0x1394287491b8b7a)))) (q (q (q (w 0x247e11281d2923b 0x24862d1828504ad 0x14fa361c70f0d85 0x1812491c4ff043e) (w 0x9e2492c54f0aa6 0x152c30349278bc2 0x17542f746078c12 0x24a61a285168c13)) (q (w 0x15fc495c43908a1 0x18a42cb85c4925b 0x8a41108080925f 0x24ce14986169263) (w 0x20249ac0bd06f9 0x228c3534937843e 0x24e606b80809147 0x24ee27a844708f5))) (q (q (w 0x163c0be82d308d1 0x24fe1678376927b 0x250624b817d039d 0xaba4a1c8750bdd) (w 0x17224a2c1450446 0x251e2c484930c8a 0x6d24a4c18d0371 0x160c480494b831a)) (q (w 0x11442a885ee9203 0x253e48785f0929b 0x16f4414839d106d 0xe412c49518b76) (w 0x24442f74953806e 0x176c31282850b46 0x169c0c682549223 0x255e06d826892ab)))))) (q (q (q (q (q (w 0x11a418c802905a9 0x24f40be81cf08ce 0x17d42a8845092b3 0x426094810892b7) (w 0x4a60c4828104a9 0x195e17a86570d6d 0x72a35bc19b04c9 0x122c23340f381e6)) (q (w 0x257e2cc885c92bb 0x4224b0c0db04cd 0xb1c22c40a18142 0x258e06d83928213) (w 0x1a324b2c439089d 0x1ad417a496791d2 0x25a62ce87c08d6b 0x6ea4b5c0df04d1))) (q (q (w 0x121c233496d91a2 0x25c60d1826492df 0x1a3a4b9c0d5014d 0xc441bb465d8cba) (w 0x1a3e2b7855d086a 0x1a3a4bac27f055d 0x10e4237468f8292 0x1ba4bcc2db12ef)) (q (w 0x130c2f746678cce 0x191c2e5497b8b06 0x1b6647e86d892fb 0x11a247ec2db08e5) (w 0x16a412b497f892e 0x66c4634981819a 0x261645d85169307 0xb1c4b249878bde)))) (q (q (q (w 0x324063888492cb 0x194405580008193 0x1b6422846518e0e 0x154c2ab85f51313) (w 0x1594132498b8b06 0xde42b08380931b 0xe062bb837c86f3 0x12124c7c593049a)) (q (w 0x156c12649918ae6 0x264e13182670382 0x9a4133820710e5 0x26562b4837690e7) (w 0x10e44a5896708a1 0x1ae635c82f49297 0x176c4cbc3e90be1 0x9407a805a9333))) (q (q (w 0xd9c20c40f5810e 0x11ea4cdc393072a 0x24cec5b309f6 0x1812326c7150c9a) (w 0x142a4cfc5d50c4e 0x21c24d0c4410886 0x11044ce47c58f8a 0xfec17d83f490e3)) (q (w 0xfee220847a87eb 0x17124cec0450371 0xcfc28b49a38c5e 0x1334264884e934b) (w 0xcc4195853e934f 0x21f617e887c9353 0x186e30e85650c35 0x23ba30ec0590125))))) (q (q (q (q (w 0x15bc30a48ef8446 0x26b613f89549357 0x1ebc3c988110c36 0x2024d7c331065e) (w 0x257a4d8c291051e 0xf341c6495f8b2e 0x137c30149b3879e 0x242a4dbc27f136b)) (q (w 0x242e133826501ae 0x9e24dcc02908d1 0x3541c849bb83b6 0x26fe0628258937b) (w 0x1f324e0c5d50c09 0x10063e787db0802 0x270e2cd859d0f65 0x27161d783b70ef5))) (q (q (w 0x11ca4b4c59712d1 0x1bbc3354387870e 0x271e06280f88cd7 0x272617b82ff07f1) (w 0xe524e5c5d50be1 0x10ca1c7c38f0ad2 0x185a1cac32f0656 0x1cc14e49cd8a02)) (q (w 0x1c5434049cf80ea 0x14e2332c06f0cca 0x15e2340c64109f6 0xc7429e415f82be) (w 0x21d42f649d18626 0x18bc2ea892f13a7 0x275e06d838e93ab 0x2766317862310c5)))) (q (q (q (w 0x276e1e883cd0c31 0x99a4eec5710c31 0x1de24efc5bd01c2 0xe324f0c39d076e) (w 0xac03349e387fa 0x16430e80ff063e 0xc7e39387088057 0x13bc35987170dd1)) (q (w 0x1ca444e42f585ea 0x1ace293861a8c3b 0x58244ec0df04cd 0x1ca435349e5888a) (w 0x1ab635886ac8d4f 0x1c3638688b50c05 0x245ac42d1011 0x3343e6464f8c9e))) (q (q (w 0x27a60d0820c93cf 0x11c2335c66b00dd 0x27b627289eb8872 0x27be1498641055d) (w 0x22d6197832b1169 0x17a07ac03d01e9 0x1624460405f807a 0xb7e15d82de9183)) (q (w 0xb72285c3310a15 0xcbc20b42dd8576 0x106e197841a882f 0xb5a284c3310a11) (w 0xcbc20c42d78572 0x6c602081b08833 0x141a0d6c0410359 0x1040d745078662))))))) (q (q (q (q (q (q (w 0x39e01f80e6835f 0x3a2071c03f01c5 0xfc07240e9807e 0xd3e195834e81cb) (w 0x16a1a8c32b06a1 0xf402e405b807a 0xb5615c82d480bb 0x22ca4f8c58b119d)) (q (w 0xcc44d048b38b62 0x27ce2c585cc9343 0x1012067c037019d 0xca42794405864e) (w 0x13be19484ee89e7 0xd7a278c32909e1 0xe40ca435f856a 0x64e01c8192832b))) (q (q (w 0x23520cbc039032d 0x15fc47d48d58b12 0x2486117892091f7 0x1a3a273c5a709cd) (w 0x161c084468f87e2 0x268e2be89a28213 0x23824fac58b117d 0xca417a48e1857e)) (q (w 0x27562be89d485eb 0x3224acc00912b1 0x19640004037806e 0x632a80008193) (w 0x8a32ac65f0045 0x19a403740238cc2 0x1be336806e8cb3 0x48204ec6710139)))) (q (q (q (w 0x1a140a941218cfe 0x197e35e830e82a7 0xd7a187c6bb061d 0x1b041af46618d7e) (w 0xf2e36283ca86bf 0x1562255c6e70955 0x1c142ac46698e06 0x276394809c8ab3)) (q (w 0xf2a0a9c72902a5 0x1bf437143cb8e52 0x19c637e86fa8cdb 0x1952187c6fd061d) (w 0x1b4432f46558da2 0x19fe38e86a88cbf 0x1a52334c70f0cd1 0x1ac434846858d62))) (q (q (w 0x8e35880228d23 0x193a343c7150d0d 0x1c5c48b464f8e2e 0x19de38386768d2b) (w 0x1a8a344c7070d11 0x1bbc37646a38e0e 0x637780008d53 0x19ea037c6cd00dd)) (q (w 0x1abc064467b8d5e 0xafe15f80148193 0x5215cc2b90029 0xaf400a42f985f2) (w 0xc161828014857b 0x5215dc2bb0029 0x1f7400a43038606 0x1ac63ef80148d5f))))) (q (q (q (q (w 0x5235dc78f0029 0x1fb400a46bd8ffa 0x1b063f380148d7f 0x52362c7ab0029) (w 0x1dc400a46cd8fee 0x1b8e3fd80148da3 0x52373c7eb0029 0x4418440158fe6)) (q (w 0x2600483088023 0xc22009c0130611 0x1d2435843098e8a 0xb7e19682de8d63) (w 0xaea16ec32d05b9 0x1d1c35742bb8086 0xc263a483088d5f 0x1af235dc73b0d75))) (q (q (w 0x1d5c35f46bd8ece 0x1b063a886c08d7f 0x1b12376c74d0fc5 0x1d8c36646c58e7e) (w 0x1b4639c86d08d9b 0x1b9a371c7650dc5 0x1d7c00a46e78eaa 0x1bbe15c837e802b)) (q (w 0x120a37dc0110dd9 0xdf223fc47f0ace 0x11aa241c55d0ade 0x2dc4b946fd8b1e) (w 0x163c22185788e07 0xe442dc82de8e0b 0xefc3bd4707871e 0xefc3bc470f8772)))) (q (q (q (w 0xefc3c34715874e 0x1c761df876a8e2f 0x1b02394c3a31009 0x202239cc6d10756) (w 0x1ca4404473b8772 0x20241de87748e7f 0x15742b7837a8e8b 0x16cc280847a8e8f)) (q (w 0x1d462d182548e9b 0x8aa3aac16d0379 0x12342e3475780e6 0x119c18c82d48ecb) (w 0x1224220876788d2 0x16b42d788368ee3 0x1eae10b85168f1f 0x22123eec185006d))) (q (q (w 0x4436647df83ae 0x1b2c20247e38026 0x6260c487dc8fcf 0x237237dc0130df5) (w 0x9523eec0130022 0x8bc13689210312 0x23223f5c2850b46 0x1840f843398672)) (q (w 0x31c04e47ed842a 0x11c0dc409d86b2 0x76421f8152808f 0xd664c8839682a7) (w 0x1fce1ff84031191 0x1f723f1c0090fc5 0x10e423947dd8012 0x180a3fbc5a7031a)))))) (q (q (q (q (q (w 0x244a3fdc59f09ca 0xcd43f947fd8b42 0x80428343418682 0x131419f88ec8403) (w 0x17843fd4885842e 0x244e00380c291db 0x1ff248bc16d1069 0x81c0d749738bc2)) (q (w 0x29605285789323 0x27de07084190719 0x6ba4fcc8eb0a21 0x27ee134820702aa) (w 0x4c00480110d89 0x27c07249fd8f5e 0x994134812d13ff 0x280e0b684509403))) (q (q (w 0xe4a502c6db08a9 0x121440849f793ee 0x28261d88842940f 0x144237dc0090df5) (w 0x168441d4a0b916e 0x22e627288b8941b 0x1802507c2890c09 0xff4508c4e50b3e)) (q (w 0x4c00886ba9427 0x137c23e4a158012 0x28563c98a14942f 0x283e2f08403141d) (w 0x286615a82b70c39 0x286e19483270c01 0x45e08b81190c09 0xd5c1ef83ff0795)))) (q (q (q (w 0xd5e10b81ba8233 0x6ea1efc33f0a29 0xafc2bc4a1d80a2 0x8bc3d44a1f857a) (w 0x1440dc4a199432 0x6d400d81ba9443 0x59e0b384508037 0xa36146828b0ccd)) (q (w 0x4c00480110029 0x8540de4a23902a 0x1bee40086fa944b 0x4c00480110dc5) (w 0xa4c1324a27903a 0x214a514c5b70472 0x62412b4a2b8b22 0x6140da418984aa))) (q (q (w 0x10f40b3418582ca 0x254e4a9873c82cf 0x1c6c516c4c90bdd 0x24561498914945f) (w 0x180a518c4e30c05 0x6a423e4a33850a 0x194a51ac5bb0892 0x185235ac6b5087a)) (q (w 0x4a251bc4f70bce 0x7cc17a4129845e 0x227e2ed889e9473 0x101427786a90d95) (w 0x28f62be89969477 0x280a51fc6e909dd 0x41408c4a418876 0x290e38d85f08233))))) (q (q (q (q (w 0xdae1b5823d0af1 0x291614182810cb1 0x291e08081370221 0x292611e823b0d99) (w 0x210a525c2390499 0x16c44be4a4d92fa 0x132410b898692fb 0x171e2d785c6949f)) (q (w 0x280a528c2090359 0x22ec2874a53899a 0x1c842f74a558bde 0x294c2668a579106) (w 0x296e45d851094b3 0x140c30b4a5d8c12 0x22de45b850e8a07 0x102c4524a5f8c02))) (q (q (w 0x193a531c5b514c3 0x252a118c2310466 0x29960b68217098a 0x299e11f82410571) (w 0x29a62de80db1179 0x29ae1ad835d1101 0x2902536c23904d1 0x6ac49c4a41897e)) (q (w 0x24e64d8826504ce 0x29be24183170e8d 0xb5a538c0a301d1 0x29d61bd8a738066) (w 0x38a53bc66d0d39 0x27ec4594a798246 0x29ee2c685ca93f7 0x16344674a7d8b62)))) (q (q (q (w 0x2a06236849c94ff 0x992541ca7f1079 0x15844674a858472 0x89c49b4a87871a) (w 0x24de2b0838c844f 0x1c7a544c5af1149 0x176c3df4a8b8cd2 0xb4c15c4a8d8f4e)) (q (w 0x2a4624985ce951f 0x13243ea8a938c8a 0x15f43ec4a958fb2 0x2a6632388c2952f) (w 0x5dc46e83651185 0x15ec54b87d702fe 0x1f4c20088b89187 0x85c48285ad0b5e))) (q (q (w 0x191454a87db0faa 0x230c31089f50c7a 0x15ec2a285431532 0x5ec3c58a970fae) (w 0x5fc0bb88dd06ca 0x3141fe87068803 0x2a5622084809187 0x263c11e823b151d)) (q (w 0x10043a18a8f849a 0x160c3ec44018af6 0x10062008a998fa2 0x2a6e3e585850fb1) (w 0xea43e644018802 0x2fc3b685cd0b5e 0x15ec3ec85850f96 0x159c4824a9d8802)))))))) (q (q (q (q (q (q (q (w 0x125c54c4a9f88ce 0x8ec4c14a99953a 0x2a5e54b87d69307 0x191c2e34a999532) (w 0xea43eb87cf0f9a 0x171e2bd83bf0776 0x139412c8a7708e1 0x1f3413680cd031a)) (q (w 0x16bc3ed87a70fa6 0x150c2d585b10b5a 0x2a643c585490a8e 0x2a6c05f8400953b) (w 0x1f322e3c5c70eda 0x2234544846f05b6 0x144445c86f507fa 0x189427284c9042e))) (q (q (w 0x1f2c2a385450a86 0x2a6654c878b0b0a 0x15ec54dc63d0b95 0x100405f876d153a) (w 0x2a643ed85850f96 0x124c3e982df0faa 0x1f642c187d10912 0x100654b85c70e86)) (q (w 0x106a2e3c4990fa9 0x18b448e4a97824e 0x141e14a8506923b 0x172236ec6dd08dd) (w 0xb5254cc5ad0922 0xd1419c4a9d806a 0x29a423c826a8673 0xeb43b687cb01b6)))) (q (q (q (w 0xa407d43458776 0x2a8e05e837d1543 0x113a552c0c5071d 0x177c4644aa78586) (w 0x2aae1b083769553 0xdea554c5dd1551 0x2abe1b08aad817e 0x3f407f809f01d1)) (q (w 0x2a7654e84649563 0x266c2bb813113bd 0x38a4cdc38f0726 0xe340978ab3813e) (w 0xb7c4cd4ab58726 0x1d0c46b897d0c7a 0xe4a55bc5b10f92 0x1d0c55b856105be))) (q (q (w 0x27741334ab78b62 0x2ae6160844e93bb 0x258a55dc0bf131d 0xb7a55ec5730ace) (w 0x266c2b185cd068a 0x1f243a180db04ce 0x1f3a1a2c7cf0b62 0xdda4cdc6470776)) (q (w 0x122417d83cd05ae 0x2adc55182910832 0x36c1a285cd0722 0x1f2c3e6858b06c2) (w 0x1db42d883ad0742 0x191c3e7863d1336 0x16842728978868b 0x167c272897692f3))))) (q (q (q (q (w 0x15dc30682669337 0x183606d8963071e 0x295255bc4c3130d 0x1f5255fc4c309ca) (w 0x13243ec4ac18c8a 0x2b1619f891c9587 0x2b1e27484e31191 0x1722564c6250c11)) (q (w 0x17da565c5890926 0x125c2e44985930a 0x48c09389dc959b 0x15c4097890693bb) (w 0x24c429289330c36 0xfc43e245258526 0x24ce2d88894920f 0x2612567c2171309))) (q (q (w 0x2b4e19f8ad187d2 0x29ea56ac33f149d 0x2ab21a2c5b1068a 0x106c2194aad8b16) (w 0xa402e80730116 0xfbc05f80ff06fa 0x22542b485ab155a 0xe0c0d986470292)) (q (w 0xe843e74aad8b16 0x2b6631e889495af 0x2ab456b4adb8b56 0x2412556c39b0f96) (w 0x173a56bc5ad0912 0x29fc3e64add8c8a 0x1fca56fc647155a 0x18041ef828b0436)))) (q (q (q (w 0x131c39386710ff6 0x295438c8721097a 0x175419f85a70be2 0x1f5431e87db09ca) (w 0x1f1c24484930fa6 0x1e9c20087410f86 0x16bc2e68621068a 0x1f3456f87cf07d2)) (q (w 0x2b3a10dc7d9155a 0x1884200833f0986 0x1f641f4821b0fa2 0x2b043b68adf0f9e) (w 0x1f342d78a7b0b1a 0x1d9210dc76d155a 0x17642f8428b8b5a 0xcfc561891c868b))) (q (q (w 0x191432387d50f9e 0x1f444cd87d4897b 0x12f42e788d50932 0x16bc3e987cd05b6) (w 0x12443e947418b5a 0x1d042e585cd097a 0x11140d844bd8b1a 0x125c48247418882)) (q (w 0x18942e385ce8ecb 0x12f22e3c7d90c42 0x1c64390888d0ce2 0x1f1e24c8adc897b) (w 0x18223f9cac30faa 0x1f6c2e387f3097a 0x172a25ec7d90802 0x171e2c685ab0c76)))))) (q (q (q (q (q (w 0x18e62d58639112d 0x1fce2d5858d1535 0x86e10d878b097a 0x17ba25ec6470b9d) (w 0x282c301478b8e36 0x24161e68418912f 0x22f455a812f06f6 0xd842c585af1512)) (q (w 0x38c0968618923b 0xe341c7856f06d2 0x29dc2394a0b8816 0x2ab632388ce9537) (w 0x2ab43e783bb0435 0x4bc0714ac18f9a 0xea42c68ac09587 0xb7c48e421b8436))) (q (q (w 0x27c42e6863d0922 0x1f4248ec58b0b5e 0x12642e74ac1899a 0x175c26085ee959f) (w 0x2b7e1b0837a8baf 0x13243ea4ae18b16 0x86c1d987d695c7 0x102c16f88a495cb)) (q (w 0xe9c3e64ae78b6a 0x1f2c2368ae715d3 0x1f3c31187db15ca 0x1d0c10d87d70c62) (w 0x2bae0cf8a8495cf 0x1a3c3e683ab0ed9 0x186c30b840b0f8a 0x13ec10d87d70f92)))) (q (q (q (w 0x102c574468f8b66 0x18523e2c21b0fae 0x22643e28893120e 0x16cc3478295121a) (w 0x1f2c57387d309f6 0x18843e4874315ca 0x18bc3ea86310f9e 0x86c3eb86230fb6)) (q (w 0x6342ab84708d1f 0x16642e2474392aa 0x102c31f86148f8b 0x21c624388709127) (w 0xf344ed85070c29 0x226606880f68a0f 0x241e27a844708f9 0xe32572c2250399))) (q (q (w 0x1a2432c4ae78b6a 0x3fc09180fa95d3 0x1b5636a845095db 0x24e2577c8750c11) (w 0xf841a249398b76 0x2bc64c48900868b 0x26c404080d704d5 0x1ad2135c223043a)) (q (w 0x60c0e546b58876 0x16d44d5839695e7 0x26ae196832f0662 0x816102820702c1) (w 0x1202131c8f304c5 0x11040be81750576 0x25ae120896a91e7 0x73a4cbc5d5132d))))) (q (q (q (q (w 0xaea57ac1cd0112 0x243c4e04af7847e 0x3e401280fc95f3 0x2bf602e80fc95f7) (w 0x2bfe11f81a904d1 0x2c0622384f50909 0x1822581c0dd04cd 0x972582c5830986)) (q (w 0x27aa583c22f050a 0x2c262728719111a 0x1852585c71b1201 0x202586c331065e) (w 0x2c22581c9b11606 0x2c0a584c5ed0b3e 0x161444f4b038482 0x20aa587c71b113f))) (q (q (w 0x19144224b118c8a 0x18f432288629627 0x27b62cf89ec962b 0x2c2626185d51611) (w 0x24aa128c2510ff5 0x185a58bc5830986 0x240258cc29509fe 0x2c6e58b86d70e3e)) (q (w 0xdec1bb80b90571 0x2c7e14288ec963b 0x2972590c6451071 0x1502591c5830986) (w 0x5f40e94b258632 0x2ca60d18268964f 0x15162fb85450be5 0x7422f9c23f0d6d)))) (q (q (q (w 0x2c5a2fbc1cd004e 0x9a235bc4c314ae 0xb5a020c03f0082 0x2cae1be837b062e) (w 0x113c596c6d90a89 0xdf41bd82c107ba 0x5cc0bc82bc965f 0x2cc42bb824c9663)) (q (w 0x16245664b3386ca 0xf8c5968964959b 0x161c4b24b358b06 0x169c54d825c92cb) (w 0xc54047834e9537 0xb5259bc5390a7e 0x4b41324b398066 0xb24440426984d2))) (q (q (w 0x234c1264b3b8586 0x23f2469c0250052 0x940e948fd8872 0x2cf62c681791496) (w 0x2cfe1b480df072d 0x27ca4c1c00f1305 0x2c2c3954b418b5e 0x11240ce847c9617)) (q (w 0x2d1648788ec9687 0xdda5a3c4ad09b1 0xbec1e68ae114e6 0x88c02a81d294e7) (w 0x2d262bb838c80ab 0x2d2e57a805b039d 0x2d364d889df0101 0xb725a7c2a304cd))))))) (q (q (q (q (q (q (w 0x10446342dd8086 0x2a562458a94918f 0x2d4626282130a21 0x2a560d185bb1529) (w 0x119a5a9c2410d99 0x20b25aac5670ab6 0xeb43c1883b14d2 0x20ea5abc3bb0742)) (q (w 0x1af25acc82d06c2 0x2d6e41080130022 0x3e407d808700b9 0x2e445f824c96bb) (w 0x156c2b586470b9e 0x22fe2d586bd0ad2 0x15a42ad80b91655 0x22fe45f85ab0d7a))) (q (q (w 0x1cc02c80e901f9 0x2ae655c837696bf 0x16ac2d783a9107d 0x1e1c05f8b2a96c3) (w 0x16ac2b4855b16c2 0x2fc1d4878696c3 0x15ac5b08177049a 0x16ac2d7883f0ab6)) (q (w 0x1b642fa48bf917e 0x22fc1d0884a96c3 0x22fe2d585af107e 0x23125b1c6330a89) (w 0x4b407348c58ab6 0xd4018837c96cb 0xc645f85690ab6 0x156c2b580c10499)))) (q (q (q (w 0x3a2018c031117e 0x5e412648bf95da 0x6c25b4c0bb16cf 0x15c4a081d303fe) (w 0x156c2b387669283 0xc41cd883096d7 0xc62d585af107e 0x106a5b6c09f01f9)) (q (w 0x245ad4b6f879a 0x86c3eb4b5b9042 0xb7e02182de8faf 0x1f723f1c8190fc5) (w 0x111c3a647dd8f92 0x2dc62c68a4a8e9b 0x2cfa589c6471625 0x16f44b54b3f8b7a))) (q (q (w 0x1c0e1b4870292d7 0x258a4b7c44112dd 0x16d444949638b7a 0x2c663208b189127) (w 0x2d1a583c5a3160d 0x8cc04e4b478a3e 0x54e11a8152813b 0x294a08cc5e50231)) (q (w 0xa6c4ee45e58b06 0x260e006898293bb 0x2c6a479c48b11e5 0x1044394a538c4a) (w 0x21ce2de89f68083 0x29324fbc58f151d 0xad45354a4d8f1e 0x2a3e0058b0294d7))))) (q (q (q (q (w 0x2c22581c5931639 0x160c35b4b098b06 0x2c6e3128b228d6f 0x296252ec62514b9) (w 0x167c45c4a598b06 0x1d0e2d387429173 0xce255bc583156d 0xca456343398646)) (q (w 0x141e1838506958f 0x2cea1a0c3270681 0x14cc2924b1d8562 0x62613681888a4b) (w 0x1372591c583165d 0x1f7226bc4d705fa 0x27226ec5e70bd2 0x16dc4ee409d815a))) (q (q (w 0x1dc62c48770815b 0x141a4eec6251611 0x5b444245078bd2 0x14962db8524910b) (w 0x285a584c05901ed 0x140714a178306 0x229455a812f1656 0x24944aa4b2f86c2)) (q (w 0x2dce205842e9677 0x2dd626a84d3144d 0x287c18283030bd5 0x27264e488b496ef) (w 0x119a4dec3691379 0xc5c16a4b7989a6 0x15b430c4b7b88d6 0x1be03786f096fb)))) (q (q (q (w 0x160c266816d0d25 0x134c27b853c8d27 0x14fc18a85388de3 0x161c1638884862b) (w 0x27e627289f8910b 0x22c4228854d1345 0xa143a84b7f8dae 0x2a662c68a988ea3)) (q (w 0x1ff25c0c4c308b1 0x130c43247fd8baa 0x24ba5c1c85110be 0xb644f14aef95de) (w 0x2234393899b1422 0x155c2a6825493c7 0x7ec0f981b6970b 0x96c2a7825283e7))) (q (q (w 0x96e4fc892a84a7 0x153e2c28583104d 0x17124fcc361105d 0x8bc31187511122) (w 0xd662dc8358970f 0x26a25c4c5b31619 0x2c324d4c495044a 0x5ec5724b8b8b6e)) (q (w 0x16b41fd4b8d892a 0x26a21fdc32d0662 0xc0417b84db0c8a 0x11ec0d84b8f902a) (w 0xcc42ba82390476 0x24b25c8c32d00fe 0x136a481c57f1206 0x205418082f71352)))))) (q (q (q (q (q (w 0x2e4e324873a9353 0x20725cac0bf13ed 0x21c44084b978afa 0xcb42cb85991042) (w 0x20645c989a890e3 0x26a63c98815171e 0x229204bc09704b1 0x20144008b8f8b7a)) (q (w 0x2e6e149861a9733 0xcbc19886231042 0xbdc2ed87dc973b 0x136a5cfc2ff0602) (w 0x2e8618082f7089a 0x20545d08a931019 0x175413788789743 0x5241ca4ba38c46))) (q (q (w 0x2e944eb873e974b 0x1ebc43c82730eea 0x1754196832f1746 0x2e943ba4ba38c46) (w 0x2ea61d5873f174f 0x1cfa5d1c8711745 0xcc4220847b0b72 0x29a43d74bab865a)) (q (w 0xe8c13788050e8a 0x17bc38f88b10f8a 0x2eac40883af1002 0xcb45d186491012) (w 0x20225d1c6230baa 0x9bc43c8631072a 0xa9414985db0f5e 0x190429f861b0f92)))) (q (q (q (w 0xcbc1988ba31042 0x205440e88710656 0x20645cb89a90976 0xbdc26d48719742) (w 0x21c64388ba38602 0x250e5ce8b9f1285 0x17145d5c273174d 0xcc45cd49439286)) (q (w 0x2e744a14bad865e 0x250e5d688210b2e 0x1f225d5cbab0f89 0x26be3d789af045e) (w 0x9542b681830909 0x20142da8a0a975f 0x15b413084849417 0x201430d8b8b1356))) (q (q (w 0x166c41088110f5e 0x16542cb85990b3a 0x26ae196832f0662 0x2e2e4d58b9f10f1) (w 0x1c6c2fa83dd0855 0x26bc3e486990bb6 0x18c45ce88211012 0xcac1978b8b0c46)) (q (w 0x1ebc4a1873a9717 0x20745c5894384de 0x21c42948ba3090e 0x6cc5d08819172e) (w 0x21c640a84bb1352 0xebc4008a690e51 0x250c32487299012 0x9bc3d78815065a))))) (q (q (q (q (w 0x290a4a1c2730eea 0x2eac218870b07ba 0x1cec195832f0292 0x133440684871022) (w 0x250c5cf8815173a 0x1ebc1398775103a 0xcb4394473b84de 0x250e38d89ca8e53)) (q (w 0x1dd439d86490e51 0x205413782730f5e 0x1ca43248ba48e77 0xedc5cc49a9902a) (w 0x290e196832f0756 0xcc45c5c6411735 0x290c3ba4b99865e 0xd6440849a99352))) (q (q (w 0x25540c180c5100a 0xa145c3892112e6 0x1a5c196832f0662 0x18c42e287090e4e) (w 0x2eba1acc22f0b3a 0x26bc2d98b0d04fe 0xd6441086410c36 0xcb41978331045e)) (q (w 0x171438486970366 0x1f743d7859d0c62 0x205417f830105ee 0xd6640c89a90e76) (w 0x20723a8c22f0ea1 0x2e1c3ee435986b2 0x167417f830105ee 0x224c1d388048fbb)))) (q (q (q (w 0x20440c687dd1042 0x224e3d78331090e 0x208431188770c11 0x5b44a588111712) (w 0x1674449880d099a 0x224e10786490f5e 0xcc40c1818d140d 0x252e2b2856d065a)) (q (w 0x208430d82a50729 0xcc4449894b0fba 0x207432487af065e 0xd6440486490a7a) (w 0xcac198873b1352 0xa9640c8871102a 0x14f21acc0db072d 0xa943c982251726))) (q (q (w 0x21c440a832b0662 0x63412942a59032 0xe5e59f8804872b 0x2582394c7290e89) (w 0x16f4132473b8b7a 0xebc45288008e8b 0x2024196832f0e7e 0x14dc155853a8fbb)) (q (w 0xcac4388815054a 0xa9640c8b970662 0xcc424986450a6d 0xa9443888150656) (w 0x296431388209127 0x12643c98b99173e 0x14dc24688110872 0xcc419588710c8a))))))))) (q (q (q (q (q (q (q (q (w 0x224c40682a5102a 0x163446788049297 0x169c0c6847305b6 0x1b4c446894b0f5e) (w 0x123440884390bca 0x12643c98893101a 0xcac43886450a6e 0x207440a82a50662)) (q (w 0x16bc49b8aac90e3 0x2012449c32d065e 0x202444989378752 0x20245d382a510e2) (w 0xa9440a864510e2 0xfee24483fa854b 0x16bc196832f150d 0x5760ae81ac8913))) (q (q (w 0x205612c88d10371 0x122624483a11009 0x12262448ba51011 0x1dd42c688cf126d) (w 0x160c56a44898912 0x281a449c80d10e3 0x60435b815502b6 0xa941968331101a)) (q (w 0x22b4408493782c6 0x19c444982a507f6 0x13241f485450e42 0x202431082a5042e) (w 0x208440e85d50c8e 0xaf21fdc4890c7a 0x5dc0bf848986ca 0x2fc4f989f713ea)))) (q (q (q (w 0x1cfc2da87dc9127 0x1f7605f837c8e7f 0xd620cbcae9032d 0x41a1acc32d065e) (w 0xe5a456c2ff00fa 0xcbc2ce87af0b36 0xe744004397865a 0x2cfc46f894b900a)) (q (w 0x1dd43d780d3016a 0x132443c827304de 0xcbc11e87c90bb6 0x2074317857d065a) (w 0x20641cb88ad054a 0xfb42a2439787f6 0xd644a544c7898e 0x9cc3ba855b0b26))) (q (q (w 0xfec40c826f0f5e 0x10740a489c886b3 0x1164160872906fa 0x58c36b82730eea) (w 0x17bc38f8359049a 0x15f4152862f0992 0x1ebc11c881d173e 0x22b61fd881904de)) (q (w 0x252e0bf81770d61 0xd6412688ad101a 0x9bc3d78239072e 0x3fa1acc3fb1032) (w 0x24dc01387290292 0x15842b4824d1296 0xa9431781b306b2 0x2e7c1398775072e))))) (q (q (q (q (w 0x9bc3d78239103a 0x12121acc3fb1032 0x554495881112a2 0xcb4198816302b6) (w 0x1b5c1cb80bb0d62 0x15f426185ed0e3e 0xfac13787af173e 0x1dd41ac80bf1002)) (q (w 0x206440e862f04e6 0x5820adc2a507f6 0x24ac21b88110352 0x56c0ef816d14b2) (w 0x130c2f6871f0dae 0xa94317857d00fe 0x9bc3d78239173e 0xfac1cb80bb0d62))) (q (q (w 0x1dd41ac80bf1002 0xc041fd881904e6 0xb54235407f903a 0x20340bb844509b2) (w 0x1ac4152850d00fe 0xd6405f83970176 0xfec40c82730eea 0xd6412582f70602)) (q (w 0x2084151861e80ff 0x21e457785951356 0x15f419783310992 0xa941fd88190c5e) (w 0x56e40e8b9f00fe 0x17ac5d686430e51 0xfec40c82ff0602 0x176c516415b82b6)))) (q (q (q (w 0x18bc2be87c90497 0x16744d1870b0e36 0xa9403f815b0f5e 0x1fe40e83fb1032) (w 0x8f45c889590d61 0x125c12685750476 0x56e03f879302f6 0x173203fc07f0f25)) (q (w 0xcb4248847b0abe 0xcc603f83310b5a 0x2a121acc7f31041 0x60c13f87af0b62) (w 0x1f244f587fb050a 0x182438c888d0e4e 0x18942ea84c30b06 0x20441ac84e50b3e))) (q (q (w 0x2dda1cbc2a50662 0x8e404f82ab167a 0xa143d788b30be6 0x1f242fc874904fe) (w 0x15121fdc07f0b1a 0x12ec54f45f387d2 0x1fec395871b0be6 0x2b34323880907f6)) (q (w 0x1634198881102b6 0xa941ac86250baa 0xe5c406817b092e 0x13645aa415b80fe) (w 0x203424b817b02b6 0x143418082f7072e 0x17ca0adc07f054a 0xcc6395871b0992)))))) (q (q (q (q (q (w 0xd664bc888f12c9 0xe0c0ad8ba91031 0x139412889ea872f 0x16e42de88110f5e) (w 0x1c9c458892f071a 0x240438c871f111a 0x18bc2be832d065e 0x20642cb85d5054a)) (q (w 0xe5c402836102b6 0xe3c55989f684a3 0x2e54196807d065e 0x93c3a4807f02f6) (w 0x111406082be80fb 0x2cfc11c8579049a 0x17ac03e87af0b7a 0xbfc180832f02f6))) (q (q (w 0x17e403f8749065a 0x944406858f06c2 0x1f64008397100a 0xcac19781490861) (w 0x1f41db877484a3 0x2022180c15b1032 0xbdc1fc8251075e 0xdb40ad881905fe)) (q (w 0xab403ec07d0602 0x290c13887ae84a3 0xd940b982bc85ff 0x15c16b8b2b131e) (w 0x27242c980bf01fe 0xf744ea82ff0eea 0x1d2417b8251116a 0x1f4325841d00fe)))) (q (q (q (w 0x2034261850d0bf2 0x946152815b1032 0x1dd40ad83bf1031 0x10741b689c885ef) (w 0x17e403e864b0292 0xbdc152850d02b6 0x1f45ca880080fb 0xbdc128874902f6)) (q (w 0xe5c505407d80fe 0x1cfc3218ba5175a 0x20840ad8819065a 0x143a03ec81d00fa) (w 0x173203fc96511d6 0x280a0adc4910b5a 0x9462a68543098a 0x1742152c3d70af1))) (q (q (w 0x2440e842f78922 0x25645a540918116 0xdea17fc44111e6 0xbfa180c3770066) (w 0x1f404042ff8916 0xcae03e89308103 0x242a020c07d0081 0x1f4486432d80fa)) (q (w 0xe5e03e89b0865f 0x42009c07d0025 0x1f4004401180fa 0x89e03e82268013) (w 0x14921fdc07d1271 0x1f45a6452580fa 0x187e03e8a8e8be7 0x23ba135c07d04d5))))) (q (q (q (q (w 0x12dc0b0407d80fa 0x1ca6561838c8d63 0x1cfe1b08b2f0725 0x1d262d385a50f65) (w 0x20da3bac5a51065 0x13ec23e47938752 0x1f260aa81ac8f5f 0x212a400c5a70f69)) (q (w 0xe4a402c6470c7a 0x2d4a404c03f0086 0x6a4463480d847e 0x206622285789023) (w 0xc2400880130571 0x1b02167c2d3059e 0x207600480110026 0x15e2410c24115ed))) (q (q (w 0xb3c23448ad86d2 0x12042fb88209167 0x219a45ac5750346 0x257c43348eb92d2) (w 0x23ce16e848491df 0x994120856305fd 0x227436642ff8346 0x124416f490b901a)) (q (w 0x167c2d187b88923 0x24c652d85ee921b 0x208a029c05301fd 0x24e61d689378742) (w 0x12024a5c705059d 0x89c43749518352 0x4400986be92bf 0x16404049618012)))) (q (q (q (w 0x25a607c80ff01b2 0x1b324b9c0110da1 0x18524d4c17d02ea 0x1f8a4d5c5e90822) (w 0x2caa4d7c4d509a6 0x27261be89b18052 0x27560a2813f0101 0x203436681a904c9)) (q (w 0x27362f389cc93eb 0x24d2135c1a304d5 0x6ac33e493585a6 0x163c49a4a0793aa) (w 0x65e01c8196926b 0x25ce004801312e5 0x36c5348afb1041 0x29a455182ba9417))) (q (q (w 0x28344334a2d81b6 0x2e40608a1e941b 0x204600788109487 0x2caa4a8c44912a1) (w 0x296e2c9824d02f2 0x2a1e0b981790d99 0x1bb2547c07300b9 0x9c5474a9f816a)) (q (w 0x2d405d86cc951f 0x2ace013805c9547 0x2bfa326c64d0ce5 0x161c42846738b76) (w 0x26464c88a6c9587 0x29b60bf81770dcd 0x932377c2bd0ddd 0x15fc4294ad58176))))))) (q (q (q (q (q (q (w 0x5e43764aef8afa 0x5e43734af782e6 0x19b42ac4aff82e6 0x1ba637484f08ab3) (w 0x20862bb882112c5 0x3ec07c80870081 0x1792020c5bd01b6 0x19cc5514b0d8872)) (q (w 0x2cbe11c80db0082 0x1b9a59ec1d502c1 0x9fc3024b3f816a 0xf407d4b4d87fa) (w 0x2d406980fa96a7 0xe8c1cc882c9713 0x2cc415c837c9723 0x9345b4803f02e6))) (q (q (w 0x2da605f859301f6 0x2e4e2c0857f104d 0x5cc0bd84891655 0xf405f8593049a) (w 0x2e245b4448980ae 0x1f6a5c4c2390912 0xd41be4b979332 0x2b0c4164b999656)) (q (w 0x23ee16388fa9587 0x1aea362c17f0d89 0x2cea35dc17f02ee 0xe1a59dc6970e4e) (w 0x63459d8395170a 0x29421c3c88d0d2e 0x2946240847b02aa 0x1b12017c02f05ad)))) (q (q (q (w 0x63447e46c582ee 0x2d262b58b48970b 0x2e6e0bb817f0d99 0x1d425cec5e10fad) (w 0x6344f54b9f831a 0x19bc16c8aa493d7 0x180a552c18d08ea 0x1efa554cac71552)) (q (w 0x196a5d0c7bd0afa 0x13bc17a86f30676 0x230c30243398672 0x114c2a384588677) (w 0x11660b1899c88a7 0x2a241c9812f1209 0x1bce2d78ae105be 0x3542e684910725))) (q (q (w 0x181a461c5af06d2 0x2aaa303c329064e 0x5ec52d490594ea 0x2da41b2899d849a) (w 0x2cca52dc0bf0912 0x3241af4a758b26 0x250624b894086bf 0x9322acc4390ab1)) (q (w 0x2502570c23d016a 0x15d41264941800e 0xef44e287769667 0x177c1ff8604938b) (w 0x7e60fc84708bbf 0x11c60b981790da1 0x2da61b480df0721 0x180a48cc1771231))))) (q (q (q (q (w 0x1a5c3938751142e 0x25c62dd8970942f 0x24b235dc17b0d75 0x2e8e48084cd0db2) (w 0x96a5d2ca870f41 0x297212dc16d098a 0x139458d4ba789ca 0xacc15b846e9753)) (q (w 0x2eb60c181b69757 0x2e025d7c1730dc5 0x161416384c314ae 0x2ec602c80fe94af) (w 0x5c402480231409 0xadc227402380c6 0x5440ca40498562 0xac62de895682a3))) (q (q (w 0x21624abc31307f1 0x80c0ae4a058b76 0xbe18d802e82bb 0x2542101c58b02b5) (w 0x16cc4e6431b8b76 0x26ae2da89aa92a3 0x271248cc5911231 0x16f45b449c5883a)) (q (w 0x2c260a28b08939b 0x2d5a3fec6270ff9 0x169447e4b578772 0x23f62c18b808b4b) (w 0x22d2481c5991205 0x8fc40848b58ad6 0x9ae2dd826a9023 0x265a5b4c5a91709)))) (q (q (q (w 0x16f430649978c4e 0x290e2c98a428c1b 0x27d2516c3611459 0x16f448549f58b76) (w 0x1ad615b86b49217 0x2dfa4a6c5831299 0x168c5c34b7f8afa 0x21e62be88789703)) (q (w 0x267217fc5bb05fd 0x16841c3499d8b26 0xce61948338870f 0x2a92011c2c90045) (w 0x181c55445a184de 0x20462dd88108c0f 0x25024f5c5a713d5 0x164c52d494182fa))) (q (q (w 0x2a962618b7e94b7 0x96a554c57d1701 0x9bc1c3425b842e 0x8e0578022870f) (w 0x287a2d0c5a70b41 0x2ca25bfc0090026 0x178450c4b298b76 0x36c3c24b818f86)) (q (w 0x132c2274b85907a 0xec01c84728997 0x2e1e0bc8bae8073 0x2ebe05d817f0499) (w 0x1b42502c5b11409 0x2caa5d9c0c10172 0x5ec4624bb580ae 0x2f40294bb78eca)))))) (q (q (q (q (q (w 0x2eee01a82b89773 0x2bc2221c44316f1 0x20ca578c583099a 0x2ef61dd8b798752) (w 0x21cc17d83cd1209 0x2efe2c583611512 0x1cfe2c585af0e7d 0x24825e0c3011605)) (q (w 0x1c9c34b85e10676 0x285e2d18a168677 0xd425e1c5af1179 0x299c40c4bc58116) (w 0xf5c55583010572 0x2a2443980df079a 0xd844048589117a 0x2e437343d78b62))) (q (q (w 0x135423248098182 0x299e2c9824c90e7 0x130626884c10d71 0x1ae606080b90d99) (w 0x9ea5e3cad705bd 0x17840808403124a 0x15cc2248bc08807 0x6440c780369793)) (q (w 0x1cea01bc25504ae 0xc368418f8472 0x2a7423341918016 0x8d40ec8926953b) (w 0x286c2ea881a846b 0x1f943a788c89437 0x2f2e2c887668e9f 0x1d3a48dc0df1235)))) (q (q (q (w 0x61c0a9474f9006 0x445bf416582ca 0x104c30c41878612 0x21942c488528613) (w 0x2dfe2c688648827 0x1362426c5911099 0xb7c39f4bcd863a 0xb3c439473f8516)) (q (w 0x2276120889c90e7 0x15025e7c0cd1079 0x1bc2784bd189aa 0xb7c530406f8652) (w 0xd0c30344f18b6a 0x5641324607866e 0x12540e9415982aa 0x48c0724a6182f6))) (q (q (w 0x2f5606980f897a7 0x17c42a285db1581 0x2f5e11c8b669583 0x2f660bf81770579) (w 0x2d4a5edc5b314a1 0x22fc07d4b53807e 0x2536266894c917f 0x136a48dc2391235)) (q (w 0x7b25eec2fb060e 0x221c0f6c1d70422 0x1c9433186850fda 0x160c26685db0bea) (w 0x1712108c13b07d2 0x22c636b88b104a2 0x180a3d7c5b30f5d 0x7de143827903ee))))) (q (q (q (q (w 0x1812143c5af0ec9 0x46e144827b0236 0x95413c81831679 0x1a7e11786ad0d3e) (w 0x74a5efc4c90a89 0x24c2168c2d1168e 0xa445f4b478992 0x2f8654585f4917f)) (q (w 0x2c325f1c4450ecd 0xb7c4b14be58db2 0x172c2e78561091a 0x8e44fd4be78b62) (w 0x2fa62ed861c93f7 0x1b72519c5e11465 0x139452e85110a8e 0x7c418584528a8f))) (q (q (w 0x179c281430b899e 0x3bc04f8a788a07 0x26562ad89948dbb 0x29e611e80b91339) (w 0x14fc15789cf069d 0x24aa59bc315166e 0x20aa447c5a5111e 0x132a5f5cb11159e)) (q (w 0xd741ad8a6b163a 0x22542b58a5a86b7 0x364539841886bb 0x16bc24888bd071a) (w 0x2c841438b4106c2 0xd743238b130742 0xd765f5858b15b6 0x2d042d788930939)))) (q (q (q (w 0xe8459044cb8ebe 0x265a265cb130996 0x2c843fe872b0e36 0x160c5898adb10c6) (w 0x3fa535c861109e 0xdf45958029055a 0x29ac1b080bf14e7 0x132e2c584cb15ae)) (q (w 0x2fc1be846113ed 0x15a42d6849d0ebe 0x162c26588950b9e 0x1445f44cb9056) (w 0x2d823afcb2b06fa 0x29ae2f288bf899a 0x15a424980bf0ebd 0x27c444a89330b9e))) (q (q (w 0x1ff25b0c6450b16 0x20ba5f5c6271616 0x2da436f88e9161a 0x2bf657d8afc97db) (w 0x16c43d88bed1045 0x191414588290b5e 0x19143ca858d14f6 0x16bc49b882497db)) (q (w 0x209c2498947097a 0xd742658b6117da 0x40408187de86bb 0x132e2f0827b124e) (w 0x1f7e2c188bf1619 0xb4c0bf8b330df9 0x34c13348bf8b26 0x18cc5ef49378526)))))))) (q (q (q (q (q (q (q (w 0xa4c0c7494787d2 0x123c45a89709667 0x1560be8054916b 0x15120bec44112b9) (w 0x1c6c4ad495d90ea 0x130c227495b91d2 0x5b44a64b618b06 0x224a6c71b11d2)) (q (w 0x25ea5f6c4d309aa 0x228c2f74bef8c5e 0x191424e48a384f6 0x1dfc4f988951126) (w 0x2fc62d8875b0776 0x2fc45c483bb0efd 0xa26144840297e3 0x2fc45f9c3ad1051))) (q (q (w 0x210c2c6897c97e3 0x2644133497d97e2 0x264611c800f01a6 0x2fc64be83b310b1) (w 0x2fc441480bf0081 0x188c43c4bf18472 0x2fde1df885897eb 0x2fc65f8877f12fa)) (q (w 0x2fd2108c16d0421 0xe9c42c4bf9899a 0x2fc441b897d17f7 0x1674138887892fb) (w 0x282620e8a0897e3 0x45224ec49d0b91 0x1a644c041398272 0x27c41d288368b93)))) (q (q (q (w 0x28263228a091052 0x28244218aad0f25 0x176c5fc4a098b1a 0x28245fb4bfd8b3a) (w 0xcbc35982ae9413 0x1ace3248433069a 0x172a5bec56716f9 0x2fde1d0878f8f1e)) (q (w 0xee442c858d0c8a 0xa141cd835c97ff 0x29342e3885d1803 0x25f43dc88590b1a) (w 0x28243bf850d0fa6 0xe9c601cbff1086 0x301e1e683f8980b 0x28ea359c40b0d65))) (q (q (w 0x270430181db020a 0x249c08d81f704f6 0x28ee2ed86a70e4e 0x20a442683dd155d) (w 0x1c6444f89010be2 0x217414286231476 0x15f460288370d66 0x210c0a48c030b3a)) (q (w 0x1434504877f17fe 0x25f43dc822f0eb6 0x1ace3e9885b0bb6 0xcf432f802103e1) (w 0x19ac03183ed0432 0x1b3c0ed80c90d2a 0x8d40fb86c70d96 0x1c9c3428405124e))))) (q (q (q (q (w 0x40408181050d4e 0x228c38c87250e46 0x176c1178ac91222 0x8631282850992) (w 0x15ec2be8a4d10b1 0x203c3f787590042 0x20a416f8a888193 0x293c3ce41f18b0a)) (q (w 0x7c45a08a890922 0x21620f8c85717e6 0xff419c81f10772 0x267c30181db020a) (w 0x100c49381f704f6 0x251c38c86a70e4e 0x243414286250192 0x1ee411787ef0eb2))) (q (q (w 0x215c3e985db12fa 0x32641b885b0d66 0x7c61db84f11051 0xb7c1898a6307f1) (w 0x5245b984330a0e 0x190c20581f10efe 0x16d435983b91086 0x7c641b80c910ba)) (q (w 0x21642c6863d0f1d 0x326064885d03e2 0x1dfa0f8c3dd17bd 0xce606483830f26) (w 0xdf401a84611655 0xd62b58569049a 0x164c32384bd14f6 0xce40648bfb017e)))) (q (q (q (w 0xce41cd88288673 0x243c3fe43398192 0xa1419c8843128e 0x216c3e9897d0f72) (w 0xce606486b310ae 0x3241d187f310b1 0xcf6421833910ba 0x217419e85c717f5)) (q (w 0x272064c0c90672 0x1784465409d8206 0xcf626487aa8673 0x1d7a201c23d11c9) (w 0x12f605f858d14ea 0x1bca278c057164d 0x82c285450786c2 0x171e05f8b528af7))) (q (q (w 0xc00583b30dd9 0x6422e3c5c7001a 0x64600685c7077e 0xe4a2e3c3cd155d) (w 0x252232fc55b0ac2 0xfc32f46b380a2 0x12542a0465f8086 0x134c29b46c7844a)) (q (w 0x197e32f8aac8d9f 0xde2379c3ad0dcd 0x197c3b14759817e 0x2304064465f8322) (w 0x128623684a08eb7 0x322246c48d0191 0x21bc0644487890e 0xb7e23682de8eff)))))) (q (q (q (q (q (w 0x142a24dc46d0935 0x1104064450b88da 0x111e22380c88883 0x32227dc4fb0191) (w 0x1204064447b88f6 0x11f623e80c88903 0x32223fc47f0191 0x11b40d84485890a)) (q (w 0x6be23681ae8363 0x127a2ddc5bb0191 0x122c064449f88da 0x123e24780c88917) (w 0x3222d6c5ad0191 0x16cc06445b98b72 0x68e0d180c88b67 0x322224c4490191))) (q (q (w 0x140406444f589ea 0x141628280c88a03 0x32223bc4770191 0x6a406444fd89fa) (w 0x6760ce80c88353 0x32223cc4790191 0x6ac06441a18342 0x69e0d380c88357)) (q (w 0x3223c7c9e90191 0x28d4064474d8e9a 0x1a0634080c88f27 0x3221fdc3fb0191) (w 0x25bc064479d95ae 0x1ee648380c88f57 0x3223b8c7710191 0x2a6406447d39602)))) (q (q (q (w 0x80e10180c88fdf 0x3223fec8f30191 0x27d4064431b8636 0x20a648480c8901f) (w 0x32241bc9510191 0x11b44774843940e 0x215e4af80c8909b 0x32217fc2ff0191)) (q (w 0x9ac06448119022 0x216659780c884d7 0x322339c6730191 0x11b44a0485b94a2) (w 0x141e236850690bb 0x322437ca950191 0x25c4064415b82b6 0x232e59480c89183))) (q (q (w 0x32217bc2f70191 0xa2c06448e59686 0x23be49d80c88517 0x322479cbc90191) (w 0x1ebc0644907942e 0x22d645a80c88f5f 0x27ea0bec17d0191 0x2f6c064490988da)) (q (w 0x243623689908193 0x80224ec46d0939 0x11b42bd420188da 0x6460c8876288db) (w 0x173c2e58a810b59 0x197c360457b8b1a 0xf447c86d10752 0x340058003007e))))) (q (q (q (q (w 0x1dc47186f3007b 0x2c001807100f2 0x2f0c3604071801a 0x644021803f0742) (w 0xc005803d0dce 0x2252001c071001a 0xa5430d400b8062 0x15f42e2400d89fe)) (q (w 0xe4a01ec5970c46 0x85c288403f8e52 0x1c60ce847e8087 0x2bea03bc60d0b95) (w 0x6b203cc82101b6 0xc040419183fe 0x183600188e08103 0xcb2195c0030655))) (q (q (w 0xc197432d8006 0xe5e0018396865f 0xbe232fc0030e0d 0xc15e42f98006) (w 0xc160018304857b 0xafa181c0030605 0xc15c42bf8006 0x1bce0018a1e8573)) (q (w 0x89a383c00313ed 0xc1fd42278006 0x1496001852487f7 0x17ca394c0031239) (w 0xc58145f38006 0x20860018b308ec7 0x1f2470c00316ed 0xc5ca407d8006)))) (q (q (q (w 0x23e60018a4291c7 0x215a421c0031085 0xc4b448578006 0x247600189d4921f) (w 0x1bba135c00304d5 0xc53a46ef8006 0x25060018bc09277 0xcea479c00311e5)) (q (w 0xc5dd433b8006 0x257e0018bd892a3 0x224a25ec0030979 0xd743c040038006) (w 0x16e42bc489390be 0x16244bf496986c2 0x236046808092df 0xf5c28380031569))) (q (q (w 0x1e021ebc5af06c2 0x2fc07c45078752 0x2d0424888bc92e3 0x171c394497d8b5e) (w 0x1fcc0978bbf0832 0x164c5448aad12fa 0x2d043b284910b8f 0x137c02147298b5e)) (q (w 0x1e4c4db82648087 0x35c040497d8352 0x264606b826292ff 0xaba153c2a700fa) (w 0x1641cb49b7872e 0x8fc2bc49d5916a 0x3f24f4c4490b76 0xa3c19649f5923a))))))) (q (q (q (q (q (q (w 0x15a42bb891d028a 0x27ee02c80fc93ef 0x3f2503c2350995 0xc2404043898712) (w 0xecc4124309865e 0x1852244c4891413 0x8e45d74a1789f6 0x24864688920943f)) (q (w 0x28d611d823d0dcd 0x2de43ce82df07ad 0x143458943d78fe6 0x29362c6815a9487) (w 0x9345cc83611779 0x20262c683d71012 0x65c353811b0435 0x7cc38c85570a9a))) (q (q (w 0x2404578826d0686 0x6dc19e85110baa 0x1bdc39588050eaa 0x20240a7894d0d1a) (w 0x130c2e58621100e 0x21040b680511092 0x1234422821707ae 0x1e642d6858d0b9a)) (q (w 0x1a343aa4197949a 0x1ed41ee826d12b6 0x15dc11c823b1282 0x160c0b68217032e) (w 0x212424688450986 0x173402883d71082 0x29343cc85ad0b1a 0x2c4c4f88b78832f)))) (q (q (q (w 0x64c08f8ae883e7 0x27b43fd8a331422 0x1c640b4888d0e4e 0x1adc10d82190426) (w 0x1d4c4038ba91592 0x130c2cf85d50b06 0x96c27288490c4a 0x1fcc42581f30c4a)) (q (w 0x21241eb88410b06 0x125c3b34197832e 0x65c1da882483e7 0x2114589828a832f) (w 0x12361368b9e87af 0x1394264821714b9 0x16c406989088a9b 0x3541cd88328b9b))) (q (q (w 0x65c3bd8003104a 0x1dec0bf824716ba 0x225a3aac17b032e 0x132410b84e50c4a) (w 0x2c4c54848098baa 0x86c1428809108a 0x1ed440087550062 0x1e64373879d0b9a)) (q (w 0x1dec424817b02fe 0x89459b45cd832e 0x6343cc86390932 0x1634589828b049e) (w 0x235c3da4639908a 0x223423784df0c72 0x58c228888f0da6 0x1dd421c88490b06))))) (q (q (q (q (w 0x20cc422828b05b6 0x13342c68b13119e 0x18e62e688411092 0x16343aac8050939) (w 0x20923bac0310a1a 0x20cc25e888f8736 0x93c3ba8aff1186 0x294c0cb877b0b1a)) (q (w 0x12f6424884102c6 0x65c3bd893715fd 0x12f43da87550486 0x1634529884b0062) (w 0x212431c850d02c6 0x212a3aac5cd1082 0x17340c047758fe6 0xfec0a280fe9187))) (q (q (w 0x163417b88c3004e 0x1dec3aa8243048e 0xa1426542f7832e 0x10f41a186a70436) (w 0x29644c387190aae 0x201c2ea86251592 0x130c2c187530fd2 0x242610b87b51092)) (q (w 0x1e6446180170eea 0xbdc2e688410c72 0xbde2c6875502b6 0x242407f80570f31) (w 0x5c53d8805055a 0x2b542b580bb16e2 0xbdc2c68ae10dce 0x11ea2e6c1970ef6)))) (q (q (q (w 0x25bc16e817d05a2 0xa1c42e849700ae 0x18e640285ca85a3 0x1e742648217174e) (w 0x20942c282d10f32 0x21242e688410006 0x2ec5b8856b0aea 0x163457086e715aa)) (q (w 0xb460cb877b05ee 0x153c1aa855916d1 0x20cc4208799104a 0x2b2c44488951002) (w 0x2114589828b119e 0x1ed410d85db05a2 0x2b545b8822d0ad6 0xbdc57086e70176))) (q (q (w 0x65c3bd858d1092 0x9340bb8b2a85a3 0x163444a80bf0ad2 0x20cc447823b000e) (w 0x1dec2c68b13119e 0xfac2a242f7832e 0x2e9c3ba45599092 0x161417b84c9042e)) (q (w 0x24ca2e6c84905a2 0x21043da8a53100a 0x9340b18177097a 0xbdc2e68825017e) (w 0x65c3bd858d1092 0x151217bc2d10476 0x20cc38f88cf0c42 0x130c4b2839b0dae)))))) (q (q (q (q (q (w 0x20942c688491082 0x12f422281f2897b 0x209442483eb000e 0x1e6457f824d017e) (w 0xb4411d800f05ee 0x7ce0cb877b0b1a 0x7cc4228b13159d 0xf5a0f9c2f70f32)) (q (w 0x16b453d42f78b1a 0xfac1b843d783e6 0x58c2aa824d0152 0x1b0c36b8109089e) (w 0x130c16385590e3e 0xbdc168823b0b1a 0x16141eb862103e6 0x5dc3b844bd9092))) (q (q (w 0x1c1b684bd1082 0x10a25ec1f305a2 0xb744a684850dee 0x21040aa83610986) (w 0xc1268b2b0f32 0x12f441280bf14b6 0x112417b83d70c42 0x1c11d81f30b5a)) (q (w 0x1dec2c6884905a2 0x25441be4043832e 0x18845968964832f 0x2bf20f9c5cb02b6) (w 0xc456642d181ae 0x16cc27d861685ef 0x121c22087ae87af 0x156622282be897b)))) (q (q (q (w 0x1da2e6c6231395 0x1de2c485b1178e 0x19cc57d8b3f01f1 0x2fc50447559086) (w 0x3da3b8c043108e 0x2c2448e83971326 0x1f3a3bac23911ea 0x1e6452c877b8bb6)) (q (w 0x1d5421c87710eea 0x211a3aac8411092 0x63c3d7c04310d6 0x45c332813c9003) (w 0x198c30184ed110e 0x227c38c87250e4e 0x20940a7867307d6 0x2a405a80bf0dce))) (q (q (w 0x3ac40387e90ea6 0x211c31185970baa 0x20c07c88490086 0xa3c1cb87cf123a) (w 0x164450f880104fe 0x245442586230eaa 0x212402188470472 0x45c06d886a822f)) (q (w 0x210208bc043108e 0x1754021884717f2 0x2abc412414f9092 0x199642483dd07d6) (w 0x164433288770be1 0x16742be87af029e 0x212442586230baa 0x45c3da879904de))))) (q (q (q (q (w 0x28220a7c043108e 0x1b9e02188470b26 0x26cc3aac31707ed 0x296c56f837d0ad6) (w 0xecc41280bf1276 0x53c021884705be 0x8451d47af8dce 0x1d4c11687cf050a)) (q (w 0x16742be88070fd2 0x212402188470c46 0x211c52d8a088043 0x1c643d780210086) (w 0x15f41c186650be2 0x188c2ea81170f6a 0x53c02188471096 0x211c43586e71092))) (q (q (w 0x1dec2f740218086 0x212402188470afa 0x211c332886a829f 0x17c2332c5910086) (w 0x133442086650ef6 0x15f4385871b029e 0x17144248043108e 0x9bc2ce88490afa)) (q (w 0x211c08b87b50f32 0x7fc3e4414f8086 0x110434084670ccb 0x282442344bd897a) (w 0x1c0c43546e78086 0x24d41e98a6d146a 0x10c423837b0e0e 0xdf23a9c3630b22)))) (q (q (q (w 0x29b41b288a10eaa 0x164437387530e0e 0x247444d82ae8dcf 0x1d4e5be800d0c36) (w 0x1f3c07d822f137d 0x1b6c34881b9008a 0x9bc2ce818d161a 0x10c42381170f6a)) (q (w 0x1b9c420816d1092 0x2e6441247558f32 0x15742b7824d0766 0x1b9c31083d70ae2) (w 0x18bc42280210eaa 0x21240218847029e 0x8bc4e38256829f 0x9fc19787cf028a))) (q (q (w 0x9bc010859d029e 0x211c08b87b50f32 0xde441240218086 0x114c1ee83eb0582) (w 0x8434c88e912b6 0x1b9c42084cd02da 0x211c424857d0f32 0x1dec2fa40218086)) (q (w 0x212402188470afa 0xde60a28bb0829f 0xf5e24480571469 0x72c57f80d510d5) (w 0x684021884707ae 0x1d561178be88913 0x263c41287cf06de 0x24b422781630582)))))))))) (q (q (q (q (q (q (w 0x247403e84890872 0xf5c07d80ff15da 0x211c2ce88490afa 0x1c7c36b87190086) (w 0x3ee01081170f6a 0x20942c9893b06f5 0x3ec0a783dd07d6 0x210426680211092)) (q (w 0x863b888490dce 0x1c3a07dc4870ecd 0x8602188470042 0x68c4608af5072d) (w 0x8ec0b9824c8087 0x6742478ae4822f 0x17545fa414f82e6 0xf5e0d7826486df))) (q (q (w 0x12264b5828f035d 0xc22373c0bf0499 0x15545b043098bd2 0x1dfa163c2c706e2) (w 0x3cc47a437193aa 0x2aa2079c91d033e 0xa1434f470f831a 0x1dc614289068d3f)) (q (w 0x1dee192832908dd 0x1dfe40d86231435 0x1e6623a8a7704b1 0xc8c2ea862514bd) (w 0x1aba3d7c3270652 0x1ed600980110012 0x8231dc63b0041 0x191c01046438c86)))) (q (q (q (w 0x192632480208c8f 0x8231fc63f0041 0xd1c01043f187e2 0x10862108020868f) (w 0x82205c40b0041 0x103c01044098812 0x10362068020881f 0x8220fc41f0041)) (q (w 0x109401044238846 0xd361a68020884b 0x821a4c3490041 0x109c01044298852) (w 0x5260a48020884f 0x821f7c3ef0041 0x50c0104407880e 0x5060a080208287))) (q (q (w 0x820a5c14b0041 0x10d40104147828e 0x10ae2158020886b 0x82217c42f0041) (w 0x10b401044318862 0x862198020885b 0x105a1fac41d07e9 0x107420c4417883a)) (q (w 0xd3e20e834e8833 0xfda1f9c41d07e5 0x10740a643f7883a 0x107620e864a829b) (w 0x32219c59f1099 0x1894582400d8c82 0xce62d183388c97 0x20223e7c5a31465))))) (q (q (q (q (w 0xbec43947e98b3e 0x201e2c1895a9003 0x46a404c58314d5 0x17840fb411b8bc2) (w 0x20962ea8bf883ef 0x12f2419c5db1145 0x18942a344bd890e 0xcee2d1833a8a8f)) (q (w 0xd6a01bc5a7006d 0x13f429f435b8b06 0x52c420c0810656 0x49e2158435024e) (w 0x205a421c40b0e9d 0x23c215484593e2 0x132452f408f885e 0x2f12423c5d50b2e))) (q (q (w 0x10bc01080ff07e2 0xefc3b98149017e 0x29342bd4845908a 0x5240f8842e9093) (w 0x1bdc38d83ab0ee6 0xca4191862f0a1e 0x204c26188451006 0x1fcc40f41f19036)) (q (w 0x21243a487af1097 0x130c0f8881711ae 0x164c422881b1016 0x189442541f19026) (w 0x286c42548499036 0x11d4370872d1092 0x1eb43a48791031a 0xc9446b88d50eb6)))) (q (q (q (w 0xe9c40143258652 0x7c419288170e93 0x7c640988450b26 0x164c14583a7102d) (w 0xfc4215484583e2 0x250c3954849868e 0x28dc40f86231436 0x206c1ee83ef0f6a)) (q (w 0x2412425c1f11092 0x16e4425884d86c2 0x1ac03488450e9e 0xbcc17882ef00da) (w 0x205c40d85831092 0x202c0f885930516 0x13ec4d587b4908b 0x166c40f874f146e))) (q (q (w 0x205c42285950b2e 0x1ac03485930516 0xbcc17882ef00da 0x2b9a3dac1f11092) (w 0xe9c16f874f06c2 0x1b84396877f103e 0x1ac03485990ef6 0xbcc17882ef00da)) (q (w 0x1b8640587b50872 0x2fc3bdc5690ebd 0x200c1d48773112a 0x164c46b82df1512) (w 0x1b863da86e1102e 0x1aba3daca91102d 0x24d447180d502ee 0x1d3c3b983610cbe)))))) (q (q (w 0x1ac03483a7077e 0xbcc17882ef00da 0x7c60f886e10f6a 0x1c1c05f83bf0ee5) (w 0x207a422c17b0dc3 0x1a42cb859b1086 0xbc4177806d00d6 0xc7c01e484385e6)) (q (w 0x1d2218fc81b0efe 0x210c18f881f0816 0x5245ea86ae863f 0x1c1c3d6817f02ee) (w 0x1dcc05f831f04de 0x7c44228791077e 0x31f8f6a 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372529668),(1,1121531562515144857),(4,128657491853445),(5,140754200207486),(6,140203907596463),(8,128657491853459),(9,128657491853475),(10,1080952980809744496),(13,10920724719606218145797),(16,1153043564357484640),(17,522473088689053701),(21,66800826171969378964414609),(23,15302434957),(24,16712130686),(26,1112523264017211540),(27,421967250374600801396880600083942627999748),(28,1612353544697692167),(30,1693423287269269560),(31,74356870952116174965637266),(32,968374537145229460),(33,8560113506800918364262),(35,89462576871487292257280005),(36,1603345246266892355),(41,720660062952104069),(42,1044961018973921413),(45,83572548509828),(46,92368641532036),(47,92369178402948),(55,311994743918519630106273644550),(56,8781695123062290407526),(59,9408960999807597863065),(60,968374537212395673),(62,11879653534),(63,316946806270231605255846142032),(64,11678236816),(70,97318457319582),(71,1153043565162668128),(72,1044950023857815697),(75,767558489734897463723427012627),(78,15237393443291700338707),(80,14631002263),(82,75566940623001154357485715),(86,1153061704621629599),(100,631419546071901722800456769638),(103,10256777031044749778962),(113,819742003801809042),(114,963857191877664914),(115,963870386419859607),(116,963870386419851410),(121,6752301057431852818585),(122,10805747849),(125,604187585401524071392548520038),(132,1603340847750488100),(139,134151761322132),(140,15237582615369187237947),(141,945881095413808783310612480031),(144,128149605146277321078161430),(147,77380144830935868973564000),(148,93696104717478324525719593),(156,10478164978777981067276),(160,88521357598816),(161,10805829728),(163,88520954880096),(164,10805780576),(165,10805715040),(166,725166411626971233),(167,132502493880422),(168,10847144907794861588519),(169,15237474508083852247075),(172,1107989974220054691),(173,136905573605478),(174,100067035119783),(175,75566940623001156505100451),(178,1860043274912604195),(179,13134604257418381959203),(190,9003074083387744747622),(194,10920724723454978629667),(195,75566940623005555088785586),(196,421969742677092898114105378711087295365124),(199,118210252169369),(200,819752450236145826),(201,10846928735012546469922),(202,10847144907794660253730),(203,73752334255314422256009362),(206,92919941062758),(208,96218610196582),(209,100616656707686),(211,96218475946086),(212,100616522457190),(213,100617059360870),(214,819750800968704162),(215,783718705347706983),(216,819750800901554279),(246,11068532865424234455076),(248,1153043564692504655),(249,5050929131559304901656743252820053),(251,945881095413808783310612480047),(252,108203214782563297027153967),(256,1080995317913362535),(257,136903493230694),(258,8338788606713825362083),(264,170157966931502886444376188834144990691334),(269,2039866),(275,132503030800542),(280,14499438109751106387972),(282,1414200106143932451),(293,14020102025498824941627),(296,1603346895869878313),(297,11437260579666835849238),(301,38690312223142541911695401),(305,104465886920854),(308,1107986125593821343),(309,824256049930510438),(323,136904567349417),(324,115464000905005953584685087),(325,1153058410181042278),(326,118479416146543790589607942),(338,74357940935343790536409266),(339,9482450709936640147609),(344,968374537145335961),(348,108312768168068),(349,109412279795844),(350,116009349562500),(351,124805442584708),(355,7221379655909920746056704592617492),(359,1053968221517553861),(360,6752265023686695919760),(362,116561924366468),(363,125358017388676),(366,1753287),(367,1630311),(378,277332120402588647808542720046),(379,1153058409173819518),(380,112710814679172),(383,8449464570304831619174),(384,1098999269653364869),(385,120407396073604),(386,129203489095812),(388,9445881518898898387088),(389,13135432915899916877860),(391,128452353245149422426816524),(394,9445818464106941358256),(397,1044943977483362406),(399,9445818459157863071823),(402,77380440032889192059904079),(405,16174686366),(406,74355948493304303560368272),(407,17114325136),(408,1724949034416611425),(412,14093889002891697938487),(413,8377167543998361066850564218224695),(414,13577380167729594105897),(416,314468810091802614296410963974),(418,1711438235534524507),(419,132505178579040),(420,114912723607648),(422,132505178087520),(423,114912656490593),(424,131955422757008),(427,10920981429183024775176),(428,38387564223370526039138389),(429,484582861833036022779264962590985622175748),(430,1121480427371659326),(431,1825629815405912092242252031639556),(437,9224480056518695936147),(439,4686036011204020633656),(440,8892154899028178575462),(444,92919001415825),(448,1098995420221563028),(451,8376952117346056291189497501507625),(452,8228216240206490312840),(455,122060220711062),(458,93695551328666912121233430),(459,12819292304),(485,124826092304153396034289690),(491,609123930057148857516322734183),(495,13577380161132323151920),(503,121510733455456),(504,121510330736736),(505,995415378645057633),(506,14832795745),(507,121510666272865),(509,824256598612508774),(512,958522),(513,117108324352147),(514,12913153249393756520478),(515,122610245099616),(516,140202699612256),(517,140202699579488),(518,122609976205408),(519,140202699120736),(521,134698496884836),(523,1004422578033639521),(524,1144036915529629793),(525,1144036915530088606),(526,1157564758855909473),(527,122610379268192),(528,141302211256416),(529,122610378874976),(530,122609573568608),(531,141302076940384),(532,121510061940832),(533,1153043565163184224),(534,999920077515260000),(535,1153043565162791008),(536,9445732885816805687392),(537,139654620700775),(538,1153042464845856864),(544,15369789542),(545,9003096604688644874404),(547,15772442726),(548,15235047526),(553,1603340847750348836),(556,10921215660894875623462),(566,1144045712696664167),(568,761199056936648728),(571,131407277252710),(572,128106460668006),(573,9076870068534930620518),(574,9076870068534930358374),(575,1071984267951915110),(576,9076843043636752203878),(577,138003005079700),(578,9076870065234516426854),(579,132506789388390),(580,64986810284773576847548519),(581,128108473950310),(582,93696436957031684169343001),(583,132506788896870),(584,136904835653801),(589,1117024664621449319),(590,633900564823282805945352388711),(591,1117020815994716263),(592,1117024664620957799),(597,130568490019389275818967082),(606,631423173402934051524570316902),(608,15053106174029839581250),(611,1711438235534499917),(613,427415755929323171560023963161679183790084),(619,16108069092),(622,140204578537530),(627,13208377720165357772847),(631,13503521126143666995246),(632,8560320671284265689221),(633,13503584176538450182190),(634,132507192090726),(637,140203907735654),(638,132507191599206),(640,140203773485158),(641,9445881518899972260015),(642,140203772993638),(643,131951596798039),(644,1144046262788374702),(645,1144045712696524903),(658,1148550411768488113),(674,1711438235534458972),(675,314474553264290114519974854704),(678,4686036008454905978921),(679,125358553669749),(684,125909316288644),(701,1153058409912500392),(720,7261870228034970581103202684821545),(722,1612345298226176038),(726,16712130662),(729,17114783846),(732,16577650790),(733,16577388646),(739,9187505487634192973993),(740,125731495252644226545369113),(742,14020097521899533140060),(743,17181909224),(744,136905574121655),(747,1711438235534524523),(751,115457138711701986202050622),(754,1603350193599430697),(761,968374537145401488),(763,1044931881915957381),(771,4259616578595100577747038515439887858503237638),(772,14020102026598940573804),(774,8449631219985530691716),(781,1153061708313116862),(782,124826092412252981700476978),(783,1107986125325230224),(796,1121531563521065056),(797,141304358969440),(799,141304358903904),(801,17249067104),(803,17249017952),(804,17248952416),(805,1711437685778686053),(806,10219793473103403728900),(807,14499438098204019703812),(808,119988322720105807885680644),(809,14647012050793696116740),(810,129659803073003585993244677),(811,14794766178158820032578),(812,14610172612439680614406),(813,15089787958356128956422),(814,3481897),(815,122060220809366),(816,14757800630218742456338),(817,3547421),(818,819752450236145829),(819,14462598659850004201478),(820,127243944051482240049889330),(821,14794640053176776130566),(822,3481959),(823,886458763938100008356550066198),(824,3481969),(825,100616253915238),(827,3252503),(829,3350807),(830,100617059352726),(831,3416379),(832,9408924974860010389606),(834,3547437),(835,3186983),(836,3252519),(839,8658067514),(840,3547433),(841,38690238463181244076466188),(842,14499618272979467206722),(843,3383607),(845,3449143),(847,589406613808621345643270464608943884140599),(849,3252537),(851,3383611),(852,3285359),(854,3547451),(855,89070240825423),(856,75868766168444007664091299),(857,89464310932993561550159897),(858,250093812170447533423001124868),(859,38690238463187844837711908),(860,1117009816449097848),(861,125905155538984),(862,1144003375592931454),(863,1026909785281298532),(864,963859390498111574),(865,3449173),(866,1031424381300129846),(867,9445818463007228428457),(870,1116981777828708472),(871,77380144857965714686648528),(872,729666712316706840),(874,13909367508514183594020),(875,3449189),(876,3121509),(878,100066363891861),(880,1031441423663046735),(881,89070240825468),(883,1098995419013480601),(884,14462814868921438257198),(886,954852191243370580),(887,73752592523240602864861316),(888,77380661380310577234706608),(889,75566940622974765004636292),(893,1053962173800874068),(894,8707894651364685938852),(896,2596457951153826611652997247811634),(897,7933059316282608001171),(898,75566940582470409327886514),(899,125908376912020),(902,113945981437185900166365246),(903,314474553374925516024769339433),(906,14362542201),(907,139648178307193),(909,3416445),(910,100065759666230),(915,3383679),(916,136903627808937),(924,7895936130260004798585),(925,968378385771675801),(927,5192913426427759101982230590177432),(928,1031449121452834983),(929,886458763938100011655152197673),(930,968378385771675814),(931,138003474981012),(932,14362288207),(934,1148547113166618726),(935,529870376669163829950157144080),(936,11437553315291949621286),(937,3300858780900351136277675386278627603552477222),(938,1022576255735541137062188507191),(939,1080961229026295967),(940,120960574849177),(941,140754200338534),(943,604183655839149453742984863892),(945,990909030104055940),(946,136905708314793),(947,73753035317191154599231620),(952,562187348620339343439843423942490817232951),(954,824251650810232980),(957,611616132294653533221840691348),(959,1720444884765032527),(965,15385161086953734439020),(967,71938096822548198619160678),(969,1071984266945257574),(972,2393596711171962545165093103255574),(974,16711983206),(981,9003096605238198829158),(983,4686036009554417647695),(988,9076883580983482564710),(994,13872528070710125191224),(995,16712081577),(996,819750800968704165),(999,14093889002892771680311),(1001,9076883580981200863334),(1003,983098),(1006,1098995421161226393),(1007,4612235514213554683945),(1009,1117021365079736440),(1011,14757827656764711682078),(1012,4686036006804967112745),(1013,51510160895823749418672850371321397252),(1014,1351139264590807057),(1015,140754199847014),(1017,2089209),(1019,13208332683067693391913),(1021,115457138711704186299146302),(1022,9076870065235590168678),(1024,604187585586018543077418508493),(1026,141303955308640),(1027,15385147566807594008612),(1028,4612235513113841729577),(1030,1116993324915392632),(1031,74960411403094023478378598),(1032,963870936511217766),(1034,2393462999139871951393564320251912),(1036,75566940623002805772632227),(1038,1053962173935091798),(1040,116009819480210),(1042,4686036011204020576312),(1044,9003074085041038983270),(1049,316950433269051355485077651482),(1051,1153061708111528038),(1056,77380144830929268548698214),(1057,1004369245343842383),(1058,1031441423998591055),(1059,316951038064061130962562170960),(1060,9445818455309573267552),(1062,9003038049646010867916),(1067,8892154895179149541478),(1068,9150553435095404839014),(1069,609136625364764877852272533606),(1078,117657945710689),(1079,1031433178601300070),(1080,38690238463187844703461417),(1082,3121529),(1083,14056995511447355031608),(1084,38690238463192243890913336),(1085,14020102025498824900667),(1086,15772393684),(1087,1067478470845169868),(1088,2150158270771006118228631549427716),(1089,3481957),(1090,4722875445159385538601),(1091,386576056526328996030301003998396661497862),(1093,125355601207443),(1094,3383655),(1096,3088695),(1097,8854977648914158043160),(1098,140754200477909),(1099,2596462902913983739669896105541680),(1100,5903674260050381267080),(1102,1108003718585311379),(1103,1711438235534270523),(1104,1098999269652897939),(1106,1108007568553976006),(1107,108203214782563297027088425),(1108,13208395738412493496361),(1109,115460643597584540124495982),(1110,75566940623001156840734867),(1111,3088743),(1112,1042384203169152405122325086249),(1113,604185469892033728732838142116),(1114,8892186428074330759270),(1115,14130782483343609790544),(1116,316951037953344634974037065776),(1117,3121521),(1118,1108003720128938134),(1119,1062975420436217989),(1120,855784546461098086),(1122,16577233044),(1123,74356833937019841417511058),(1124,2150158270771006118235229424582662),(1125,824256599686299750),(1126,1044931881915932808),(1127,140754200461527),(1128,2548009),(1129,9003056068988899500165),(1130,140754200338601),(1131,140754200461495),(1132,9445818464106941382825),(1133,16442687572),(1134,89070240825402),(1135,7859114700806403817619),(1136,76775866442589394179342468),(1137,125908376912025),(1138,9076870068531105128550),(1139,1148539965200285846),(1140,3416421),(1141,1144050657008795767),(1142,115457138711699237825396795),(1143,9076883580983482826854),(1144,855784545857069206),(1145,1099003118413848678),(1146,100617059377302),(1147,1153061709118554295),(1148,9224480039473044013205),(1149,13134626772667740102692),(1150,13134644792563807584292),(1151,14020102025498824769595),(1152,1711438235668815973),(1153,38690090826179362685386788),(1157,74961333771843249326030968),(1158,9076622335366153789543),(1159,7932883670949740880020),(1160,314474553190503138224532578359),(1161,954852741401976978),(1163,1026938368556343333),(1164,129757943210147),(1165,118210252169363),(1166,11678261401),(1167,1085495064887853192),(1168,10957937969375501279254),(1169,77380661380308926557708457),(1170,14093889002891697963059),(1171,11585127269531094761514),(1172,111225898279994891748900881),(1173,13134604257418516668452),(1175,13872523567110497902648),(1176,316950433490448341207580770352),(1177,140754200207543),(1178,1031441426750316677),(1179,9408947463717465038995),(1180,14363033697),(1181,117112149713044),(1182,8560320698775009304709),(1183,9003042553245503996109),(1184,1098999269653364898),(1186,1153025969554137233),(1187,208915598811233),(1188,89464310932993561550159880),(1189,619044377030187124733630783666),(1190,1878071421747109929),(1191,14130782489941484929116),(1192,108312969625746),(1193,11437801045707047976967),(1194,93695551328666912121307177),(1195,121510666338513),(1196,73753035317191151713566853),(1198,1697927436652347484),(1199,125908242702482),(1200,1053967671761666148),(1201,968389381894627481),(1202,1603340847884836949),(1203,2924841),(1204,75566866754954021261688934),(1205,118209782268051),(1206,11474127041817504694280),(1208,117108727029910),(1209,1053962173263577112),(1210,140749300826175),(1211,13208400242012121243718),(1212,13208440776058035019863),(1213,14020102025499227594853),(1214,519992335122036526239907367708827893809254),(1215,824254399589310608),(1216,93694961032856553415655449),(1217,9076761955202013356184),(1218,316950433269073898774196781104),(1219,316950433490448341207446323248),(1220,14056941461103860006948),(1221,4612172462718655553572),(1222,1130507972357013670),(1223,117111143039124),(1224,855784545655709849),(1226,135804451725508),(1227,1711437685778710625),(1228,14020102025498824810555),(1229,13208440776058035019846),(1230,959382181297594516),(1231,115457101809206639528230974),(1232,1144045712361414830),(1233,13872514559911377379384),(1234,13577380161132188934192),(1235,131956697178221),(1236,9150616477794412150904),(1237,1153061708313092311),(1238,93698798140271469724581929),(1239,9150670558377631498360),(1240,73752887671172173785104521),(1242,115461233893394898830147646),(1243,1153022121733259408),(1244,73753035317191151377784965),(1245,11585104776272170934322),(1246,1108007568553484435),(1248,115457138711705835902058558),(1249,117659958976631),(1250,116558434082913),(1252,9003038045797384093833),(1253,14020102026598940573788),(1254,122060220588179),(1255,139650796011665),(1256,9445818464106203160752),(1257,113945981428178700777390172),(1259,999917328065290393),(1260,1144046255405506681),(1261,9445881518899032973502),(1262,38388006967746293205270566),(1263,968378385771675807),(1264,117657945710677),(1265,68626385287536470470765123849199345765),(1266,8449410519962276364451),(1267,963802209785683991),(1268,9224471030624857383014),(1269,13208364209366676987945),(1270,13208440776058035019814),(1271,1148550408412987552),(1272,140754200223957),(1273,136905708339413),(1274,95667780501640),(1275,950360138031833241),(1276,118211660972116),(1277,761196308224721041),(1278,1053962173263822902),(1279,963857191877664917),(1280,74356833937019841417511061),(1281,13134604257418382426153),(1282,135801967935590),(1283,52174774893716207465823237689426624516),(1285,7933059319033064849561),(1286,1144050659156230263),(1287,115457138711701986201788447),(1288,115457138711704186299146334),(1289,115460643597584540124455015),(1290,1053962173263708200),(1291,77380661420849022000414822),(1292,124828306039557326075617339),(1294,10920724719606218145817),(1295,1099004215441956997),(1296,10920724715757726105625),(1297,1080992568060772464),(1298,10920724715757591732232),(1299,128657491853436),(1300,17114259622),(1301,16442687588),(1302,73752408055811411581018258),(1303,15385161086953734439025),(1304,945824880326280696912057032766),(1307,9445881518900375281886),(1308,277332120402588647808542720049),(1310,14020102025499227660385),(1311,14462751817976563679278),(1312,1603345246199783465),(1313,141303956250720),(1314,119686534117683002794442758),(1315,10478164997470417002516),(1316,136351455412344),(1317,134152700854420),(1318,16711491686),(1319,38690238463189494776070185),(1321,4686036006804967432228),(1322,316950433490448341207580770384),(1323,38690238463187844703363108),(1324,4722929499900054618153),(1325,117109935120537),(1326,38388006981262590249631792),(1328,1085493416090214536),(1330,35063018196911195140055081),(1331,117109935079572),(1332,968391031162069145),(1335,138003005153428),(1336,963870387829194903),(1337,77682486948285721859006612),(1340,117112082604179),(1341,17181909238),(1342,17181909175),(1343,17181909207),(1344,1080992018975752295),(1345,140754199478358),(1346,135252682399910),(1347,1116985627394588792),(1349,115154685855335948302827570),(1350,12214820918),(1351,92370050998409),(1353,16712081637),(1355,1144036915530088609),(1357,255045269358192318780159606806),(1358,73753182904656193365115084),(1359,7822149154515123732564),(1360,887293249299054725),(1361,1116981778298609784),(1362,127244054745455832122982436),(1363,13134604257418382426189),(1365,1098999269787607236),(1367,1098999269787607193),(1368,7896026206651404198024),(1369,92370050875529),(1371,38690238463187844703322160),(1372,7221142000137945274099077779071074),(1373,117111143039129),(1374,1022435326202142873),(1375,2596462903820825691845905477312592),(1376,14020552387111433437276),(1377,1117018066141511797),(1378,13577375657532561612897),(1379,2576145827663652890332513010057222),(1380,14020097521899197571180),(1383,140754200436905),(1384,316950433269073898774532325424),(1385,38690238436166247409000496),(1386,1098976176620380293),(1388,140204444664021),(1389,17114800341),(1390,16712081640),(1391,1098999269787607188),(1392,134151425695891),(1393,131949784834106),(1394,1085495064887869604),(1397,1107989974220136617),(1398,87421443276936),(1399,15301812341),(1400,4722938508748576800804),(1401,792726454156722215),(1402,1044928033423917201),(1403,954856040809250900),(1404,115154907256802178608382014),(1405,87971199107205),(1406,756692708597350544),(1411,11437553315291882373142),(1412,761192459732680849),(1413,1724949034550927461),(1414,1603350193733673001),(1415,1878071421746978875),(1416,1157562007659872340),(1418,141303955308656),(1419,13134644792563942072356),(1420,1148555360443703471),(1421,4686036006805437194288),(1422,262473817026211139639362863110),(1423,115457138711699237825372215),(1424,1157562007794090070),(1425,4949435369221809497983565068804194),(1426,77380144830929271703249072),(1429,9003038045797384093828),(1433,140202162446489),(1434,38690238400131952362135637),(1436,116561924366485),(1437,8376952117345392167856703013314601),(1438,8338730053320861573163),(1440,136904768676053),(1442,115154907256795580531720251),(1443,38690238463189494776315952),(1444,122060220711091),(1445,8560050449808729768068),(1446,115460643881311866740228214),(1447,1157560356446814358),(1448,13577380161132323184687),(1450,1112518865903722660),(1451,136352730898529),(1452,1117008714118381652),(1453,1144042962843959422),(1454,756688860105310340),(1455,64684246725421799348256913),(1456,13134644792563807830084),(1457,14020088508102336061532),(1458,963875335832797335),(1459,1098976176955883653),(1461,9113736533434378256516),(1462,720660063019229320),(1463,1144036915731415198),(1464,136901479923860),(1466,1085497817693896828),(1469,604186074244249558057103949956),(1471,16442687608),(1472,15237830329843179225155),(1473,1117024664285020269),(1474,824241753258901528),(1475,92919806705788),(1476,117110270664857),(1477,1148550412104351927),(1478,132506520461478),(1479,999917329072046263),(1480,136353669718103),(1481,125358553636981),(1483,114857324385909245974839393),(1484,9003038045797384233108),(1485,1117018612743422072),(1486,8523833464),(1487,93696436957031684236566569),(1488,136351656615990),(1489,38690312263679336604540964),(1490,1116983427096051752),(1491,38388006981262590115373104),(1492,4686036006804967432240),(1493,1612353545167495235),(1494,10921224619164856254472),(1497,959355791273533464),(1498,604183655802242432254749081737),(1499,136904566972564),(1500,959354691828981893),(1509,8560320698774942154884),(1510,131957302051037),(1511,963838493669400599),(1512,77380144830940816776732848),(1513,963858841145106578),(1514,824246703007891603),(1515,1098978925734953093),(1518,15906668763),(1519,1711438235534499932),(1520,2535603293493636245479785067331634),(1521,73753035317183454796603524),(1522,1715940184417935401),(1523,9445854494552086732953),(1525,4686036000207494897726),(1526,1085497817693896837),(1527,14020088513051010932837),(1528,38690238463192243219390489),(1531,1153058410179903585),(1534,38388007003773987893739575),(1536,75261277546715952414416951),(1539,122610379292876)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2446871,get4 s2446871 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2446871 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1bdc1ee871b17bd 0x5dc357833d1142 0xefc3b986e102fe 0xc8c31788450f22) (w 0xc92357c58f1036 0x204c2c78817119e 0x5dc2354325863e 0x204c35783248dc3)) (q (w 0x52407c431f863e 0x188c585877e864b 0x206c3a4840b103e 0x7c4421831f1016) (w 0x1cfc1d4880283e3 0x1dea357c58b0ee6 0x1abc44a80bf13e2 0xc2357c58b11ae))) (q (q (w 0x172c40d85950f5e 0x162c35788130986 0xc7c40581f1102e 0x191c40b41f19036) (w 0x207c4238812863f 0x188418f86430c92 0xc9c194832303e2 0xc8e1dc81f19036)) (q (w 0x2fc53d800314e5 0x7c41b083bb0ee6 0xc9e19188170b16 0x162c3af8b9916e1) (w 0xe844014329817e 0xc9e0f883270d5f 0x7c419385af0d5d 0x1d3a0f8c323102e)))) (q (q (q (w 0x1a453d839b0b5e 0xbc4177806d00d6 0x1a60f887ff05e6 0x16fc03483ad063d) (w 0x2b82034c1f10ffe 0x10a035c59102f6 0x10e11c848b02f6 0x1ffc03483b3102d)) (q (w 0x103c30d406983e2 0x7c6195829700db 0xbbe36f88e91619 0xbc62f9839715d5) (w 0x10d2179c71b128d 0x11a43b383750772 0x22c08b84450546 0x2bd40e981b1010e))) (q (q (w 0x88c14a829300aa 0x1560bd8591065e 0x88e1ec83db0af1 0x1d5a152c3d50549) (w 0x279c3b6431f80f6 0xaba191c75104b2 0x9bc5cf43278656 0x99c069880e87ab)) (q (w 0x68c4b582dc87b3 0xd1c21a444590de 0x1b7e0aa81ae8d5f 0x1faa39fc069110d) (w 0x1a432c474980d2 0x199e03486668cb3 0x196a335c0690cd5 0x1a434a465b80d2))))) (q (q (q (q (w 0x195e03486568d2b 0xa323a7c0691191 0x1a40c4428d80d2 0x1d5e0348a448313) (w 0x1ad23b9c0691639 0x1a401b46b580d2 0x1dee0348880806f 0x132a260c0690981)) (q (w 0x1a410844cb80d2 0xd6e034835a8423 0x27f2034c069140d 0x423bfc3f107de) (w 0x134c26a82dd1356 0x190425e80c909f6 0x16cc50b40c98882 0x1b3e27a86ce897b))) (q (q (w 0x1e4611c85bb0af1 0x5dc181823d014d 0xf3c1e9859108d2 0x1eb601885ca814f) (w 0x2ae08180ab0221 0x1ebe1f883ef16b5 0x1ed62c784431165 0x19240a581431081)) (q (w 0x3fc4d8898e8fd7 0x1ffe05f85931732 0x202e1b088038292 0xe9c41f83b31062) (w 0x10d436787ae901f 0x69c3dc46cf890e 0x103435e82cf0102 0x10bc4508aab080e)))) (q (q (q (w 0x24d42c784870b72 0x1ebe367834d06c2 0x22944de81770575 0x1ebc1f7841f0f6a) (w 0x110424389350d9e 0x5242dc8361101e 0xecc310883f1062 0x1e1c2be85c5074e)) (q (w 0x268c43183b9077e 0x16fc47587c104de 0x13e627c85388f5f 0x134c06c832b0102) (w 0xfbc20f8b5b0cbe 0x203e1a6834706c2 0xcac04084d309f1 0x2aac203840d059e))) (q (q (w 0x5241a6880f085e 0x134c2a044f98b1e 0xfbc2068b5b0656 0x13e421a802107e2) (w 0x8ec38244f98292 0x24d406a838b0d7a 0x134c29e84b506c2 0xfbc5ad88630656)) (q (w 0x84206843507e2 0x10d41ba80f90292 0xd842c787dd0292 0x15940ab84b88717) (w 0x2dc5ad88a50d7a 0xdf437e83ef083e 0x24d42c7860d1556 0x77425c415786c2)))))) (q (q (q (q (q (w 0x3642b286bd0102 0x2d6c32f88a501aa 0x18361b083ef083e 0x12e42b88205055d) (w 0x1af45ad808103ba 0x10bc4508407081a 0x55c22e84610c1a 0xd1c291834d0a6a)) (q (w 0x24d427c838b0a56 0x20c441f83610b1e 0x218c16f83b3074e 0x15f43e286211346) (w 0x16fc47587af0292 0xefc3c387c104de 0x176c3ef41578772 0x20fc1b087fe8717))) (q (q (w 0x55c1d983a71062 0xee41df87870292 0x2bec05b86bc82af 0xb7c0a4867301f2) (w 0x20fc41880db14d2 0xefc3c383a70766 0xb4222ec1570772 0xeac41142d180e6)) (q (w 0x134c26a86fa89f3 0x1ebe113853e8c1b 0x1f762da840b0c31 0x203e31888771331) (w 0x172a409c34d0041 0x8bc3e548178aba 0x1acc46882549037 0x9560c6822f04da)))) (q (q (q (w 0x40406581370241 0x17ec1ae874f0eee 0x11bc0c585fd09d6 0x208c3f682db0b4a) (w 0xfb4467888d0d0a 0x1b4c36d888307c2 0x29642f284cd1012 0x1f2c2f0882f02da)) (q (w 0x124c3ca88270872 0xa2c2cf8add0932 0x14343a587e10b1a 0x32e3f988310c8a) (w 0xd3a090c34d0a79 0x203c0a4413780ea 0x20c45cf87ca8317 0x9bc1dc838f0816))) (q (q (w 0x126616f80cb105a 0x1696157818b105d 0x126634b80c50931 0x166424c881b04b1) (w 0x32c416826f031a 0xd9c4ab44998d2e 0x17ee1c6842f0042 0xefc3bb81490816)) (q (w 0x16d4065882d0772 0x20bc01e88310bfb 0x20b413784990e12 0x208a24cc2df0196) (w 0x20b424c881b874e 0x2ff43e5481f8196 0xcbc1cb88310f62 0x122c4ac87669083))))) (q (q (q (q (w 0x210e220817b0b22 0x152c2a886d51345 0x130c552871f0bda 0x50c0a580808dab) (w 0x211e13787b0908b 0x212e2ce826f10f1 0x21762ce826f0b89 0xf2435c40b0719)) (q (w 0x137c41886230e1a 0x180a386c5390d02 0xc5c1fc486f8c46 0x21ce16e847a862f) (w 0x145a43bc18f1045 0x85c0de845305d6 0x1a4447484c502da 0x22c4389870b0df2))) (q (q (w 0x15fc314892f05d7 0x176c317884a8df3 0x15fc17585c49103 0x40c082877a85d7) (w 0xfb409e873e9107 0x199c34a80a90d06 0x76c0eb83790cd6 0x1ddc080810503b2)) (q (w 0x8bc5f8883304f2 0xa4c19787b10106 0x9fc262874b0fc2 0x198c38c86a70bb6) (w 0x18bc2bf824b0e4a 0x68c12381ca910f 0xa7c4e7805906f2 0x84217831306a2)))) (q (q (q (w 0x18141df83fd0eee 0x221c418859711da 0x18bc12587190e4e 0x15fc150882f0bb6) (w 0x1e54413827f1056 0x103c19c88308c0b 0x261c199802107fa 0x524157820f00fa)) (q (w 0x176c2bf8bf10eee 0xba44c348878c5e 0x1dda444c62f0afe 0xabc079888f877e) (w 0x113c0b18889041e 0x8e44608439162e 0x1c9c36b88870f62 0x18bc12587190e3e))) (q (q (w 0x1314302882f0bb6 0x1e5441588270afe 0x27145c888768c0b 0x2bcc12e48778b7e) (w 0x3f407f80c5048e 0x221e13f82a1053e 0x1812444c07d055d 0xba422946058772)) (q (w 0x92c527871f0dae 0x131441785db0c5e 0x209c302816d0afe 0x92a302c7cb1056) (w 0x1fcc416489b8a9e 0x17fc1e548a38c0a 0x2b1c265888307c2 0x1554042801d0236))))))) (q (q (q (q (q (q (w 0xc2c2298a5d0aae 0x1a4c1288a4102ce 0x5b410b8a4f14b2 0x1a9c2ea8625098a) (w 0xb8452a401d8e4e 0x10e4272899b089e 0x1b5c00e87950fde 0x1c9438f888d0d0a)) (q (w 0x17543e5889b0e32 0x153c45188310c4a 0x20ac262874b0fc2 0x216302882d104e) (w 0x94627288b711d9 0x32c042c085105d 0x5c4164845485c3 0xb841d3882c8617))) (q (q (w 0x153e599888e88ab 0x275a2ffc4cd0f15 0xefc3bb818f169a 0x188c2ea85ff0e56) (w 0x20b441385990afe 0x115441182df05c2 0x20b42a78831105e 0x153e22a882305c2)) (q (w 0x17fe21783130041 0x20b201bc083006d 0x20b2302c2e1111e 0x18723c5c2e10772) (w 0x1c64081810506be 0x17bc419817102d2 0x17f4418862315e2 0x1e2c0a482af04fe)))) (q (q (q (w 0x13343e5822f0bb6 0x1e541128605105e 0x208c2a787b10932 0x1d2c3f082df08aa) (w 0x10e42cc857f010a 0xd7e170882d104e 0x11560a1840d0041 0x206a24cc8470f29)) (q (w 0x123c5728af701be 0x1e5411c88cb0346 0x153e13882730f62 0x2c1c04d83a7019d) (w 0x1bac33b8689032a 0x1f3c08d81db09de 0x1c9c0fb823504f2 0x20cc38c86970d4e))) (q (q (w 0x143431182851202 0x8bc2ce84cd0afe 0xe2416e409b8bb6 0x20dc19782a100b2) (w 0xc5426d8a370e9a 0x20c42d984fb0d02 0xdc43d887cb0136 0x1ddc0d9848f044a)) (q (w 0x20b41af882f0a9e 0x26e413808505c2 0x114c1e382cd0e9d 0x46c41984cb03ee) (w 0x10f435386d71382 0x1c7c39585570876 0x24044a68a590e32 0x9fc2ed85970c46))))) (q (q (q (q (w 0x27bc15787cb1062 0xfec0418229028a 0x5b413787b10472 0x153c3bb809b0f2a) (w 0x15fc042874b0fc2 0x13341af82e1105a 0x209204dc827105e 0xe2641881958b2e)) (q (w 0xfec114814513de 0x20b404288270472 0x26c417835f05c2 0x132e18e84da878f) (w 0x206a277ca370862 0x14f4277854f8816 0x7c42d28841069a 0x176c0c5884b0c62))) (q (q (w 0x20c42d984fb0f96 0xf1c3d8859d104a 0xb84416857f0f2a 0x26c41384cd06be) (w 0x102a0c5c085105e 0x28dc3a682dd101e 0x13ec340831509b6 0x16745fe88310b66)) (q (w 0x8941b887b10f96 0x15fc042818b091e 0xd7c41382e1105a 0x20da0c5c09b105e) (w 0x14fc26d834d065e 0xf1e34084fb062a 0xd2c4e8814b0861 0x28dc30d86fb1082)))) (q (q (q (w 0x271427c840b1356 0x13ec2d98777104e 0x186c4e2840e8697 0x13ec1a5832b052e) (w 0xd7c170882d010a 0xe240c5809b105e 0x209c170882d0136 0x32c4164085905e)) (q (w 0x894278409b877e 0x210c570819d0dda 0x62e243859102f6 0x1bb207dc44101f5) (w 0x3ec0bb824717aa 0x8e41fd8a1f028a 0x62c3ca826f0f62 0x2142c8828b105a))) (q (q (w 0xdba0c5c09b0eee 0x3dc04585410976 0x91c2cb86ed01a6 0x27bc07d883102ee) (w 0xfec50f8229028a 0x62c24385910472 0x214065882f105a 0x1c3207dc09b0eee)) (q (w 0x20c41b782850976 0x176c0c584870192 0x167441785910f96 0x32c41680fb0f62) (w 0x5ec0bf81770dda 0x17444c40c9810a 0x8a4154832b05c3 0x5fc37680b50192)))))) (q (q (q (q (q (w 0x1ddc042817702f6 0x102425e40c98136 0x15c41b7880f1062 0x12ec306876715aa) (w 0x1ec42ce80c90f56 0x20bc3e5857d01f6 0x121c2c880cb105a 0x26c3bb80850882)) (q (w 0x674376409b8316 0x14e410489a08193 0x2dac1c640fb88ce 0x208c2788367080e) (w 0xefc1d383b90eee 0x89407d860d05be 0x16440bd8495171a 0x20b4042809b0bf2))) (q (q (w 0x183448c40fb8196 0xd2e137870e8317 0x3ec3ca882f0f96 0xd7e065882d0136) (w 0xe260a482a110ed 0x206a25ec3dd0861 0xd7c3d8888f031e 0x2dea277c0cb105a)) (q (w 0x10d436f82a50c1a 0x16f406d8abd071e 0x2d5c411834d0562 0x13bc1cb828f074e) (w 0x8e44478a1f0712 0x3ec16f835f0f62 0x2142c880cb105a 0xc240c540fb8136)))) (q (q (q (w 0x8841148525035e 0x2a1404d8085044a 0x3ec41882930b6e 0x14f40a683468317) (w 0x17a430686fb0712 0x20427f85031632 0x21406585b7105a 0x62c14982af015a)) (q (w 0x52a056c0fb1062 0x62c15780ad10ee 0x20b407d88310526 0x5144e240ad8196) (w 0x536065882d0296 0x1024212860d0a79 0x50c04084ff001a 0x15f42cc87cb101e))) (q (q (w 0x20c4042882f029a 0x1ec4137809b01f6 0xaa4065882d015a 0x2b840cc86ec8317) (w 0x5ec2c884f1123a 0x3421289228553 0xaa44e281430102 0x1e5424a8b8d044a)) (q (w 0x3ec418814d0316 0x3604280cb105a 0x12541128055055d 0x103c293802080ab) (w 0x207c3ca414d83e2 0x3ec418800d00aa 0x32c41680850136 0x14da006c0ad0f62))))) (q (q (q (q (w 0x235a02ac4650622 0x26e41680850b22 0x2b64a388bb0679 0x1fa207dc33f0c66) (w 0x20b43f98831050a 0x20b446a80848317 0x1f2c0c5882e83e3 0x2143ad81f10f2a)) (q (w 0x1ec4416800d1056 0x15f4527409b8136 0x7fc046418b8bb6 0x13c442180ff15da) (w 0x5ec23480290066 0x2362c884410916 0x11042458767111e 0x26c042859102f6))) (q (q (w 0x145c17986f683e3 0x132410b8635067e 0x20ac0f88795105e 0x2a7a0f8c09b001a) (w 0x287c15880410352 0x1d9a154c5910472 0x5ec046c48b011a 0xaa43d8826f0f2a)) (q (w 0xefc1d387771046 0x165c41784c906de 0x20ac04284410b22 0x232179c09b001a) (w 0x11042c887950d76 0x132444087ca811b 0x20bc04d800d1056 0x102c4de808d0f62)))) (q (q (q (w 0x7c417988310b66 0x206c04282a9010a 0x176c3e5408d8136 0x26c046888e83e3) (w 0x62c1998434811b 0x34415862f0f96 0x7c443c42a98136 0xaa40a4877704e6)) (q (w 0x18bc264808d0b32 0x7c6006882b0136 0x1ec4418829310ed 0x15f42648881174e) (w 0x26c04687cb042e 0x1bb2154c00d1056 0x287c5e683170dc2 0x21f44ed89370ada))) (q (q (w 0xa4c2db88f70eee 0x137c41882730472 0x24c45d388790f62 0x7c43e585db1102) (w 0x2142c882170552 0x18bc264808d0b32 0x26c2be800d1056 0x804036807c810b)) (q (w 0xabc0a4888e80db 0x1e5443e806d03e3 0x3404d808d010a 0x1ddc02c888680db) (w 0xcbc3d8822f17e2 0x13242cc806d0526 0x92c38c86970bb6 0x18bc04287950f96)))))))) (q (q (q (q (q (q (q (w 0x15f4006882b011a 0x9fc0f8406d8136 0x20c45d388ed041e 0x1c6439384c900da) (w 0x18bc04687cb0496 0x26c2be800d1056 0xff4199842a80db 0x2162728a110a1e)) (q (w 0x52420584f90eed 0x186a0f8c4350856 0x137c2a7808f065e 0x20c40f883330a1e) (w 0x176c264806d010a 0x1c8433887190e4e 0x23431787cb0496 0x26c2be800d1056))) (q (q (w 0x36417809b0772 0x1dd2036c0310ec9 0x219a042c0b501a6 0x6c2036c06d0766) (w 0x13c450f81cf043e 0x5ec2c8800700ae 0x1b44718830811b 0x108c5a4406d82f6)) (q (w 0x26e1bd875f01fe 0xee443385c70651 0x15c52582df0136 0x24ec570823b0d7a) (w 0x1b405f8593049a 0x73e0a480fe8137 0x26c10188670772 0x93411d86bd00ae)))) (q (q (q (w 0x26e2c980bf15c2 0x2fc49d806d1731 0x1ba204dc09b0b26 0x13340f941f18d2a) (w 0x20c442a886907d6 0x163404d806d0062 0x123c0d187b880db 0x87e1d9883083e7)) (q (w 0x1b603688670136 0x8e40d1826910ad 0xaa64ec88688137 0xbce018858d0c71) (w 0x1e1c1db83b110ce 0x2c418430980da 0x1c5c43343098612 0xc2603683090623))) (q (q (w 0x92c4cc864910c5 0xeec40243178c42 0x1b43c383090622 0xbc62de82f080db) (w 0x1405c82d706fd 0x110423e43098b26 0x11e0b780468623 0x22b20b7c6990311)) (q (w 0xc840334189847a 0x1aca190c0930a82 0x9b40b68b0d12ce 0xd7e322828a8653) (w 0x1f9a1c4c6331349 0xaba08ec11d0cae 0x119a277c6490292 0x87448e44678882))))) (q (q (q (q (w 0x11ec3e48b54843b 0x10c227cc44108fe 0x4c420d45038fd6 0x149617d83470862) (w 0xaf2188c5b90621 0x504040453786ca 0x16d44354141828e 0x1644db454f86c2)) (q (w 0xfea2d2c1cb01e6 0x14243fe45c78472 0xaa22fec305057e 0x189443242a98c52) (w 0x17f2154c2a910ce 0x5cc0bc82b10526 0x1d411c88c1010a 0xdc40d185bb0b8e))) (q (q (w 0x1642e3437184d6 0x68c13583710396 0xdc6324885e84d7 0x98c2ad80f10499) (w 0x72c02c8397065a 0x3e2153c239054e 0x171e48e837912fe 0x1b0405e83b31045)) (q (w 0x171c0cd80d301b6 0x1b022fec2a7033e 0x2bec042805905e2 0x66c11c85fd01fa) (w 0xe9c153819f123a 0x36c4fd82f08bfb 0x20d41f489dc8c0b 0x191c3b2883f107a)))) (q (q (q (w 0x20ec31e85b11642 0x18142fe83a104d6 0x60c0cf8239123a 0x191c5514605854e) (w 0x67c2e385fd0c0a 0x3ca153c2a70336 0x251404040f3843a 0x264210ec0d704c2)) (q (w 0xa9c2d2807d053e 0x67c153821c84c3 0x7144db421d84c2 0x98407982a700b2) (w 0x3ce079821d01fa 0x70402c839704c5 0x247407e81c581e6 0xac21a421d91ea))) (q (q (w 0x8740698a868057 0x294c41e426181e6 0x91c07f42a78742 0x158c19645a581e6) (w 0x20b22e3c5b10ba2 0x156c2b48b2b0736 0x20ec366832d02ea 0x3c41cb85c7101a)) (q (w 0x3cc01380590392 0x24e2078c21d01a6 0x1d9419685631732 0x3bc1cb82610b62) (w 0x16940a489f7028a 0x3be10e80f301e2 0x3be07780db0439 0x3ca078c8f513e9)))))) (q (q (q (q (q (w 0x5e4079414582e6 0x726409839682eb 0x524277821d8c92 0x2e240428af684c3) (w 0xe9c360432d81e6 0x171e14889908b4b 0x1aec35f816311f5 0x262c30e45d18366)) (q (w 0x2e1c26685db07d6 0x10e42e886d311ba 0x1b041aa86bb0d7e 0x3cc0b181b302ea) (w 0xcb42c0826b0b32 0x2160a2808501de 0xe5c0a2c34d0869 0x3c20bac41b079a))) (q (q (w 0x3ba042c08501b6 0x36c06980270b4a 0x5cc0798085038a 0x164c5eb408581e6) (w 0x3ce31d85ca81e3 0x164c52541c58b6e 0xcb605b88de84d7 0x20722d2c34d0125)) (q (w 0x154413d45d1863a 0x4043a745fd8aae 0x51c0154605820a 0x99c36f85ba8057) (w 0x8e4020426384c6 0x187626f89308c1b 0x149231dc0ef0f41 0x15045f584db063a)))) (q (q (q (w 0x24403682a310ca 0x7cc1cb8293010e 0x2144460827f0136 0x9a411381cd02f6) (w 0x68c24785bb0472 0x7345d2896b1076 0x68c11c8269044e 0x1e8442f848f0b76)) (q (w 0x26e1da882c810f 0x89e31d81f38f06 0x11141cb89a915e9 0x9a60d182ff0916) (w 0x10dc39389b50ff9 0x160c5648af10e32 0x25ac43282a9141a 0xa4c43385e1174a))) (q (q (w 0x14342dd81a304fe 0x214404384c50fae 0x58c3d0863b04d2 0x1e842dd81a3150a) (w 0x27a425b81de810f 0x23841b0844902c2 0xa3c06080b91402 0x230413585930526)) (q (w 0x68c11380870472 0x21e3d0863b0b76 0x20ea113c6b904d5 0x8e44ef82698752) (w 0x1f4148863b0f06 0x1ac42bc426b8f42 0xc641bb42ff8896 0x14f426d8377863a))))) (q (q (q (q (w 0x2d642c982ff08da 0x8e424d83b5105a 0xd8406144458706 0x16440ef824d05fe) (w 0x22c151844513ca 0x2a144c1805b051e 0x73451482390f06 0x30e003800f0396)) (q (w 0x18ec072807300b5 0x16f413587a10396 0x22c1d08020888b 0xe5c15082a30836) (w 0xc1c22288f10522 0x3c13587a10396 0x11162de883b000e 0x77c03d80e511e9))) (q (q (w 0x159c2de8161088a 0x21c31d800f0186 0x28a411c87a104d6 0x11161fe80208187) (w 0x30c236c2270135 0x1e0a061c63b0f06 0x25ac41d863b073e 0xdea25bc0c3174a)) (q (w 0x14961b2859307ba 0x17d438f86d71255 0x17842c184cd0a4a 0x20b435c87d710ca) (w 0x2e940b98851096e 0x219c061816302f6 0x30e3d080871452 0x19244338a5310bd)))) (q (q (q (w 0x2d1412544b78c86 0x195e42282ae8a4b 0x190c32b46778c92 0x1a061d0883a8caf) (w 0x30c0cf82930cae 0x195a358c7a104d6 0xa4c113882d0762 0xa4c358891b174a)) (q (w 0x67c135863b0f06 0x1ac63d080c30336 0x89e11383b11059 0x19643a782cd0ca5) (w 0x115c1ff84ed09d6 0x1b5c507899f0c06 0x1c6438f872702a6 0x10e42c184cd04fe))) (q (q (w 0x214404a891b1202 0x89c0b1817b174a 0x1e0c3b087f50c4e 0x30c0cd81830c76) (w 0xbc404180870866 0x1f5c2f082390f42 0x89e43286b110ce 0x89c3c183a51075)) (q (w 0x11b43c142278c76 0x1e84061819b0c76 0xe5c1a683208337 0x12dc52982af10be) (w 0x5ec0bc885110ca 0x66c0b181c10386 0x1ac44338227108a 0x21c13580c3033e))))))) (q (q (q (q (q (q (w 0x1ab449340878f42 0x30e27581db0956 0x19a438c83c30be9 0x2f820cdc6ab0d4e) (w 0x66c13d83c50792 0x70614287d68337 0x1840e1c22f00d1 0x1894292406180c6)) (q (w 0xcbc3098812844f 0x192427f88450cee 0x7bc08785f484d7 0x1a9c342871f04fa) (w 0x114436986db0dae 0x72190c5db0b06 0x1c9438f86850dae 0x762c1864b0e32))) (q (q (w 0x1dea1e1c45d10d1 0x260c47c404b8096 0x8e4410824d017e 0xd841b285690b26) (w 0x11cc0fd8192878b 0x22740cb41fb88de 0x28820cbc3610b7a 0x167445343c984e6)) (q (w 0x25e119809687ff 0x6600c801f0371 0x136200fc0c51611 0x1104234846b090e) (w 0x10ce34486588467 0x3a21adc55506b5 0x145a22bc36506c2 0x17843b843438686)))) (q (q (q (w 0x11be04387bc88db 0x12ae1dd83b90f05 0x24a225bc3a31045 0x16ec3fe44ed8432) (w 0x1a7a28bc4490352 0x8d444145258bc2 0x1e8a2f0c5e104f6 0x7e231dc865149a)) (q (w 0x15fc18541f983fa 0x64e219819283fb 0x1cc09f812f15f9 0x8bc1428926827f) (w 0x192e384885c8617 0x1a260a48643055d 0x1a7e31784c90a21 0x1ac63178bdf1176))) (q (q (w 0x132419e88bb0a89 0x1afe46681b08d67 0xd3c04880750116 0xde2048c53f062a) (w 0xafa1a7cb5f16da 0x4415d43798892 0x11fa360c0130012 0x1ee427a85b905ba)) (q (w 0x26bc41482cf08ff 0x13342fa46e18b1e 0x20aa374c5830baa 0x1a0c09e46eb8196) (w 0x16644bb413d8cd6 0x214c24b87a28d07 0x195c1078b46892f 0x152c2a187850c5e))))) (q (q (q (q (w 0x1e1c2cc850509be 0x2b43c245438b2e 0x1da42a18635067e 0x2b611c85991182) (w 0x23043b4833f0315 0x1e1431082390b32 0x2b430d876d0c86 0x25a2056c5970f0e)) (q (w 0xa4c05645438b26 0x102a056c5970f0e 0x1e1c056854b8772 0x2b62cd87790b2e) (w 0x1e1c2cd854b0ef1 0x1e0427d8b8b0b2e 0x165c3c38599015a 0x152e1d98776815b))) (q (q (w 0x1dda02ac4d500a9 0x8641a145998a9e 0xbbe17789ea8687 0x166616f83b30b31) (w 0x223439388ab0b41 0x175401e87090d2e 0x1c542cc87870c46 0x12ac3c2826f0b3a)) (q (w 0x193405945998b7e 0x166200cc019012e 0x22a42e24097877e 0x1a5c33687090167) (w 0x1666137859d0d3a 0x152431ac88d0c95 0x9bc4aa87430c97 0x18d44f5464d8b32)))) (q (q (q (w 0xe9c41e46358afe 0x1bc41e685d08e1b 0xd3401084350a7a 0x9ae157826b065e) (w 0xcac14f840f0ea5 0x55c310814904d6 0x1a2c38485c5007a 0x15f4137859d049e)) (q (w 0x53441f41578b22 0xabc19587cd0696 0x22343a1827f0292 0xee40ab869704de) (w 0xee4324818d012e 0x5341778834829b 0x5361d3870d1072 0x268c389869106ad))) (q (q (w 0x6340a6859d04de 0x9ae172851482af 0x19c423a82170c5e 0x268c384888d0e22) (w 0x55c0c6826f0b3a 0x85c0a64157829a 0x223438880b285cb 0x9bc2ce868b0cba)) (q (w 0x1bd417685148167 0x16742e288a9111a 0x9ac23a42ef84de 0x1c24388888d0ce2) (w 0x6342ce82e505de 0x9bc0598357029a 0x195a135c14d031a 0xbbe03d8297063e)))))) (q (q (q (q (q (w 0xd2e05f839d105d 0x55c41e814901f2 0x9621abc0970772 0x3fc117804512da) (w 0x31407480b50fb2 0x21a40a482ef06ae 0x9bc0d9859d049e 0x14341dc8097031a)) (q (w 0x534135862902ae 0x27c07f40b585ca 0x2764430409f81fa 0xe540628afc829b) (w 0x93c277827f139e 0x2bf20abc1490366 0x55c114832b01b2 0x53206cc1490366))) (q (q (w 0x9bc2df80d90552 0x36605a83b9012e 0x31412c864b0cdd 0x83c0dd804501fa) (w 0x1934059827f055e 0x634137859d01b2 0x2ce04b83b90292 0x36610782e70375)) (q (w 0x6a07ec68f0fb1 0x1b2c329866b042a 0x182c1e1401b8d92 0x4040eb801b080a) (w 0x17f413c81050206 0x364157827f01fa 0x155c2a8843f0076 0x1cb45d583ff08ea)))) (q (q (q (w 0x19fc32e866d0e12 0x1a7434b869b0b32 0x16740a480b30d32 0x2d41c1818d04de) (w 0x1f5200dc0970772 0xcbc326834d0c5e 0xc4c26e87dd04fe 0x25c0a48021085e)) (q (w 0xee405a801b0816 0x79c0f281b48077 0x1c6c32e82790bea 0x255434c869d0cfe) (w 0x2ce2ed822f031a 0x186c2f385270401 0x2cc13f87dd0d12 0x524010842f07ba))) (q (q (w 0xb643cc40b38816 0x16d4473838d018a 0x15f4059803a81b3 0x2d400d809704de) (w 0xecc006403b8772 0x11d416c854f0167 0x6342ce869d0cda 0x5361dc80b50036)) (q (w 0x26b201dc03b0fb1 0x3642b787dd029a 0x9bc2ce803b045e 0x2d400d840b031a) (w 0x27e406c401b8772 0x17142a485810afa 0x102c2d0888d0e12 0x2d40c6826f0b3a))))) (q (q (q (q (w 0x6c31085990772 0x1c2420085c48077 0x9bc2ce85a1111a 0x6c3108599016a) (w 0x154430087da81b3 0x1c24446872707fe 0x1f2c2c0814d90ba 0x25c2ce8a2b155e)) (q (w 0xff401d86210c6a 0xee406c8421016a 0x15f40a640b58036 0xec310859d016a) (w 0x2d600d80d907fa 0x155c42e88af07fd 0x36600d86210a92 0x2fc3858b0f1061))) (q (q (w 0x52443480f908ba 0x96405a80c50ea2 0x18842cc803b01b2 0x167404b83b90036) (w 0x7c200dc18d04de 0x17bc2f884a707da 0x1ba01dc5db068a 0x92c01d406f842a)) (q (w 0x1d44094870b0e36 0x1c2450c818d0d2e 0x9bc00d824f0bb6 0x9f201dc59d0afa) (w 0x25c400640979106 0x20f205ac1490c86 0x31405a80d98736 0x186c205859d04b2)))) (q (q (q (w 0x137c0c6803b0c86 0x1a5c4aa827f0036 0x2d6117826f0e12 0x21a2037c21700dd) (w 0x1a5c0c68751016a 0x2d601d826f0e12 0x186c2058bcf0f09 0x9bc11782590c86)) (q (w 0xec05a88690b3a 0x6343a8801b09be 0x1c2434b895504fe 0x203a01dc22f04de) (w 0xef43c240b58afa 0x1674137803b016a 0xacc15b8472829b 0x4d4087873e82af))) (q (q (w 0x129c07b827d03de 0x11400c85e30952 0x6e40a9806f042a 0x1d4409486a7036a) (w 0x2554141824f12a6 0x8bc34b8259018a 0x3ac0c6888d02ae 0x5b438388528033)) (q (w 0x20bc05f801902c6 0x167413780b50036 0x1c4c34886850cc6 0xebc0a6803b0e12) (w 0x58c40a40198076 0x73c38380c5008a 0x167441780bf12e2 0x15f42c0818d04de))))))))) (q (q (q (q (q (q (q (q (w 0xee1dc8aef0292 0x15f4037c3bf0f09 0xec137859d0b8a 0x167400c85c5045e) (w 0x5dc4a8403b84de 0x25c438380d501ef 0x2fc1b0837d0292 0x2a845ae410f8b26)) (q (w 0x4d62ee8a308253 0x1b520a6c2b906f9 0x7740b041538c5e 0xd420abc44b0332) (w 0x840ccc42f0626 0xa141d488928373 0x1bac39488390b7e 0xc458a889483bb))) (q (q (w 0x141a0eec6eb03ba 0x20e40ee87bb010a 0x16fc3eb86eb0e52 0x24e20f2c3ad03bb) (w 0xe6c41c41e7919e 0x7940f8c647119e 0x217a0eec1dd0b1a 0x79641581dd0766)) (q (w 0x20e2135c3b31055 0x5ec3834283874e 0xace49d87fe8553 0x2fc15bc3bf0f01) (w 0x7940ee885f05cb 0x1e02173c1e50552 0x73a177c8391016 0x8f400a82b700ae)))) (q (q (q (w 0x217c0f28593022e 0x2e64126401583ba 0x164c173893b002a 0x217c0f282e503ca) (w 0xee442f401583ba 0x17ba00ac01503ba 0x9cc1e481bb03d2 0x13451241dd80a2)) (q (w 0x227c43a885c809b 0x16340f841e58b02 0x7a6135882b10be 0x7c613587f310bd) (w 0xb9641583ad03d1 0x20f2173c88b15c1 0x2fc5d943138752 0xd462c686e6865f))) (q (q (w 0x110a189c3130f09 0x543cf4357892a 0x1c2c38d8a3c877b 0x26433043c388ba) (w 0x189c310800a8133 0x189c319886303e2 0x3c12083d683e3 0x74635f81d0801f)) (q (w 0x1df21e4c2b908d1 0x32a1ebc8350752 0xe843d943ff912a 0x191453d85b10b5e) (w 0x13bc0ba82608803 0x5d60a482d10656 0xcac29a813f0041 0x4b457e42618292))))) (q (q (q (q (w 0x2f9c14e440580e6 0x8421a83cd0836 0x10143f98075069a 0x2b3c2e7826109de) (w 0x10862008a430292 0x1634467839b0f65 0x9fc1ae8421072e 0x2b3c2e7826109de)) (q (w 0x100628684011486 0x27e002805d013d 0x2bf404f8a7f01d1 0x5242028401049e) (w 0x273c2e7826109de 0x1fcc2e7826109de 0xffa210c401049e 0xd721ffc031075a))) (q (q (w 0xffc1428627166a 0x21a21ffc50d099a 0xa2c1ff8a831802 0x10043f9850d0b1a) (w 0xa2e2df87d70842 0xd741cc8a7f1069 0x14341458855050a 0x1f5c21084010fe6)) (q (w 0x2a4c3e386450b7e 0xd7610382ae8517 0xa2c189ca7f0625 0xed437543998c8a) (w 0x1fcc0188787112a 0xffe28686450516 0xd1c4248a970869 0x265418082d705f6)))) (q (q (q (w 0xea43cb43018ad2 0xffc1cc85d50fbe 0xc041ee8acf06be 0x27c444a85cf0926) (w 0x32c3f986450b16 0x173c24983d7076a 0xa2c1da80cb13e2 0x1de2065c3bb0c8a)) (q (w 0xf5e065828b0736 0xc0421c83dd1011 0xd7c2e784930efa 0xf5c3bb858b112a) (w 0xffc2ea86450fe6 0xa2c3e387690732 0x32c3bc83a10196 0x32e3228a7f0516))) (q (q (w 0x2f42145c65b0981 0xefc4334301868e 0x24c1cb435f8196 0x5b426688068733) (w 0x564029818087af 0x2dc41fd82a3055a 0x172c2df80ef0472 0x26244bd40538b5a)) (q (w 0x2352077c5830986 0x16ac07941598c8e 0x60632385ca81e7 0xe3c1b3813f0831) (w 0x9fc33b413f8726 0x137c27e886f06cf 0x3fa1c9c5970baa 0x257a02bc0bb00ae)))))) (q (q (q (q (q (w 0x163c525837d06ca 0x100611d881887ff 0x233a20cc24b0fb5 0x10fe2c684218c8e) (w 0x1e9406580fb10c5 0x29ea221c86900da 0xc4221844b8c8e 0x11d601886388887)) (q (w 0x115a221c44310cd 0x263c013805d00e6 0x5d419281cf0ffe 0x2fc324880b0292) (w 0x5d431883c282eb 0x179422985510582 0xd7c3c3816d099a 0x117438588e910aa))) (q (q (w 0x5d6221806d0f4a 0x21540ba89d91299 0x1e94434845d0e16 0x110c10f844300da) (w 0x1c6c2be8b9682eb 0x1b43d2845d0e16 0xf0e43484430c62 0x1eac1bd88a112bd)) (q (w 0x218c25d83dd017e 0x92c43d88ff1062 0x5d42c8889f0032 0x1174385871b0afa) (w 0x110c03687a510d2 0x25241a686ce8033 0x1a440e7809f008a 0xc5c1e181490e26)))) (q (q (q (w 0x15f422e870b0e36 0x276403687a504de 0x110c43487db0032 0x5fc0bb86bd02c6) (w 0x87c221401982ea 0x87a00cc019043f 0x1c1c418431786da 0x660ba8019062e)) (q (w 0x6600c80bf043d 0xffc52580d301ed 0xecc41880bf064a 0x164422180190f82) (w 0x106200cc3c302ea 0x1174385871b0afa 0x2764431806d0f4a 0x21a400c878706be))) (q (q (w 0xcfc35940198886 0x85c264838880db 0x5d6214853e81ef 0x1bdc38d83e90bd9) (w 0x160c26185d5158a 0x1c843388ac4843f 0x80c0658015062f 0x1324065801516c6)) (q (w 0x32c00c801507d2 0x1c8433883de8407 0xcfc287435f89ca 0xfa45b187210ce2) (w 0x139406581f10992 0x2c8441a83898f3a 0x1eea1e1c0190742 0x16bc00144198382))))) (q (q (q (q (w 0x117615687fe8887 0x1fa2221c3610886 0x110c1e144938382 0x115c54783508787) (w 0x3fc07c80530aee 0x162c05f845d055a 0x7c400c821f00a7 0xf0c22680cb0406)) (q (w 0x27cc540805286a3 0x32c22682030b62 0x32c2df80190832 0x3ac1e183511126) (w 0x1f3a101c0cb0b7e 0x29343d884e50662 0xcc606581f1010a 0x209c3ce835f128d))) (q (q (w 0xcc43ca8217003a 0x1f843a580cb03e2 0x1f5c00c82031622 0xcc600682038b7e) (w 0x20d21a8c3890031 0x87c4f883510742 0x87e00c80cb03e2 0x87e10f85ad1129)) (q (w 0x24cc10f84191125 0x32c07582030662 0xd2101c0190b7e 0x16340068895017e) (w 0x8201ac6470b9e 0xd210fc43516de 0xcfc12842038406 0x1efc4298285098a)))) (q (q (q (w 0x1e8c31d8085176e 0x2fc01a87d70c5a 0x6406583bd0b7e 0x946101882f0406) (w 0xa9a198c203105d 0x15ec029845d06c2 0x5b422680cb10c2 0xe8441e40538366)) (q (w 0x214c00185af054f 0x944198803500a6 0x1f5a001c0190406 0xf7c37a8697160e) (w 0x18b427285bf042e 0x3145c287bf031a 0x16bc143813f0f46 0xb7c07583a1107a))) (q (q (w 0x6406588610f3a 0x191c46780d8806b 0x104c0018853006a 0xdb417240358b7e) (w 0x4fe1d6800280a7 0x2ac20c0c5890301 0x6e401080730116 0x5242d785b10196)) (q (w 0x253c50842038c8e 0x16142ea820307fa 0x60400c86250006 0x1caa0c0c00307d6) (w 0xe341fe8a11145e 0x80e31285850baa 0x20d2128c059069d 0x158410143318736))))))) (q (q (q (q (q (q (w 0x191c19885af119e 0x4fc00182df0302 0x112a01ac019006a 0xb9401a85ad027e) (w 0xd6001836d0196 0x1fa09fc163036d 0x743eb407f89ca 0x83c4ba8226803b)) (q (w 0x191c2df8b1b0fae 0xd6441e418189ca 0x112c21f85ad0302 0x161c26283ad0292) (w 0xd601a80030032 0x32c01a80530005 0x13ec290821e8007 0x164435d824c806b))) (q (q (w 0x3ce079800280a7 0x10fc3cb839f0ed2 0x6063d0858d075a 0x75c08281010515) (w 0x1c7c13c827b0bea 0x602101c5db0d56 0xcac27741818766 0xa2e0698b5c843f)) (q (w 0x1e5c3b4810f1015 0xee4087c3a7077e 0x1da2198c1810f2a 0x10fc1dd87f30006) (w 0x2b621a7c3310f42 0x1da21a8c0190062 0xd442fc80030752 0x6043ca834f0f2e)))) (q (q (q (w 0xef20c0c3310f42 0xd3e3d083318196 0x158c2ba80271371 0xd660ed85e086a3) (w 0x9e413d81d70c09 0x10ec25f845086bf 0x5060a0890e8713 0x239403885b905b9)) (q (w 0x1b7456f80e680e3 0x6740b040e78246 0x14f424f84fc8247 0x14e21e1c0cb0a82) (w 0x101c217441389fa 0x97c05180e28833 0xa1419d40a3825a 0xcee2be85cc84bf))) (q (q (w 0x110e2c783f1127d 0xfec01485630701 0x2f605e8bb901fe 0x2d3a1c0c39f0ef9) (w 0x3545ae444b81a6 0x11765ba886088a3 0x1ef413686e70f05 0x11f40d38844894f)) (q (w 0x140c28e8941085e 0x12fe0a585a4834f 0x32c47183a90f05 0x12e226ec0cb1076) (w 0x5762b28a0502ba 0x199416e840d1399 0x14e40ae847b0656 0x32c16786e109ea))))) (q (q (q (q (w 0x163c41484670882 0x164c173415d8c92 0x12e640683fa85cf 0x9b434b8b9f0fad) (w 0x148622087908a0f 0xe5c14f834d0a81 0x15061ee86e88a6b 0x15261b183ef06f5)) (q (w 0xb86195822905c1 0x8bc030813900d1 0x4e65c98ac280d3 0x180a2a7c39d104d) (w 0x1a5410a8a39051a 0x158e2b8898c8aa3 0x6441a8b330f6d 0x15962cb859b0b3a))) (q (q (w 0x17ba205c40b0031 0x18fc00c45819516 0x16445f186ec8b0f 0x1eaa2c4c17b00d6) (w 0x162404684f10a5e 0x1254006859102f6 0x163c17e88008a5f 0x2c409d81148b13)) (q (w 0x262c403816e8b17 0xc2c1f6835882df 0xa1438f86ab0dd2 0xa45244359845e) (w 0x2c922ccc1d3049a 0x15240ae459b868e 0x164c5338b9b08c6 0x19242cd82d71492)))) (q (q (q (w 0x16e420381a682bb 0x24640bb89af09ba 0x11040ae86b906ea 0x19242cd859305ae) (w 0x69e2c9894082bb 0x114c00c86d90dd1 0x14e425d816d078e 0xf741f787e309ea)) (q (w 0x69c42888650c92 0x166c0ae800705a6 0x5763d086490582 0xb4e3fa80cb0fe1) (w 0xb5e3c180cb0f01 0x16f4070840d0721 0xf1e204801881c3 0x10263b080cb0eb9))) (q (q (w 0x292145c0b70515 0x1ff2052c0e914e2 0x2b6c00144dd8882 0x6fe0df86648b43) (w 0x23020f8c0cb03e1 0x7d40a845a58472 0x7d62c88a1e82a3 0xa1e2c56f0789)) (q (w 0x30407841c5838a 0x16ae06589ae81e3 0x23ca2d6c5370ec5 0x30445f455f8abe) (w 0xe03b80028b63 0x29e203bc5910801 0x165c1b7440186ca 0xc261b2830886df)))))) (q (q (q (q (q (w 0x1012046c4950119 0xf942c54125824a 0x172e49d899c8b17 0x9522bdc0cb0af5) (w 0x85c35842558b4e 0x140e32485028b9b 0xa2a29ac2a30a69 0x167c2a3428b800a)) (q (w 0x1746065849c8a8f 0xb1a191c5a30645 0x148c01a42c78b0a 0x148e2d18524806b) (w 0xc82061c5e30185 0x17640cd4321899a 0x98629982608337 0x62292c23f12f9))) (q (q (w 0x16d400c45338b6e 0x16de2f380188b6b 0x622ecc5e90031 0x18f400c45b38b66) (w 0x178e32080188bbb 0x622f2c6130031 0x13dc00c44fb89f6 0x13fe27f801889ef)) (q (w 0x622f3c60f0031 0xa4c00c45e98c22 0x141628280188527 0x6220ac4150031) (w 0xa6c00c44118822 0xa6614c80188537 0x6214ac2950031 0x140400c4297852e)))) (q (q (q (w 0x17b632180188a03 0x62207c40f0031 0x185c00c45ef8c36 0x180630c80188bfb) (w 0x106a00cc6150031 0x17e4284441b8bf2 0x142e2fc850a8a13 0xa722f5c5f90bd5)) (q (w 0x17e420e429d8bf2 0x89e1428226883b 0x15842e784910719 0x11d62058475100a) (w 0x64242840b05b9 0x17ba242c4470a02 0xddc426449189be 0xf741eb456186c2))) (q (q (w 0xd84205865e8b9f 0x180e11288b48bf3 0x1f3c0ed864f147d 0x1c9c0fb830b046a) (w 0xdf2302c2850d4e 0x20ec5ac80db0252 0xb0c187412986da 0xf9e26783e700ca)) (q (w 0x104a0afc44902bd 0xdcc12644138442 0x133e11d859302be 0xf343e481ad07f2) (w 0x16cc2fe8019052a 0x14f2305c4fb0bc6 0x17bc1dc841f09b6 0x4c0d68191052a))))) (q (q (q (q (w 0x182c2ec85b70fc6 0x121c27d85e30196 0x93405f886c8c17 0x1a340da460f87ea) (w 0x5b44168807094e 0x21443d083ad099a 0x83c1ee860f10ca 0x17bc2ae840f082a)) (q (w 0x64414b823b0bfa 0x182c4e8832b037e 0x16cc0c180cb090e 0xb720dac4fb0bc6) (w 0x11242f7847b082a 0x16cc1958191052e 0x11ea0dfc4fb0bc6 0x15b42ec85b70d82))) (q (q (w 0x133c1f944158b66 0xf3420f87c9035a 0x10542fe8019052a 0x6d40df89d10a7e) (w 0x6d62d985e309f6 0x11ec16e854307f1 0xaba0dfc4490476 0x6b410383f70852)) (q (w 0x6b20dfc53f037e 0x164c1f7815f026e 0xfd40df83cf0a7e 0x11241c88872826f) (w 0x81c14e81ad025a 0xf3c09b8429055e 0x14fc0da81bf079a 0x20ec1cf82d6826f)))) (q (q (q (w 0xe4638e87bc837f 0x243f180110e71 0x14340df43f38026 0x27840df43f58196) (w 0x1da2224c0cb0a1a 0x25ca253c26f04e2 0x182e50a87e304e6 0x1de2307c2730301)) (q (w 0x176c3ef8969074e 0x1df411c85930eda 0x183c3c2876b0ed2 0xd7a308c3dd094e) (w 0x114c161852d06ce 0x6ac16e88ef1316 0x1a1436b88c70fda 0x1c9438f83650d4e))) (q (q (w 0x16ec3c889690e32 0x1f5c2ed87df0bea 0x164c13687bd0472 0x1e8416b858302da) (w 0x21943fa876110a2 0x12ec1ee850d0c22 0x12c426984a50196 0xc7430583f9095e)) (q (w 0xa4c30043678196 0xb641c6460b8a66 0x292c239807b13fe 0x110422f8183035e) (w 0x15e45428267086e 0x117e2c8823900ee 0x14fa239c5bd13c1 0xa3c14f834d0a16)))))))) (q (q (q (q (q (q (w 0x110422d8611872e 0x182c239857908be 0x17d42c88719111a 0x2b43b685db17ba) (w 0x129c3b586490472 0x1e143c187770afa 0xc1c06584bb07ba 0xfbc1e783d1079a)) (q (w 0x5d4157445f86ce 0x277c0d7832b0412 0x110422d8611150a 0x16f42c880770af2) (w 0x8e430583f517ba 0x1e84416826d0f7a 0xfbc22f860f0c92 0xc1c1e683d1079e))) (q (q (w 0x12e203bc0cb06ce 0x2bec2ea88510fbe 0x841e6840f0b56 0x87c114853101ae) (w 0x32c43283dd09de 0x21620bac6490292 0x16ac20d88510fbe 0x175414883dd079a)) (q (w 0x32c43281750526 0x5d41cb834d0042 0x52432480cb0f7a 0x2c1c0c6831082eb) (w 0x2040748295040e 0x2bf404f8125018a 0x1474298834d055e 0x1c6434b80210a56)))) (q (q (q (w 0x2f7441685850bea 0x1e8425d83dd07de 0x1f5c2ed824f0292 0xc4606588650c92) (w 0x2724157812508ad 0x844b880ff0a62 0x16ac1fc80bf0b26 0x524324831d0622)) (q (w 0x202c0744311849e 0x25c4173812f06cf 0xc441e685ab07f2 0xc740a48175049e) (w 0x5d606587a100ee 0x87a1fac5910a41 0x722099c1490266 0x4ca0e4c6490292))) (q (q (w 0xf4c0e4821f01ae 0x301c099c31d07f2 0x6a415d41c9863a 0x258c158870305be) (w 0x41c010841b1416 0xe5c148834d1772 0xf4e0a486490526 0xf4c10f80d712e1)) (q (w 0x7260a481c907de 0x87c22bc0d704cd 0x8222dc5690aee 0xd341fc83610836) (w 0x116c14983970522 0x52418e81c9079e 0xdcc1e941c98c92 0x106c03c804107f2))))) (q (q (q (q (w 0xa441a68021079a 0x19240a48293072e 0x4bc4b883f88083 0x14c40a48021079a) (w 0x192418e84ef043e 0xf4e0a48404825f 0x12bc4b885930149 0xfe42f4840b0bce)) (q (w 0xff41e689c113fa 0x9fc3df8149063a 0x202c269877e814b 0x27c1d980e9001a) (w 0x294010834d15fa 0x4bc1e985c30b82 0x2a342fa87190e4e 0x9bc0e487bf1742))) (q (q (w 0x5d425d83dd0196 0x60403b81490c92 0x17642db896080ef 0x4be0428076814b) (w 0x1e143be86231745 0xf141238b9882eb 0xfe403b84d30b26 0x136a0e4c31d060e)) (q (w 0xc740e483c582f6 0x13fc2f741c980ee 0xabc33b842307a7 0xbc2202c6490526) (w 0x16c00280e51692 0x67c33e81cb05be 0x19dc0a581430846 0x8943248603055e)))) (q (q (q (w 0x116e324802085e3 0x72417882a10439 0xcea10ec077025e 0x170c1df878515f2) (w 0x9fc10e83fd0b2e 0xf74112840505e2 0x1dc0d980cb010e 0x16a097c1c9025e)) (q (w 0x72629f81d3069a 0x197a10ec22500ed 0xbc636082dd079e 0x7243b3832d0571) (w 0x15ac2ad82330052 0x4b409582f108f6 0x10a41a682af0102 0x74c220853f083e))) (q (q (w 0x123c0e6819d0342 0x1dc269821d0c92 0x4ae03b817b063a 0x4c43d7421d8996) (w 0x16cc00c85fd083e 0x123c46c42f1891e 0x30449d89c8865b 0xfe40e9845f8b26)) (q (w 0x10041fc447382f2 0x14c40388473060a 0x1dc247831d065a 0x192410e83070256) (w 0x10a41ae81b080e3 0x1924112853f0bee 0x1c038812f00ee 0xfe422f81ca8257)))))) (q (q (q (q (w 0xc74103817982f2 0x876269830700ee 0xc1c03b831d02f1 0x1c09781b109a6) (w 0xb5a0bcc2af043a 0x1c54065850d04d2 0x108c0a480e3071e 0x1409781790286)) (q (w 0xb7c095852d0a52 0x4b4074412b80e2 0x87605f82b282f3 0xa54040432d87f2) (w 0x524196435d852e 0x1dc18384d3071f 0x4c4040445f863a 0x19dc42280930042))) (q (q (w 0x5840ab852b038e 0xc1411d81730392 0x12bc18e840100ce 0x894324812b0966) (w 0xc1c1fc807708be 0x9c44b9412b863a 0x4c61f7877f0fc6 0xa541ae88451025)) (q (w 0x6c20abc6490bde 0x2e340e48207000e 0xabc26d849502f6 0x136a003c2250c92) (w 0x1c214853f092a 0x1dc18e8649044a 0x1e0958071025e 0xb520b9c5591795)))) (q (q (q (w 0x1ac2ac846911c6 0x14b426d8591011a 0x4ac1e2800700e2 0x5ca038c31d00ee) (w 0x5ce47184f100d6 0x1c426d81b1892a 0x1dc09583c5000e 0x1641ae4007863a)) (q (w 0x166105850b03a2 0x1d0423480291795 0x32c2c881730262 0x82426d81d3039a) (w 0x12b428f83c5039a 0x1dc09780070a32 0x6c3df4007863a 0x1844104874480e3))) (q (q (w 0x1014099850b037e 0x1464286823907ea 0xf441e684db0a3e 0x146c1f7800d079e) (w 0x32c18e84ad0fc6 0xc441e2817280ef 0x147c28c83b50f06 0xfbc00683cd09b6)) (w 0x146c18e84ad0fc6 0x1de06580770f7a 0x12b8766 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372529668),(1,1121522215726538905),(3,1085497817156026425),(4,128657491853445),(5,140754200207486),(6,17181605972),(7,74355948493302104469954663),(8,128657491853459),(9,128657491853475),(10,16107511920),(12,9445859000902036996222),(13,544996034964021289),(14,314474553338077086964039098374),(15,761192459598438423),(16,1153043564357484640),(17,522473088689053701),(21,77378927093597383773266016),(23,15302434957),(24,16712130686),(26,596759340850421863235009167456),(27,51510526041093617223694470906944626692),(28,1612353544697692167),(29,4722911475053365747753),(30,1693423287269269560),(31,74356870952116174965637266),(32,72845935011501327024070752),(33,125906363687014),(35,89464237146009569929142277),(36,1603345246266892355),(37,2150158270166174160949852086804486),(38,10920724715757591797777),(41,1031422181136023592),(42,633899053481513820926045339853),(43,92919471218821),(44,4848075321335879802928595576496231),(45,83572548509828),(46,92368641532036),(47,92369178402948),(48,777464730501241050458788831238),(52,3501603578041490597511503311224510935558307844),(53,125905424031891),(54,4722929494951983808553),(55,10201563257),(56,6715173355711907029033),(59,8892407134145905360992),(60,968374537212395673),(62,11879653534),(63,316951037621280720900214923344),(64,11678236816),(66,12282306713),(67,136351723749416),(70,8892362060761673015399),(71,1153043565162668128),(72,5192893617573409557895535380979809),(75,427414925729758034899561697377315956244484),(76,14757800630218742456341),(77,136353669906457),(78,15237393443291700338707),(79,756692708597325968),(80,14631002263),(81,105015374184599),(82,1130528864486801508),(83,4706086072897643498024874691166340),(85,10478164997470484111379),(86,824242302813659160),(89,17181606009),(90,4612231018859995815992),(94,7859137222103276757094),(97,314469414923683341227788820530),(100,64079304191253671066779732),(101,2040049),(103,10256777031044749778962),(108,14362312789),(112,968389380887797856),(113,819742003801809042),(114,963857191877664914),(115,73752592523251598853603479),(116,963870386419851410),(119,38690238463187844703469604),(120,117110270664837),(121,136905573474400),(122,10805747849),(123,1657393389933174825),(125,68727060832297),(126,1056826),(132,1603340847750488100),(135,959359087727607848),(139,134151761322132),(140,15237582615369187237947),(141,945881095413808783310612480031),(142,262472306053458114634186244119),(144,77380144857966260683677792),(145,68310876614821645363994726),(146,105014636044441),(147,77380144830935868973564000),(148,5030641760826837690211910311411798),(149,8892407134145905164373),(152,5030617004445010588625623023616057),(153,596758735981715240085183733856),(154,115457138711701987275923518),(155,23386814125322159890516074574881052649468913311846),(156,136354744402037),(158,29015916919841163460083718),(159,10921215611965601529864),(160,7932883670949271076960),(161,10805829728),(162,9445818454206504378464),(163,88520954880096),(164,10805780576),(165,10805715040),(166,73752334255312772049027204),(167,132502493880422),(168,1324114368425951271),(169,309521584107541998647336435748),(171,1085498366979194976),(172,136904566972512),(173,136905573605478),(174,337600155684990430326136287771849019670624),(175,75566940622992357526364262),(178,1860043274912604195),(179,13134604257418381959203),(183,11419297432633158234668949503566168060722403213316),(185,8560320671284265779353),(186,68914380100255950703984664),(188,963875335832789138),(190,9003074083387744747622),(192,1376296),(194,10920724723454978629667),(195,75566940623005555088785586),(196,9224480056518695903379),(197,38690238458684243666493481),(199,118210252169369),(200,819752450236145826),(201,133711428365661822900557185030),(202,572025880273788984),(203,604179726793238620414770692244),(204,77380107892405674745921632),(205,2535593389368563859685245356302386),(206,92919941062758),(208,96218610196582),(209,100616656707686),(211,120960574963874),(212,100616522457190),(213,100617059360870),(214,819750800968704162),(215,783718705347706983),(216,8892362064611037708441),(218,72845934912409489764237414),(220,9445813951706388627552),(224,69827041943607),(225,6368991072266166685358398306828292),(226,1121530459916017760),(228,42540184515161370876887769013589934176),(231,84122572750944),(238,63144333709976618347847184600051007513),(242,38690238458668849094385705),(243,1153058410180804705),(244,131955623329888),(246,11068532865424234455076),(248,136897855725665),(249,136353670168696),(250,125906363555973),(251,945881095413808783310612480047),(252,13208400238163494690863),(253,7261830582517509964676751480389666),(254,1603347994576175109),(256,1080995317913362535),(257,69787005367138436629561697664250281990),(258,8338788606713825362083),(264,20771236197689596407122685676897861638),(269,2039866),(270,1026937824371540121),(271,1085471974405382240),(273,9076897086833690034331),(275,38388006981262589779468343),(280,14499438109751106387972),(281,73753109104155353735790694),(282,1414200106143932451),(293,14020102025498824941627),(296,7896026211599340740753),(297,11437260579666835849238),(298,31132127517084458569465881),(301,38690312223142541911695401),(303,1022603459960737434918080413751),(304,8892380079559235805280),(305,57430728741762265953640598),(308,136353804124185),(309,131955623403632),(321,131955757621360),(323,136904567349417),(324,115464000905005953584685087),(325,959367337219399827),(326,14462819345579271913478),(329,12819292286),(330,12819226750),(331,12819095678),(332,105015642808446),(333,105015642677374),(334,860287596064129151),(338,9076897086833958805682),(339,14362312801),(340,125908376952980),(344,968374537145335961),(345,8412674657251656671380),(347,131951596871792),(348,108312768168068),(349,109412279795844),(350,116009349562500),(351,124805442584708),(355,881516071278052979924819157012),(359,1053968221517553861),(360,824251101524254873),(361,8053981251),(363,83570937692184),(366,1753287),(367,1630311),(368,596740600101897908671720087684),(370,16107864176),(371,1026937824304373907),(373,38690090871220856517230633),(375,72543961851503661762134040),(376,5192915901401032596016874251927648),(377,16711139424),(378,277332120402588647808542720046),(379,1153058409173819518),(380,112710814679172),(383,609140252474319156062939545763),(384,77380144830940816575168608),(385,120407396073604),(386,129203489095812),(388,1026941675615387795),(389,1414200105942573098),(391,128452353245149422426816524),(392,4888647565162211048602946654437431),(393,140754199707772),(394,9445818464106941358256),(395,14056991003449009954913),(397,1044943977483362406),(399,131953274978463),(400,37782658546645253470109732),(401,767587507496667339448700518438),(402,84122707066976),(403,1153054008509989022),(404,4612149944718035591193),(405,16174686366),(406,68916926160811322875576473),(407,117108861214744),(408,16711024680),(412,14093889002891697938487),(413,1711437685778751580),(414,13577380167729594105897),(416,314468810091802614296410963974),(417,1657395039200706577),(418,1711438235534524507),(419,132505178579040),(420,114912723607648),(421,689132664926445655),(422,132505178087520),(423,92367030714408),(424,1044961019644944517),(427,9003096604688443056292),(428,8518926508086338467177735647182852),(429,7220847335950076869943308293554180),(430,12818972798),(431,52174673550995853869588918259100549126),(435,564565039929354380051729236064),(437,9224480056518695936147),(439,572025880273846328),(440,1157561451730042976),(443,1099008615502201037),(444,124804368728166),(448,1026904284635783253),(451,8376952117346056291189497501507625),(452,1603345246199783460),(453,4612149944720518766633),(455,68916926160811322875519072),(456,136351656902710),(457,7748477227933685203154270593794144),(458,93695551328666912121233430),(459,12819292304),(460,62871190100452373704048776),(478,16107044904),(481,633898146602636620023098368168),(482,1067481768238850213),(483,122610244370528),(484,604184865318429912088492261508),(485,124826092304153396034289690),(489,9445818455308029517950),(490,93696437038120666986373161),(491,1878069770868981801),(492,5030646705635671413984887353311334),(495,13577380161132323151920),(499,1914085373479878733),(503,121510733455456),(504,121510330736736),(505,9150639022733872693400),(506,1126025815018365030),(507,121510666272865),(509,824256598612508774),(511,1031441425811038356),(512,14295572627),(513,117108324352147),(514,8892326039662778892384),(515,122610245099616),(516,8053981191),(517,122609975935072),(518,122609976205408),(519,122606217838688),(520,122610245099646),(521,9445818463007429484646),(522,9261337509270549151846),(523,1004422578033639521),(524,9445723878068264894560),(525,1004422578033639551),(526,1157561459783229537),(527,122610379268192),(528,136905573982304),(529,122610378874976),(530,122609573568608),(531,141302076940384),(532,121510061940832),(533,1153043565163184224),(534,999920077515260000),(535,1153043565162791008),(536,9445732885816805687392),(537,1328587180855132166),(538,1153042464845856864),(543,16711868512),(544,15369789542),(545,1031441426750742624),(546,1153035864554340447),(547,15772442726),(548,132505513689173),(549,9482734440012303245459),(552,7932856640555078279300),(553,1603340847750348836),(554,1153039716066779232),(555,9076653868811560411289),(556,10921215660894875623462),(557,1085489569946927200),(558,1067479020398936176),(563,9003074085041038721126),(566,68626385329631267509746500713727852599),(567,136347495350312),(568,761199056936648728),(570,9187586552424532263008),(571,131407277252710),(572,128106460668006),(573,9076870068534930620518),(574,9076870068534930358374),(575,1085496718383169638),(576,9076843043636752203878),(577,138003005079700),(578,633900867054697136517223858272),(579,132506789388390),(580,64986810284773576847548519),(581,128108473950310),(582,93696436957031684169343001),(583,132506788896870),(584,1153043563149246575),(585,38388006999276988288917545),(587,1121524408642207784),(588,7822239234752128909369),(589,1117024664621449319),(590,633900564823282805945352388711),(591,1117020815994716263),(592,1117024664620957799),(595,756688308402593847),(597,16644243553),(603,963886876610797652),(604,74960153013567903211913318),(606,9445732879216514170973),(607,8892123356786410455136),(608,1837537374759501890),(611,1711438235534499917),(615,619044376735016676264286380134),(619,16108069092),(622,9076870066884857610342),(627,13208377720165357772847),(630,13577380161132188934161),(631,1085471975613341792),(632,8560320671284265689221),(633,13503584176538450182190),(634,132507192090726),(635,132507192090750),(636,4827797863493787298636242756108390),(637,132507191197798),(638,132507191599206),(639,132507191599230),(640,131407411134566),(641,72846340920951686522781792),(642,131403384602726),(643,124826276888693768339136537),(644,1080995317913337983),(645,1076488965479981159),(651,1071974371340607590),(657,8782842961082180524517151427985463),(658,63475626845951723840959993598933123174),(663,8892362084402246918228),(665,16577388670),(666,8892393620596231430240),(667,117112149655684),(672,1711489362959507557),(673,9224389968582357172326),(674,1711438235534458972),(675,38388006967749042118377520),(676,1098998719897043040),(677,116558434082840),(678,4686036008454905978921),(679,1026937271394009175),(680,2341748979016412046028242464240179901053431785764635877382),(684,125909316288644),(687,124809335447654),(688,9003078586441039274197),(689,138001461469350),(690,1026904835801145444),(701,140754200330408),(704,2596457951153826611658495208603698),(707,141303418437728),(708,8892375604550803562701),(709,1279075626191626252),(716,5030641766569751878253056944668792),(717,77380144830927621898764384),(720,16711852185),(722,104465886945382),(725,1085497817693896824),(726,120960574570628),(728,129757741752453),(729,16576921702),(730,16577650814),(731,16846250110),(732,16577650790),(733,16577388646),(739,100616455315609),(740,125731495252644226545369113),(741,117109935120532),(742,4612231016112089432105),(743,1878122549037801513),(744,77380440041904638591828071),(747,1711438235534524523),(748,16846119038),(750,17249017982),(751,115457138711701986202050622),(752,52174774963043872127941037995356897284),(753,17248952446),(754,131406606360702),(756,135804652871806),(757,138004414546047),(758,17248010336),(759,1153052361390276734),(761,968374537145401488),(764,968391027940376672),(765,633899657243343759651043016800),(766,9445859000902036734078),(767,1153043564156158048),(768,9445859000900962992254),(770,37726438434179688316670675305432428895201707212804),(771,4259616578595100577747038515439887858503237638),(772,14020102026598940573804),(773,1153058958459986046),(774,118209782161556),(782,591774029016874960896557678640),(783,1107986125325230224),(803,17249017952),(804,17248952416),(807,14499438098204019703812),(808,119988322720105807885680644),(809,14647012050793696116740),(810,129659803073003585993244677),(812,1783450743219552262),(814,3481897),(815,122060220809366),(817,3547421),(819,1765436344710070278),(820,127243944051482240049889330),(821,1805968741356404742),(824,3481969),(825,100616253915238),(827,1085471975613513824),(829,3350807),(831,3416379),(832,136353804124257),(833,13208413752811003355206),(834,3547437),(835,3186983),(840,3547433),(841,38690238463181244076466188),(842,1769972933713297474),(843,3383607),(845,3449143),(847,13577366654731688984624),(849,3252537),(851,3383611),(852,3285359),(854,3547451),(855,9445818454209524400224),(857,4722929494951648165929),(858,30529029805961730265759748),(859,38690238463187844837711908),(860,1117009816449097848),(864,128657491853511),(865,3449173),(866,1031424381300129846),(867,9445818463007228428457),(870,1116981777828708472),(872,729666712316706840),(875,3449189),(879,783718705347731559),(880,5030634338930696946767498700587110),(881,89070240825468),(884,1711437685778587740),(885,136903425654868),(886,954852191243370580),(887,73752592523240602864861316),(889,75566940622974765004636292),(892,4686017992406323363881),(893,1053962173800874068),(894,8707894651364685938852),(896,2596457951153826611652997247811634),(897,7933059316282608001171),(898,75566940582470409327886514),(902,14362312825),(906,14362542201),(909,3416445),(910,100065759666230),(915,3383679),(925,968378385771675801),(927,47189459995473967980527260616219557894),(931,138003474981012),(932,6287861433851449305176072557559812),(936,11437553315291949621286),(938,1022576255735541137062188507191),(939,14610105065593773359110),(940,120960574849177),(943,604183655839149453742984863892),(947,73753035317191154599231620),(953,32040260867452464355491846),(959,8634071639123921993782),(967,71938096822548198619160678),(968,9224471039422762508390),(969,1071984266945257574),(974,16711983206),(981,9003096605238198829158),(982,140754200461438),(986,72846340952480183121256612),(994,13872528070710125191224),(996,819750800968704165),(999,14093889002892771680311),(1001,9076883580981200863334),(1003,983098),(1007,4612235514213554683945),(1009,1117021365079736440),(1013,8892375593001568485472),(1014,1351139264590807057),(1015,140754199847014),(1019,13208332683067693391913),(1021,115457138711704186299146302),(1022,9076870065235590168678),(1023,1026937827123003545),(1025,1026937827122946144),(1028,4612235513113841729577),(1029,1026938926835900512),(1030,1116993324915392632),(1032,963870936511217766),(1033,9445818455306016006240),(1035,140754334720246),(1038,1053962173935091798),(1040,116009819480210),(1044,9003074085041038983270),(1049,316950433269051355485077651482),(1057,1031440874243145830),(1058,11678261344),(1061,38690238463192243219390505),(1062,9003038049646010867916),(1069,609136625364764877852272533606),(1070,13872528070710124797993),(1080,38690238463187844703461417),(1085,14020102025498824900667),(1087,1067478470845169868),(1088,37783396483989134901698601),(1089,262466260354309245034119086084),(1090,4722875445159385538601),(1092,1153025969554194590),(1093,125355601207443),(1094,3383655),(1096,3088695),(1098,140754200477909),(1099,2596462902913983739669896105541680),(1106,1108007568553976006),(1116,316951037953344634974037065776),(1118,1108003720128938134),(1120,855784546461098086),(1122,16577233044),(1123,74356833937019841417511058),(1127,140754200461527),(1129,9003056068988899500165),(1130,140754200338601),(1131,140754200461495),(1133,16442687572),(1137,125908376912025),(1140,3416421),(1143,9076883580983482826854),(1146,100617059377302),(1150,13134644792563807584292),(1151,14020102025498824769595),(1152,1711438235668815973),(1153,38690090826179362685386788),(1157,74961333771843249326030968),(1158,9076622335366153789543),(1160,314474553190503138224532578359),(1161,954852741401976978),(1163,1026938368556343333),(1164,129757943210147),(1166,11678261401),(1167,1085495064887853192),(1168,10957937969375501279254),(1170,14093889002891697963059),(1173,13134604257418516668452),(1176,316950433490448341207580770352),(1178,1031441426750316677),(1181,117112149713044),(1182,8560320698775009304709),(1186,1153025969554137233),(1187,208915598811233),(1189,619044377030187124733630783666),(1190,1878071421747109929),(1192,108312969625746),(1198,1697927436652347484),(1202,1603340847884836949),(1204,75566866754954021261688934),(1208,117108727029910),(1209,1053962173263577112),(1212,13208440776058035019863),(1216,93694961032856553415655449),(1218,316950433269073898774196781104),(1219,316950433490448341207446323248),(1221,4612172462718655553572),(1227,1711437685778710625),(1229,13208440776058035019846),(1235,131956697178221),(1245,11585104776272170934322),(1246,1108007568553484435),(1249,117659958976631),(1250,116558434082913),(1252,9003038045797384093833),(1253,14020102026598940573788),(1256,9445818464106203160752),(1257,113945981428178700777390172),(1263,968378385771675807),(1264,117657945710677),(1265,68626385287536470470765123849199345765),(1270,13208440776058035019814),(1278,1053962173263822902),(1279,963857191877664917),(1281,13134604257418382426153),(1288,115457138711704186299146334),(1289,115460643597584540124455015),(1294,10920724719606218145817),(1297,1080992568060772464),(1299,128657491853436),(1302,73752408055811411581018258),(1312,1603345246199783465),(1315,10478164997470417002516),(1316,136351455412344),(1317,134152700854420),(1319,38690238463189494776070185),(1322,316950433490448341207580770384),(1323,38690238463187844703363108),(1324,4722929499900054618153),(1325,117109935120537),(1326,38388006981262590249631792),(1328,1085493416090214536),(1330,35063018196911195140055081),(1335,138003005153428),(1341,17181909238),(1342,17181909175),(1346,135252682399910),(1347,1116985627394588792),(1350,12214820918),(1357,255045269358192318780159606806),(1358,73753182904656193365115084),(1361,1116981778298609784),(1363,13134604257418382426189),(1365,1098999269787607236),(1369,92370050875529),(1371,38690238463187844703322160),(1372,7221142000137945274099077779071074),(1373,117111143039129),(1375,2596462903820825691845905477312592),(1376,14020552387111433437276),(1378,13577375657532561612897),(1380,14020097521899197571180),(1384,316950433269073898774532325424),(1385,38690238436166247409000496),(1391,1098999269787607188),(1392,134151425695891),(1393,131949784834106),(1399,15301812341),(1406,756692708597350544),(1411,11437553315291882373142),(1414,1603350193733673001),(1423,115457138711699237825372215),(1425,4949435369221809497983565068804194),(1434,38690238400131952362135637),(1436,116561924366485),(1437,8376952117345392167856703013314601),(1438,8338730053320861573163),(1440,136904768676053),(1444,122060220711091),(1445,8560050449808729768068),(1448,13577380161132323184687),(1451,136352730898529),(1452,1117008714118381652),(1456,13134644792563807830084),(1458,963875335832797335),(1459,1098976176955883653),(1471,16442687608),(1472,15237830329843179225155),(1473,1117024664285020269),(1478,132506520461478),(1479,999917329072046263),(1484,9003038045797384233108),(1485,1117018612743422072),(1486,8523833464),(1490,1116983427096051752),(1492,4686036006804967432240),(1494,10921224619164856254472),(1498,604183655802242432254749081737),(1509,8560320698774942154884),(1513,963858841145106578),(1518,15906668763),(1519,1711438235534499932),(1522,1715940184417935401),(1526,1085497817693896837),(1527,14020088513051010932837),(1528,38690238463192243219390489),(1531,1153058410179903585)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2446871 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4c00882bd06f9 0xfbc05f82cf0012 0x164428d812b001a 0x4ae256831d09b6) (w 0xc741f783bf12e5 0x2cc0958077095a 0x53203bc0770a36 0x240098011057a)) (q (w 0x4ae1f780bf0b26 0x32c1f985b9007d 0x4415e86c10256 0xc741f780130012) (w 0x136c243847a807f 0x4415f803f0b76 0xc7400486c10026 0x19da004c3ef00ee))) (q (q (w 0x14b429588450732 0xb7446388ef0356 0x1bcc013802d039e 0xdcc1b28517049a) (w 0x8e42dd87910a86 0x12bc258859300ee 0xea45ac40138012 0xdb4065850d05ae)) (q (w 0xf5c428402d8e2a 0x1a6438a88650f42 0xb42bc822d0646 0x1c1ee80cb0722) (w 0x13bc07188bd0b26 0xb60c1807b040e 0xb40d687c9099d 0x1f4c296848f036a)))) (q (q (q (w 0x12bc25884d311de 0x1ba016c0130012 0x1a34026403f86de 0x21442e7816d02de) (w 0x21943fa82d70f42 0x204106827f007e 0xdf44e4802f0126 0x108c18280170182)) (q (w 0x38c32f823b0b46 0xd844b484550722 0x11e416e84851016 0x1434296852b091e) (w 0x1c25d83dd0196 0x134c2c9864900ee 0x2425984af0962 0x4da017c02d0026))) (q (q (w 0x27245cc891f0322 0xd840af83050182 0x11f42c9864905ba 0x1dc18e802d005e) (w 0x2425784b109a6 0x173c2e4402d8026 0xdbc16b88511076 0x1c25d80cb0a1a)) (q (w 0x2d9a017c22f050a 0x164c0a783050182 0x1361df8864807f 0xdbc3eb40938f0a) (w 0x12ec0658093005e 0xdbc3d1402f800e 0x32c1c8802f0f42 0xfc40180070976))))) (q (q (q (q (w 0x15ac2b485b90b66 0x4c00484d3005a 0x134c445824c8027 0x4c11e85930172) (w 0x8f405c85cb0012 0xa40e440098026 0x5cc0e985910466 0xfe418383c509b6)) (q (w 0x192403b831d044a 0x28c32f40138012 0xcc07f824d0892 0x164411987670052) (w 0x16e45b2402d8882 0xc0c2bc80a7013e 0x5fc0bb8243048e 0x1644220802d08c6))) (q (q (w 0xe5c18383d1079e 0xd3415783f917ba 0xc74298841f0852 0x4c3248009001a) (w 0xfe41e680208027 0x4c3f58009063a 0xecc43240138c92 0xbe18e887e805b)) (q (w 0x2600984870012 0xecc009c3b505ad 0x234c0e440338a1a 0x89424a817b14c2) (w 0x16aa01fc5910c92 0xf2051c4bb06de 0x1754577862313a6 0x29c3ef8850814f)))) (q (q (q (w 0x32c25d85d50146 0x38e06580930147 0x29a049c0cb0125 0x1dca01fc10f007e) (w 0x8d40cd844f018e 0x1a5c35386d704ae 0x1c6438f8285045e 0x12941c885f50fae)) (q (w 0x1f8c04385830872 0x1d842d582d710a2 0x38c04985d5007e 0x1434019800d07de) (w 0xc7425d83dd0196 0x167c3248077000e 0xf140d840338012 0x4aa01fc30717ba))) (q (q (w 0xfc1fc838f09a6 0x1c3201fc31d044a 0x219422e80939016 0x32c28683f90146) (w 0x24003831d07ba 0x28e019803f0302 0x341d983110f79 0x28c1e683ef0266)) (q (w 0x19240658033007e 0x28e2ed80fc8067 0x192421183d31089 0xd740118036814f) (w 0xabc16b822f04fe 0x89401f87bd0d2e 0x17d43d080870e32 0x14342c184390fbe)))))) (q (q (q (q (q (w 0x192400384bb07ba 0x21942ed80090fea 0xcc0ab40378196 0x136c2d583cd00ee) (w 0x29a03bc307063a 0x1f5c01b80a78542 0x32c03b85ab10a2 0x102c00c40378066)) (q (w 0x161c17885b30f2e 0x102c2da88a480ef 0x38e1d38036818f 0x31c3cb803f0e29) (w 0xdc071807705be 0xc7426d84ad0962 0x1de1d38834807f 0x20d43ef80a31205))) (q (q (w 0x2416f80c7122e 0x1c25d83dd01c6 0x62003c037007e 0x1c34004c40b0b6a) (w 0x1c51384b1095a 0xdc2c3831d07de 0xfe1d9882e800f 0x32003c007005d)) (q (w 0x2072017c58707de 0x1bec36080c701c6 0xc7400384d3005e 0xe32003c0370766) (w 0xbe360840b0b6a 0x28e29982990bf9 0xba071c95d0b89 0xbe2b785d90b6e)))) (q (q (q (w 0xd7a019c033000d 0xb341af410f850a 0x14ea097c2850386 0x4ce0198539084e) (w 0x1e1209bc0cb0099 0x219422681370126 0x32c01640938196 0xd2049c093105e)) (q (w 0x274424f84770562 0xcac10f80410a6a 0x192401980cb05a2 0x106c2f240358292) (w 0xcc010853d079a 0xbf42858486826f 0x10414985350a7a 0x1cec103832b069a))) (q (q (w 0xac41688afd006a 0xcc04280db00f2 0x214a01ac1490c92 0xdd459c40418126) (w 0xa4c2f682ae80f3 0x13ec2f185fc829b 0xabc282822a82af 0x41a0afc1570bfa)) (q (w 0xee4432416f8446 0x178c15741738b42 0x2416e419b8452 0x14042db81b188f6) (w 0x11042d9846709b2 0x6fe01984d6836b 0xa043ab86510e7d 0x71e19a83e68387))))) (q (q (q (q (w 0x55a0e8c3af105d 0x16cc27d835d082a 0xa4c29985fc840f 0x8360a4845a8417) (w 0x20d2111c3dd085d 0x163421080f30702 0x20d2115c827075a 0x1df41dd84210752)) (q (w 0x8ae2c6822b0b42 0x8b611583bf10a1 0xa0626f801b09f5 0x48214cc40b0bdd) (w 0x8a442580b50976 0x2fc53741218bb6 0x1c6c2f883eb104e 0x1df42be885d0e16))) (q (q (w 0x176c1158851045a 0x4841ae8157014a 0xec2d985650502 0x8b43be85e30fa2) (w 0x87a052c22b10a2 0x4862f185ef081e 0xd3429e80330869 0x524090835d0452)) (q (w 0x214414080a50c62 0x8b43be85e30456 0x35c1d1821e814b 0x14cc0c78267106a) (w 0x8ac42882390526 0x13ba158c22d0efa 0x8ac42882bf8772 0x1e6c112822d0efa)))) (q (q (q (w 0xb3615887b7014a 0xb4611583b910a1 0xd74168834d0055 0x2943cd8225059a) (w 0x1df42f182b10f6e 0x179421840a5845a 0x9bc015879a8563 0xd743db8229069a)) (q (w 0x178c11588510526 0x8e429984568057 0x13ec3cd801b0f6e 0x48410f822509be) (w 0xac115885109de 0x8b43be80a50772 0x2bf2015c22b10a2 0x88448e8229044a))) (q (q (w 0xf2052c22d0efa 0x8bc14282571122 0x31406b87b704de 0x21442b287d1014a) (w 0x1e6c195802b0456 0xafc116877d044a 0x8b43be822b10a2 0x202c0f28826814b)) (q (w 0xac11588510c46 0x8b43be82d10fa2 0xb9c0bc89708057 0xac41a839d104e) (w 0x2941158851049e 0x8b43be82d10292 0x4dc21a402b8366 0x4dc01a8434826f))))))) (q (q (q (q (q (q (w 0xe5c148829f069a 0x1924052802b0f6e 0x8b43be82d10292 0x2961d988268057) (w 0xb4411588511016 0x1d7a0bcc22d0efa 0x153c2c980bf1276 0x1e6c0428179106a)) (q (w 0x1df411588510056 0x224559402b845a 0x1df4306807682f3 0x1de1158851045a) (w 0x1e6c1d982b3104d 0x1f4403b87b71102 0x2144015884f134e 0x8b43be81490456))) (q (q (w 0xac05f80a48057 0x8ac428822d0efa 0x182a015c85305a2 0x17b40054077878e) (w 0x16dc10088c0814b 0xc423a41e58ae2 0x182c20580e48453 0x23d413285630482)) (q (w 0x14cc0a18845033e 0x67e14985ed010a 0x1212079c58d01e5 0x4aa115c5b30b6e) (w 0xa6c4ef412b87e2 0x51e0a38812845b 0x29ea120c5b70fc5 0x1b5c08442578062)))) (q (q (q (w 0x176c2fa81098e3e 0xac0b684cd0fae 0x4e4432882d07d6 0x10ba09cc2f30f42) (w 0x39e20585f901ce 0x2214dc0a50271 0xfbc3f185b70a02 0x20ea004c0e707e2)) (q (w 0xa7e06280cd0bf2 0x173c22982c10eb1 0xafe266816d11d2 0xd74074840b028d) (w 0x85c157885f052e 0xb360a485ed041e 0x2fc2db812b0e8d 0x16cc1ae815e85a3))) (q (q (w 0x25c4039836682bf 0x6340af42d58292 0xb340db82d105aa 0x3fc02282bf0d1a) (w 0x93c4b880bf05ce 0xac3d0816d0bda 0x3fa15fc7830292 0x164c05f8a4b02f2)) (q (w 0xafc3de8293055e 0x4e42f687830292 0x9a215fc29b10ca 0x3ac12782cd8012) (w 0xfc43f142f18bda 0xbc62c982f085e7 0x8c452c87330c6d 0x1a4412c80470aa6))))) (q (q (q (q (w 0x63436986db0d2e 0x10e42d38a65161a 0x1e84136829f05e2 0xac2c187610fea) (w 0x103c27d85ee808f 0x222c0cb80e5063e 0x1ae44228a4b055e 0x164c2f681a90356)) (q (w 0xa4c2998267150a 0x1440db42318472 0x194a12cc691042e 0xc840f7823700c6) (w 0x1cd4399869503b6 0x59434282590c6e 0x1b4c36d83e107da 0x10e458687df14b2))) (q (q (w 0x1f5c0c185db0462 0x1ef42998293150a 0x133415f80eb008e 0x1fd43b0886502da) (w 0xac09c829b0f42 0x51c2058136808f 0x14045114139869a 0x137c1f883ef0036)) (q (w 0xd72118c5ef085e 0x5242f682970272 0x8de1f886ae8273 0x16cc2db85010bf9) (w 0xa6e2f680b284b3 0x4e214fc62f05d5 0xb5209cc2970656 0x93c14d82bf85ce)))) (q (q (q (w 0x10d2175c04706ba 0xcac1a6853d037e 0x1db444087810502 0xa5c1ae814b05d6) (w 0xac02384cd0bda 0x103c20580e8837f 0x17b411882e712e2 0x482074c149049e)) (q (w 0xa7c07482318502 0xac137859d0536 0xa644f040e9808e 0xfac0a987810502) (w 0x54e0b6826f0afe 0x17b42f7840f064d 0x25cc2b783768533 0xbae2d9825902ae))) (q (q (w 0x1fdc1c2875501f9 0x2c3448186d3111a 0x109429e82eb0872 0xcac3bc85930532) (w 0x17bc207840b078e 0x1ddc14f87810502 0x5b40df80e902a6 0x16742bf85ed04de)) (q (w 0x60401584cd008e 0x3f61d9804681d3 0x93c07e82bf105d 0x3f6074835d0f0a) (w 0x54e02380e9007d 0xb4417382d502bd 0x15fc2f68a6502a6 0xac3d1826f049e)))))) (q (q (q (q (q (w 0x3a43c28149008e 0x54c118886082a7 0x3a43d1878501fa 0x8fc13340e9808e) (w 0x3f606b85c7035e 0x18c03288831065 0x1a4c2ab843b087a 0x1eec317821701de)) (q (w 0x2a3439e87a90272 0x15fc13f82930f4e 0x5b402384cd01d2 0x1adc12c40638056) (w 0x10d4546800d0efe 0x5242f687b3073a 0x295c00640ef8c5e 0x3bc10585d305a2))) (q (q (w 0xccc26f85ef0816 0x253437b833d0a22 0x13342f6862f042e 0x149c10640ef82da) (w 0x13bc10f8121081e 0x2fc0e741218f76 0x20410f808904d6 0x2a1413381ff01ae)) (q (w 0x48429982af0472 0x17b4015806301de 0x6040a480e9008e 0x1a3417681b680c7) (w 0x1db40c1894d0316 0x5b43178217150a 0x1f7a077c2930a66 0x17bc27d8527097a)))) (q (q (q (w 0x17b4157832b081e 0xfac0d387768243 0x6ac0d2856f0fbe 0x211405384ff0146) (w 0x2a143b685db0242 0x14cc14980ef0f02 0xac03187690ed6 0x18e07480470bda)) (q (w 0x204044834b01fd 0x2a140c781ff107a 0xabc299850d063e 0x2262f682930292) (w 0x1efc044809310c1 0xac07480630f0a 0x11e02383bf008e 0x1e0c052839b0eed))) (q (q (w 0x2222031c14b04a2 0x2262f68293033e 0x52c12880630ef1 0x103c044835d00c7) (w 0x1e0a044c0470816 0x22240a4809384ae 0x103c02385ed0112 0x28e1da88228113)) (q (w 0x102c1d4883b014a 0xe7c00640898112 0xd7a053c5ed014a 0x32074c1db07da) (w 0x6843fe40ef876a 0x4862d9855f0a0a 0x4e61ae822900c5 0x29409c80a70145))))) (q (q (q (q (w 0x205c30040a38452 0x28e01885ed0146 0x17bc15785b70401 0xa4c0cf860b0fde) (w 0x28e2f680cb0146 0x1b5c16380bf1059 0xf742fa871f0d86 0x23c05480151706)) (q (w 0xa542c18141028e 0xd742f687d70bb6 0xac02380890146 0x28c043878300c6) (w 0xd7402381b30112 0x5c4076865480c7 0x199c08582cb0c9e 0x76c0eb873f06be))) (q (q (w 0x9e413d8a4703b2 0x1c8c353809d0cc6 0xfac2fa87190e4a 0x8bc2ed85830162) (w 0xb7c004409d899a 0x2744168593018e 0x11bc3b087f50bda 0x1f5c0d980a3010e)) (q (w 0x9e2004c0eb0106 0x1a6c33f820301d2 0x72a04ec5db0d32 0x40421940a7950e) (w 0x9e413d81d702a2 0x22c18480a681d3 0x2a9a053c4310692 0x1a9c1af822b0872)))) (q (q (q (w 0x4c436b8719094a 0xf741f882030bea 0x260412e8183014e 0x13341cf882d013a) (w 0x2441d80cd0b52 0x176c117806301d6 0x1f5c03e80830296 0x17b413f829706ba)) (q (w 0x11bc3b087f50b06 0xac04480a3010e 0x1152004c0470366 0xabc11289450332) (w 0x17fc3f140638292 0x16cc12c86010bb2 0x17d438c87550872 0x16a42c1835507d6))) (q (q (w 0x1524196409d8bb6 0x2fc2c985ff085e 0x20ec3eb809d105a 0x52444484cd00c6) (w 0x28c23785ed0f06 0x11c0d9802b0112 0xfc407340638012 0x17642db87e30136)) (q (w 0x17b42da86010aba 0x6cc04480a3010e 0x18c0758009008e 0x26e0ce86b88013) (w 0x28c031800904d1 0x4da004c0470112 0x52c1284063869a 0x2420580898e2a)))))))) (q (q (q (q (q (q (q (w 0x2761ae80470526 0x143c26f802f0031 0xccc2a287210ce2 0x23c2ff802107ba) (w 0x17b431780890b6a 0x52c1498009008e 0xac266809d06ba 0xbc4098014805f)) (q (w 0x17b41ae814b013a 0x88c560402f808e 0x137c34f86f70e36 0x83c03e840f0bde) (w 0x160c02385ed055e 0xac004862f005e 0xd4c36b8ab88113 0x176c43d85810e3e))) (q (q (w 0xefc3b5876d045e 0x342c981210872 0x130c317858313c2 0x17b420584231386) (w 0x1a0a047c8450292 0x1c64446838d05b2 0x18042b785d317de 0x137c28287150b6a)) (q (w 0x524422808f0bde 0x11c2f6802b0112 0x1c52047c02f0012 0x13bc27f85ef0816) (w 0x23c00a82250cee 0xbc00480470bda 0x89404480148013 0x11c004819f029a)))) (q (q (q (w 0x29406c882e8013 0x1e12017c8650452 0x52c41e83ab04a2 0xfa044c35d005e) (w 0x102c03789bd05aa 0xbc1ae80890b6a 0x6e2044c0470012 0x894047c07d081e)) (q (w 0x17b40a48945055e 0x24017808900de 0x7943054009808e 0x89403e840f0bde) (w 0x24149819f029a 0x1eea004c5ed008e 0x1daa017c7bd0196 0x160c5684047815a))) (q (q (w 0x1f60158865067e 0x9f2044c93b1645 0x20204ec1ef021a 0x14cc48e819b01fa) (w 0x28e27f80818526 0x1f5c43283e90715 0x29e2ec8416814b 0x11bc2d083ad0f61)) (q (w 0x2ed45cc81d2815b 0x20b41d08b5901cf 0x3f611082ae81db 0x58c00682c11575) (w 0x1b5c4958965089e 0x13342ed85f50e3e 0x21941f487d70b06 0x42e21c80cb0bc6))))) (q (q (q (q (w 0x168446780d90019 0x25a06cc86516fe 0xad435381c70ec2 0x5a40b881e309c2) (w 0x1c0438c87210016 0x3435b898714aa 0xeb42ed894707d2 0x8bc06c85830c66)) (q (w 0x169c26284390fae 0xaac076400b867e 0xeb44168593017e 0x2b400585dd0936) (w 0x2408583bd010a 0x22005c1810056 0x2e00580978772 0x1774018858d0ba1))) (q (q (w 0x2b41dc80a4815b 0xac004800b0366 0xc6018849c8017 0xeec00440a590be) (w 0x2b6286800b05ae 0x193c41981010ccd 0x139c05584ed0386 0x198c338816902e2)) (q (w 0x1c9439086b7111a 0xfa42ed822f0e32 0x11bc2c18633128e 0x10e43fa876110ca) (w 0x95c06cc13b098a 0x1f5a049c0930fae 0x24c2ee878301b2 0x16340524093877a)))) (q (q (q (w 0x2f944a340a590be 0x21945bf803081b3 0x24c0d980a501b2 0xac004800b015a) (w 0x219406c885e8063 0x2b404980310bba 0x25c00580090056 0x176439d84168017)) (q (w 0x2143d840318ae2 0x6245d240938f2a 0x1cc0e984170492 0x81c0458019088e) (w 0x14fc5ee841509b6 0x123c1128539062a 0x2406585e309f6 0x2960c0800b0b66))) (q (q (w 0x94a056c3ad0011 0x9fc1ae80e9003e 0x1e3c48e401f845e 0x7c12c82af03c2) (w 0x2954276820f09be 0x2fc08b807d067e 0x19c4056882d0b26 0x1c6439086970d4e)) (q (w 0x1f5c2c189470bb6 0x1fbc3b0846f10ca 0x13140c0800b0012 0x7e01580a5077a) (w 0x20b405f82ad0565 0x7c056c5dd015a 0x1fbc432401f8302 0x13ca06cc6210c66)))))) (q (q (q (q (q (w 0x295410987571376 0x19c403e833f09da 0x8bc38c87210d4e 0x1f5c2c189470bb6) (w 0x1fbc3b0846f10ca 0x1aa4351802b098a 0x36400f82770d4a 0x2c0c080a5077a)) (q (w 0x60405680eb0012 0x8bc074825c803f 0x2961dd878280fb 0x292056c1810fde) (w 0x7c05680d98bba 0x7e04b800b0012 0x2b643280cb10c1 0xd7c13f848302ad))) (q (q (w 0xeb441680bf038e 0x1fb452084530582 0x1c8435386850dae 0x17d438c87250e3e) (w 0xfa43eb898b0bb6 0x2c2d980090196 0x13342c1801f02da 0x168417240e98056)) (q (w 0x3a4085c85f01db 0x3a620482d3015a 0x47c03283cb0d69 0x1964080827b0226) (w 0x2bc04e865303ae 0x59c50182110aaa 0x1a1436b80ab0fda 0x1c9438f86a70cc6)))) (q (q (q (w 0x4ec2fa898b0e32 0x243eb85db07d2 0x1024169801f02da 0x13342c180e905ae) (w 0x19604b802b015a 0x219204bc5dd10c9 0x245bf809717ee 0x18cc569400b8016)) (q (w 0x1314004800b0b06 0x7c03282170056 0x17ba004c0090772 0x28c03d820b0062) (w 0x1674023400b8102 0xc62ec8240803f 0x1782023c6eb1059 0x2cd401540658952))) (q (q (w 0x22204ec0090c4e 0x2744168593017e 0xac26680cb0872 0x39a04ec0090c4e) (w 0xeb441685931276 0x2740a7848f1546 0x2b4065834f044a 0x24097802a813b)) (q (w 0x114c4c583890fae 0xb4c04e816d0fda 0x1c6435384cd0812 0x1c7c36b87250d0a) (w 0x160c1f485d50be2 0x2b400486270056 0x2fc1d08128813b 0x6cc1d6882d0b26))))) (q (q (q (q (w 0x32c04e846f005e 0x8bc302409d8216 0x168c20482d30fae 0x4e04e80128147) (w 0x421c80990ea9 0x8d408a80af0146 0xa1405585df00c2 0x11bc2d180130fae)) (q (w 0x4ec065840905a6 0x27416b83a507d2 0x1c6439386a70b06 0x189c48087250cc6) (w 0x60158009015a 0x2bc32781ed0ccd 0x59c14480ab0422 0x1a9c1f4813b0b06))) (q (q (w 0x1b5c33187190e4e 0x13340b687ed0e3e 0x189c48087250d0a 0x4e3eb802b0012) (w 0x102416980ad0002 0x2b2000c09d05ae 0xb5c00083bd0026 0x61698409013a)) (q (w 0x133452c80890301 0x10e42c980090baa 0x1943e740138056 0x19611782850616) (w 0xee0c0803b0fb1 0x2044c0750539 0x51457e40018772 0x218400080408133)))) (q (q (q (w 0x15c06a86cc8083 0x20ea04ecaa301f2 0x53c04e80ab8736 0x1ba438f86d712ca) (w 0x2401584cd07d6 0x406580410292 0x2bc10e882c815f 0x2be00081490196)) (q (w 0x13341f581090dd1 0x604015816d0012 0x18a06ac0af0082 0x9c277805d025a) (w 0x1ffc2bb824d02f2 0x2fc4b880ff1016 0x2bc06a882d0b26 0x192406587830292))) (q (q (w 0x87400640638002 0x432481490766 0xecc03140af80c6 0x9d434386a081ab) (w 0xb0c171806503f6 0x5d40fe844f02d2 0x223435384cd0872 0x1cdc36b87190e4e)) (q (w 0x240438f81950ede 0xac02085830c46 0x69a032c0090b2e 0x53c073c3930266) (w 0x1de41b08065091e 0x1db406a800d074e 0x240438c8727015e 0x192401581b3044a))))))) (q (q (q (q (q (q (w 0x2403186230002 0x55429b40658082 0x9340c387d3004e 0x15dc2b4856f0026) (w 0x8dc0e7854905ba 0x164c05f880b0ffe 0x19240a483b3001a 0x2403186230002)) (q (w 0x5d403140138082 0x4c3b4816d0012 0x442013c02b00ca 0x220c09e83dd0152) (w 0x46c0fb8aab0906 0x1db416082c30592 0x8e44b487ed08a6 0x1a9c33186850dae))) (q (q (w 0x155c21d843d0e2a 0x1c9438f876b086e 0x212c52c872b0e32 0x342c9894d1202) (w 0x1da40b680270766 0x19400987370ede 0x192403185970c46 0x175401584cd0002)) (q (w 0xed4009c0090082 0x2aac38c8540804f 0xd6c2f0883b0d4e 0x113c0b482c10586) (w 0x30c36b86691256 0x1f5c117828506b2 0x175426681b308de 0x20b42c9840905a6)))) (q (q (q (w 0x242cf80cb004e 0x160c21c80130046 0x166a011c02b0082 0x2aac42680e10656) (w 0xf74134864906c2 0x127c19487df005e 0x175401580230302 0x164c00080130012)) (q (w 0x1040658027105a 0xdf45cc85988047 0x53c35c893b0b26 0x18e0658225091e) (w 0x50c422832b0785 0x158442686af068e 0x6a454240658c92 0x1784017827f0153))) (q (q (w 0xdf435c87d70e92 0x114c16082c30592 0x1a9c34286d70fda 0x10ec38c87250e3e) (w 0x20242fa898b0d32 0x16e403283dd0b9e 0x1754266858306c2 0x102416980130012)) (q (w 0xac0b680410b26 0x20b401180630302 0x9a400080cb004e 0x4c1df80cb0026) (w 0x8e323857a8027 0x4c000801510be 0xe9c1df82ee804f 0x400981e9004e))))) (q (q (q (q (w 0x131438c8ac88003 0xac00080090b06 0x2adc0f188fc8027 0x40c08286070ee6) (w 0x8d409a811b03ee 0x1c9c36b883304f2 0x1c7c142822f0d4e 0x168c30487d70e32)) (q (w 0x1d843fa84c508de 0x18942ea802b0b06 0x74000800910ca 0xac3fa876110ca) (w 0x2200ec0090002 0xac00084c500fe 0x742c6833f02b6 0x24000862d0302))) (q (q (w 0x2e744f14027905e 0xa9c37a83610b5e 0x18b401584c5158a 0x2400e80270002) (w 0x60400e858d02b6 0x1e141da882e804f 0x10600e802701e6 0x1ab40c18b3d0615)) (q (w 0x8bc14286e51536 0x1f5c4bc82db019a 0x91c41e87bf0dc6 0x159c2b585cb0182) (w 0x10444a8a7d0802 0x3cc3f787850872 0xac0138647087e 0x604004801d0002)))) (q (q (q (w 0xac2c18abe804f 0x400486250baa 0x1634000833f02b6 0x1060138181003a) (w 0x89c0b482190325 0x47c3eb86b71752 0x27b43fd8a1103f2 0x4c44687270072)) (q (w 0x191c3f784390b3e 0x160c2ea86250082 0x40158181004e 0x20ba009c01d0012) (w 0x18b4009802b110a 0x1e12013c0090002 0x9c2d080398776 0x6cc2bd4027803a))) (q (q (w 0x7401386470026 0x18942ea8870804f 0x4c00080270012 0x4c0d980230056) (w 0x761dc8013803a 0x18a401584e916a1 0x8e00080090026 0x1e8c1d9821d105d)) (q (w 0x1bc009801d0292 0xc6c29b401d8026 0xb745258b99017a 0x20bc3df880b017e) (w 0x1e1437c814904de 0x128c1d988db0772 0x740d983bf04b6 0xac2bf85bf0a1a)))))) (q (q (q (q (q (w 0x400480130c52 0xebc20e800c803b 0x86403e40278b7e 0x41430380c5156e) (w 0xff4419811b0cbe 0x165c4888285045e 0x1c9c35386970c52 0x1c7c36b80490e32)) (q (w 0x19c401184c50afe 0x40098bef0e42 0xac004801d0baa 0x266c1718b608047) (w 0x4004802b0872 0x1b5c38c888d003a 0x48c15e40418e3e 0x15cc2bb83691042))) (q (q (w 0x1a9c185802303aa 0x40098bef0e32 0xac004801d0baa 0x17545f780410f96) (w 0x52402b80930e96 0xac00e80270eee 0x208c00480010a1a 0x4c1df83b3074e)) (q (w 0x2fc2bb875e804f 0x164c0428a5b1016 0x58417f81de8093 0x68c14786d106f2) (w 0x1c7411c85a501e2 0xd842dc876d0046 0x12438a873708e2 0xefc2008bef0082)))) (q (q (q (w 0x4c000802b0772 0x164c004801d0baa 0x23f2011c181004e 0x293c38f82e90dae) (w 0x1754314857f17de 0x4c00e802302da 0x600480010056 0x2605b80d30649)) (q (w 0x4e139826f0ed5 0xdc200ec64711ad 0x69454240238c8e 0x16f411c83970be6) (w 0x1ddc13887b0804f 0xa2c3398a2c8057 0x2020c08501b6 0x26c5a54049889a))) (q (q (w 0x24f40bd8a49049a 0x163c1df87a10916 0x18e00080eb0882 0x1f2416e84110f69) (w 0x11f423d801900ea 0x13ec2f18207082a 0x110424385890b66 0x132430440658002)) (q (w 0x16ac20981ac80fb 0x8c00084870dc2 0x14c4093407f90be 0x11a41f7836302ba) (w 0x8c24387b50f56 0x5dc220858f10be 0x12aa04dc0010d72 0x5dc3da40af81d6))))) (q (q (q (q (w 0x110442f807f090e 0x97c38c40b78002 0xf7405b862517be 0x1ef42c78adf0a92) (w 0xab421640b78002 0xccc1ee83fd0856 0x1cc419e8bdf0672 0x148c31286ff0e4a)) (q (w 0x1ae412382450136 0xea45ac883b016e 0x11041b687d7015e 0x43de826d0366) (w 0xeec2f682cc815f 0x163c03183bf015e 0xb72031c00101d6 0x162420a847b12d2))) (q (q (w 0x11042c7848709f6 0x132057c0010b66 0x8f4126406380c6 0x2d2c0ce832f0da2) (w 0x163c245893d02f6 0x12a05bc0010882 0x25440c281bd012a 0x119448c855102c6)) (q (w 0x1104286848708ce 0x1f43c0404b8002 0xd1425d84d10096 0x1a4438d884b0bae) (w 0x1c24389870b0e4e 0x2dc3b484a710ba 0x1cdc00f857d0c46 0x17542c7876b0f06)))) (q (q (q (w 0x45c1e4401f8002 0x122c49e817b00d6 0x405f84410b1e 0x1344162830e8097) (w 0x40c17a83410146 0xce42ef80f703b6 0xc2c13d87cf03ee 0x1a9c393867100c2)) (q (w 0x189c2ea87190e42 0xa1411785a30ec2 0x1a02030c3e90fae 0x1eac2d88b9b08a2) (w 0x251c2a2885f0976 0x1ef43d083e900c2 0x2fc2c786270772 0x4031801f0096))) (q (q (w 0x28e2e68282812b 0x7042648217112d 0x137c05187bd00fe 0x188442d84f90b2a) (w 0x1c0c23f82af05ba 0x1f2414e846308c2 0x1cc1be80a1060a 0x90c1ee812b00ea)) (q (w 0x1740bc85370302 0xc940bf81770b5a 0x238c0a48549039e 0x7c05f804b012a) (w 0x18c220858f0baa 0x22043b6401f8002 0x1da403287810992 0x1fe3b58783016e))))))))) (q (q (q (q (q (q (q (q (w 0x9bc05a8ae301c5 0x18c42be859d0302 0x1b43dd409587d2 0x18c41f480950f12) (w 0x1e8407d885e812b 0x90c2bc4095812a 0xb440bf81770a6e 0x19404a80a191c6)) (q (w 0x7c2d9807f0096 0x403184410b1e 0x13d40c88132803f 0x5dc2d6812b08fe) (w 0x110424387b502fe 0x2fc2c785490096 0x24d415d40658002 0x11ec2bb823d0476))) (q (q (w 0x110424384fb015e 0x19203fc0010b66 0x24843ec40658772 0x58c02280c5037a) (w 0xee447181cf064a 0x12c3d1826f017e 0xee405040458002 0x218410b80450b66)) (q (w 0x1efc220858f00ca 0x1e14000804b0f46 0x7e031801f10ca 0x1da022c3dd11fd) (w 0xcaa031c5ed0bb2 0x19dc4a8826301ba 0x1eac20988290a6a 0x1c6c29286090976)))) (q (q (q (w 0x16ec384870b0e4e 0x432484870baa 0x165c31185c480cb 0x12ec48c81a680ef) (w 0x1160008609008a 0x1c64393852501cd 0xd84070832b008a 0x1dc139876d0e2a)) (q (w 0x188c2cb83b900ca 0x10c0c085bb0b1e 0x424385d50472 0x100c148816e808b) (w 0x5fc5cd890b01be 0x8e42c786b91496 0x13f40ef40658002 0x6a43c9816105fe))) (q (q (w 0x2d6441d806502ee 0x16ec220858f06da 0x1de00084870472 0xa9430f834d0a05) (w 0x2563f184fd07de 0x292c477847b1736 0xe0c1d2809b05ba 0x163c022878300ee)) (q (w 0x143411c80430b76 0x424384410b12 0x26e2c78000808b 0x2050c5910001) (w 0x125400040a382f6 0x2de2358000815f 0x205ec4610001 0x5dc00040c389aa))))) (q (q (q (q (w 0x3360bf8000818b 0x206ac4690001 0x1bf400040dd89a6 0x39e382800081c7) (w 0x2074c8d50001 0x2e3400040f191c6 0x3e6167800081ef 0x207dc9350001)) (q (w 0x1b1400041098ece 0x43648c80008217 0x2088cb9b0001 0x252c0004113953a) (w 0x45e5308000822b 0x208dc2870001 0x2fb4000411f8b62 0x49e3d580008243))) (q (q (w 0x2094c4870001 0x5f4000412b8882 0x4be2458000825b 0x2021c0430001) (w 0xc000413183ea 0x4ce27880008007 0x209ac8430001 0x1ac000413785ee)) (q (w 0x4e63da800080d7 0x2046c08d0001 0x8cc000405580aa 0x4f62d580008277) (w 0x2024c049092d 0xffc00041418552 0x5163ce80008287 0x20a3c3010001)))) (q (q (q (w 0xd5c000405380a6 0x53e0ac80008297 0x20a8c6c70001 0x14bc000415389ba) (w 0x55e1a8800082ab 0x20acc4430001 0x6d4000415b8b12 0x57e1fa800082bb)) (q (w 0x20b3cbcb0001 0x25423d40018ab2 0x4441d282dd11de 0xe0c40886b91496) (w 0x1142be878300ee 0x4ac04d812902b6 0x292a022c2390b76 0x11f41978183027e))) (q (q (w 0x16ec095809b0a4a 0x50a03bc0430302 0x25604d8a4b017a 0xbfc013807503bd) (w 0x4fe06281a902c2 0xd8403b8095065e 0x1c9c348871505da 0x297438c872509be)) (q (w 0x132410b807d149e 0x188c2cb83bf0f02 0x16ec095809b0afa 0x175411c80430302) (w 0xd8409f806480ef 0x8e42dd812b0136 0x6ac25a850880cb 0x16ec095848108f6)))))) (q (q (q (q (q (w 0x1a445d68152812b 0x2f7c0088725096a 0xdfc1ee83ef07e2 0xb740288095017a) (w 0x44429b815f0776 0x1ae45258163019a 0x85c31280651022 0x11403b878310be)) (q (w 0x10c0c085bb0136 0x1460698402808b 0x19609883db0606 0x17ac08380510609) (w 0x31429b815f00ca 0x4c41fd8a4b00e6 0x8e404d8045017e 0x65c5254045803e))) (q (q (w 0x26c1df832f0e2a 0x16ec1498a850352 0x3e4179837e80a3 0x17b4031853704b2) (w 0x1ae452583bb019a 0x6a404d80510f06 0x1462dd8293150a 0xbe437783f705a1)) (q (w 0x4c406986f30606 0x99c0d48051017e 0x26c0228293150a 0x11600f82390b76) (w 0x31437181730011 0x1e1405f81311496 0x114432809b077e 0x5200fc145003e)))) (q (q (q (w 0xefc3fa4015815e 0x1dba022c01f0ede 0x11b438c4051877e 0x1160a2804480cb) (w 0x1c2401e40778096 0x1dc3c6826f1702 0x1fe42be85970f52 0x1f9201ec01f0fea)) (q (w 0x114020801f074e 0x7a01ec03d0136 0x1f0a01ec03d0fea 0x1e343f884c91102) (w 0x1ea43fc804b00fe 0xf4022801f0fea 0x1fd41d187e48097 0x26c0228041003e))) (q (q (w 0x20341ec401f8096 0x3e405f81428083 0x7c03185ed04b2 0x12c01e80450526) (w 0x19200fc0450b42 0x1f2c20e89970252 0x7c09587b1001a 0x16e4315857d075e)) (q (w 0x284051812c807b 0x7c01e81d0808b 0xf41d784b6807b 0x7c4e2403d803e) (w 0x12640aa841c8097 0x15c15c4065801a 0x6840ce80d5123a 0x4ac09a806b0146))))) (q (q (q (q (w 0x19202bc0a1003e 0x7c01e804b075e 0x4bc02b89c4807b 0x9bc0c04065803e) (w 0x20bc05a87ca80ef 0x1dc1d7859d003e 0x6420889fc80ef 0xb74089841501ba)) (q (w 0x4a42f1847b00aa 0x16cc00f812b09f6 0x1fc036826a80ff 0x1efc3c483e50c62) (w 0x7c03280770f62 0x1e0a01ec0a1007a 0x20b409780570762 0x272a02bc01f007a))) (q (q (w 0x1ef43fa862700c2 0x20b4432858507c6 0xf402b87a1003e 0x64208813c80c3) (w 0x15416e84150226 0x13ec09485e308f6 0x1962d9801f0256 0x217c03bc63300d9)) (q (w 0x1e84050806100ca 0x20b443283e300ae 0x6c201ec01f007a 0x16cc09584fb0b0e) (w 0x161c02a841480af 0x15c2ae812b09f6 0x1a5c3a840558252 0x92c0e687190306)))) (q (q (q (w 0x19243e582ab04d6 0x188c2be80a3001a 0x15e00f812f0766 0x4d403581330191) (w 0x7c006802b0556 0xa408b402b825e 0x35400f822502ce 0x284051812b025e)) (q (w 0x15c1d9802a80c3 0xac1d987b08057 0xfa015c03d003e 0xae0158057803e) (w 0x9ac032c4c906dd 0x1fe00684990c92 0x7c01e802b0766 0x17b40ae402b80ae))) (q (q (w 0x28c06a831900aa 0x114050812f0256 0xac00f829a80af 0x1e409d402b807a) (w 0x22c1fc80ff060e 0x6e42ff8021085e 0x1e602a801f0816 0x28c095823b0245)) (q (w 0x1a400b8166812b 0x1a9c39286630162 0x11425d85f50e32 0x21941f585850baa) (w 0x4ac051801f105a 0x1ef43eb8285025e 0x5e01587610fea 0x2a8c16e88c508f5))))))) (q (q (q (q (q (q (w 0x5c3c18149013a 0x136425684b3012a 0x11406a80610632 0xf4095812f0146) (w 0x1e0a00bc0a10056 0xac0f94045876a 0x10640554061803e 0x8c09481130066)) (q (w 0x524050812b10be 0xac4168061007a 0x181a019c2fb003e 0x404034c4e90e4e) (w 0x20cc52e89850e32 0x189426482170496 0x1fd43b083c10066 0x5c3d085850b46))) (q (q (w 0x1ef43eb8285045e 0xac416886507d6 0x2a8c1704033803e 0x4340668111028e) (w 0x4a409e81270226 0x7c095885f0046 0xf40a480a10056 0x40408280688047)) (q (w 0x20cc52e89850e32 0x189426482170496 0xa141f580330046 0x1e8403087d7045e) (w 0x1d844328585002e 0x168c00f882d0fea 0x1f8a00bc02b0f7a 0x10c4280835d0692)))) (q (q (q (w 0x16cc01580190c02 0x6600b803d0bda 0x2aa011c01f03e5 0x17641b5811100f2) (w 0x2842f685b30256 0x20b401e80170292 0xce0158061003e 0xd24289835d0921)) (q (w 0x6421880310666 0x17b4015805510be 0x2aa00cc017007a 0x5c00f882d0816) (w 0xfe2018c02b007a 0xcc01880190bfe 0x176c2fa87210ce2 0x1f5c264821707d6))) (q (q (w 0x15c3d080610292 0x5c02a885f0bda 0x20b44328585007a 0x7a200bc01f0056) (w 0x1e54324827300ca 0x12c1d9800d0eee 0x1e1200cc043003e 0x7c00c882f076e)) (q (w 0x7c025829a8033 0x2a200cc0170032 0x7c00686ed0546 0x3422581310b76) (w 0xecc11c85bb003e 0x140a00cc0170032 0xeb4416402b854a 0xce00c801f0063))))) (q (q (q (q (w 0x4f2011c0190045 0xd3429a80370056 0x12e4050812b0252 0x4c400c80410472) (w 0x2492015c0170b76 0x1a9c393835f088a 0x1c64199833709c6 0x18945648a4f1262)) (q (w 0xac42f84c9042e 0x104041827f0546 0x8c09884b90292 0x1fd43b085bb0baa) (w 0x7c4168585010e 0x1f5c43280170066 0x4c402040238032 0x8c14983b50f06))) (q (q (w 0x5c00f882d0b76 0x3f200bc1450032 0xa4c04280810bc6 0x2c7c00b4019802e) (w 0x13040b587ec803f 0x19e433d864f0cd6 0x7dc08180cf0cea 0x1a14583828904f6)) (q (w 0x1a9c39381650232 0xa1438c87250d2e 0x16141f486271396 0x8bc0c685a70bb6) (w 0x189442f4023802e 0x824285402b8c46 0x11bc11387d68067 0x161401bc0170a9a)))) (q (q (q (w 0x5c244890a807b 0x24427b80588083 0x178c00a8225055e 0x13fc48e4043802e) (w 0x5411280430122 0x2a021c0170bc6 0x5c14980850bc6 0x12e1df854a8017)) (q (w 0x26202ac7271425 0x19240a480db006a 0x85402781ba806b 0x13e00b818d051a) (w 0x54429f80070561 0x8942f6835d069a 0x1c54063804a800f 0x14f202bc01705be))) (q (q (w 0x3e407140598186 0x17bc30584f70ada 0x23c15740618526 0x14340a485ed128a) (w 0x1d4039829c80cb 0x102c2da85fa80d3 0x1e605385ee80e7 0xc5a040c3310955)) (q (w 0x204041cbdf0992 0x20600b862707d2 0x408480bf0281 0x2841de8015011a) (w 0x5c0c0806b0146 0x2041f4808300d7 0x2872040c0170c4e 0x19fc32e830b03c6)))))) (q (q (q (q (q (w 0xa1434c869d04aa 0x9b40c687d7091a 0xeec16b4083802e 0xfa403683b9011b) (w 0x442047c0810c4e 0x2d6407880fb08a2 0x24641d836d017e 0xe8404880231059)) (q (w 0xee407581b30fae 0x8c06580ec8047 0xee41698409005e 0xfa40368081011e) (w 0x5a011c6270102 0x55c02940338066 0xcc0e48005004a 0x52c07b8225022e))) (q (q (w 0x19240c080a3002a 0x1601180a1077a 0x13241138bf10ed9 0x5c2be86250baa) (w 0x43a012c0050e3a 0x131c26481db0686 0x1ab438d86710616 0x7c398872b0e5e)) (q (w 0x1ef43b087f5045e 0x940c0814f0fae 0x8c2ea80050c4a 0x89c1d987ca800b) (w 0x9600b857d00d6 0x3c401283b30125 0x9600281810146 0x3c4012803d1059)))) (q (q (q (w 0x3cc03581810146 0x472002c023000a 0x13c1ca8b3b070e 0xc3434a81dd0e6e) (w 0x13ac425833b068a 0x8c2ea818d0036 0x1a44384869700a2 0x1f14385871b0e26)) (q (w 0x188c2be80050026 0xb5a009c71d002e 0x14009802f0106 0x47c06285ac8037) (w 0xf741f5807f01e2 0x1c6c425833b0976 0x6c2ea885d0e16 0x188c01180050366))) (q (q (w 0x22410f40258afa 0x33408580d100ba 0x2fc0788325039e 0x943dd83b30f62) (w 0x8c00281b30036 0xa409e80b6804b 0xb7c5a480ff080e 0x93452485750292)) (q (w 0x2ac00b80f30142 0x49414e402981e6 0x91413084ef040a 0x2b8400081091546) (w 0x217c02380290176 0x1407981b3004a 0x6c01180f10142 0x13bc034809e8053))))) (q (q (q (q (w 0x334123811105c2 0x524012885f0052 0x6cc011801b01e6 0x124c00b401b800a) (w 0x96002801b0026 0x85c3d982db0a8d 0x943de84210992 0x6c01180a10026)) (q (w 0x1532009c017000a 0x5c00d80050afa 0x9424987bc804b 0x1400d801301e6) (w 0x1bc002c0170046 0x6e00280ad0027 0x2fc0788459039d 0x1a7432e83b3105e))) (q (q (w 0x9bc01d862b07aa 0x5c3ec818d0366 0x1efc00d806b015a 0x1c9c00f401b800a) (w 0x7ac2c5882e8047 0x1e1402482a71682 0x18b419f851510ca 0x140098ac509ca)) (q (w 0x198c33880170036 0x18b400f87310e5e 0x7e00987d70036 0x60400f814f10c9) (w 0x1a2a00fc013000a 0x9b410b8a1d0a0e 0x1400f818d0f0a 0x1efc00b80130036)))) (q (q (q (w 0x3c401f4013800a 0x4c00281810146 0x6c272800500e2 0x46c153401f802e) (w 0x960c0886501e6 0xf7c3eb80230de9 0x139443280f30c5a 0x1efc00b8025042e)) (q (w 0x1400d8013003e 0x4e2df84aa800b 0x932003c2a1000d 0x1d407a805b02ae) (w 0x45c0038677055e 0x2840518015044a 0x4c02b40078bc6 0x9441ae4013800a))) (q (q (w 0x524039806b00ca 0x60405180f105be 0x5c00285ed0026 0x17a408a40158772) (w 0x90c157802106fa 0x5e402e808b0a6e 0x73c2a480c5019a 0x28416880bf01e2)) (q (w 0x2cc00dc5ed0292 0x17b400980150366 0x362009c0050772 0x29200ac013000a) (w 0x4c0c0801501d2 0x1dc009808c802b 0x219200ac01507d2 0x25c189801f8026)))))))) (q (q (q (q (w 0x560098005002a 0xea441d80c701dd 0x1400a85ed05be 0x1eb400b80130f06) (w 0x1400a85ed0142 0x28c0788030802b 0xcfc010c6b30302 0x1431085e310be)) (q (w 0x8e009801507d2 0x10c04883ad0019 0x8c00980150a1a 0x82011c0050706) (w 0x8c42f833f0c66 0x1a04009801507d2 0xf8c03640218026 0x6040f882e5001a))) (q (q (w 0x32c2d085dd026e 0x8600a80050042 0x79a011c0790bf9 0x8404b801f0b42) (w 0x4c00a80050142 0x860638072803f 0x1405f81410035 0x3200dc01f002a)) (q (w 0x8441d801b0736 0x7c07981490bda 0xb7c0028013002a 0x1040884005802e) (w 0x11bc0d980c5019a 0x1532009c005049e 0x5c00682e50b0a 0x6e0478038802b)))) (q (q (q (w 0x5c00282df16ad 0x168403682e4803f 0x189c1f4801f0196 0x6c00280850302) (w 0x7c00182a68043 0xe002801b0042 0x28425585dd11ad 0x187200dc0050006)) (q (w 0x176c2c284c9042e 0x7c400682e50046 0x7c2d085dd0436 0x8e413380d7031e) (w 0x6c042800b0302 0xc00282930a66 0xa4c00d818f054e 0xada001c0050006))) (q (w 0x2e3a005c0030c92 0x12c00dc71900aa 0x15f4005807d0e2a 0x18842ea800505be) (w 0xb802e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,15234908292),(1,97),(2,182),(3,8892091835436369838176),(4,959367336212717664),(5,1157508675641778297),(6,17181605972),(7,74355948493302104469954663),(8,128657491853459),(9,136353871601784),(10,9445813946206615740457),(11,102),(12,1085468126248902782),(13,63308844544743708871912742713228664935),(14,136905573720160),(19,118209782243472),(21,1117024657641300093),(22,16644014165),(26,8892299018064478019680),(27,9150157086440144404593),(31,14228095097),(34,136349643374677),(38,16644014105),(43,83571340419168),(44,9445818464105330745520),(47,92369178402948),(48,5192893616968577875356675093069950),(49,120408805195872),(62,14020102026598940573809),(66,12282306713),(67,136351723749416),(80,245),(85,136353804124245),(98,1351843),(99,968391031161602144),(102,1351813),(110,16175177963),(112,968389380887797856),(114,963857191877664914),(115,9224480051570021122226),(120,14295531673),(143,15839436933),(144,132507057733765),(152,12282175621),(156,8892375602900999250084),(161,117111143194772),(164,10805780576),(166,824255499570495584),(172,117112082899040),(179,1044959372592316548),(192,1376296),(215,783718705347706983),(226,1121530459916017760),(244,131955623329888),(261,1153058959533727870),(278,968374537145278590),(329,12819292286),(347,131951596871792),(367,1630311),(399,131953274978463),(405,16174686366),(422,132505178087520),(514,8892326039662778892384),(515,122610245099616),(517,122609975935072),(518,122609976205408),(519,122606217838688),(529,122610378874976),(530,122609573568608),(567,136347495350312),(592,1117024664620957799),(607,8892123356786410455136),(639,132507191599230),(665,16577388670),(667,117112149655684),(675,38388006967749042118377520),(678,4686036008454905978921),(731,16846250110),(758,17248010336),(759,1153052361390276734),(803,17249017952),(804,17248952416),(827,1085471975613513824),(860,1117009816449097848),(872,729666712316706840),(879,783718705347731559),(906,14362542201),(1116,316951037953344634974037065776),(1118,1108003720128938134),(1131,140754200461495),(1158,9076622335366153789543),(1161,954852741401976978),(1192,108312969625746),(1209,1053962173263577112),(1279,963857191877664917),(1317,134152700854420),(1479,999917329072046263),(1513,963858841145106578)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2446871 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (w 0x20b400fcb8f1075 0x22e42c282db07fa 0x85c26480370a8e 0x1924005846f10be) (w 0x1412782df0c42 0x2e00b85d50006 0x861958067097d 0x1b4429e834d004d)) (q (w 0x374073811f096a 0x564195897301be 0xd842068407117a 0xefc38a8b8f0b7a) (w 0xecc006800305be 0x5c00580050472 0x6c38a4023856e 0xecc006802300fa))) (q (q (w 0x175416f86230afa 0x6e00b80050016 0x564013805f0041 0xd8435c80c101c2) (w 0x93c23781b30006 0x1405080131496 0x86050837a8027 0x22e416d83fd003d)) (q (w 0x217c26482170a8e 0x175416f802b002a 0x5c002824f08de 0x34009883a802b) (w 0x1e0c00a83b50752 0x28400e800b0036 0x82005c003000a 0x1b7c29b8221080a)))) (q (q (q (w 0xc0508a4b018a 0x8e4299829304ca 0x47a009c017000a 0x14b403040158242) (w 0x2f4c2078139029a 0x91c05c89ff0002 0xb7c06380150026 0xa4c13385ed00c6)) (q (w 0x1c00285330472 0x4e00b850d0006 0x17bc19584ff0ced 0xa4c11c840b045a) (w 0x5600185ed000a 0x16dc21280590021 0x3940a6820b0bde 0x17b403d822109fe))) (q (q (w 0xa4c133800300c6 0x5400285330472 0x3c4898a4a8023 0x4c00886df035e) (w 0x994050850d000e 0x1429982930472 0x15a003c0170006 0xdea007c0030016)) (q (w 0x8240a685ef0846 0x33436f853703fe 0x17b40508a4b018a 0x14cc14982650006) (w 0x4600b80050472 0x27fc5e9831f0299 0xa4c13380110172 0x1c00285330472))))) (q (q (q (w 0x5c00182df018e 0x6cc0078086800f 0x1e0058005000e 0x1c006800f0089) (w 0x235c001800b0bda 0x14050800b0bda 0x3144a840078006 0x2fc07880090286)) (q (w 0x2aa004c003000a 0xd4324800d0766 0x28400181c5010a 0x2e0038009000a) (w 0x3e2c2857d1059 0x604005854d03d1 0x714004800f010a 0x140508003000e))) (q (q (w 0x1b7c0b3400b802e 0x24340ff84a10002 0x14cc0a6801904ca 0x524004800b0526) (w 0x1c0e28131010a 0xc00282390142 0x740264001802e 0xc3c280050142)) (q (w 0x191c43240078002 0x2401f80010006 0xb2005c001000e 0x140508003038a) (w 0x24005800d0002 0xe 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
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
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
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
  intro h14 h22 h36 h44 h52 h92 h93 h94 h100 h126
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u86 := (R u22 Z1076 22)
  have u30 := (R u94 Z1500 94)
  have u96 := (R (R u94 (R (R (R Z1550 u78 78) u86 86) u93 93) 94) u126 126)
  have u90 := (R (R u94 (R (R (R Z1551 u78 78) u86 86) u93 93) 94) u126 126)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u26 := (R u90 Z1288 90)
  have good : Claims4 f s2446871 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4115,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u71 Z1165 71),Z2388,Z3232⟩,⟨(R u71 (R Z333 u69 69) 71),Z1564,Z2644,Z3469⟩,⟨(R u14 Z602 14),(R u101 Z1896 101),Z2843,Z3833⟩,⟨(R Z913 u86 86),(R Z2169 u108 108),(R u57 Z2949 57),Z3956⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4131,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u96 Z1217 96),Z2464,Z3264⟩,⟨(R u65 Z424 65),(R u96 (R u94 Z1635 94) 96),(R Z2698 u100 100),Z3581⟩,⟨Z728,(R u101 Z1941 101),Z2890,Z3877⟩,⟨Z950,(R u44 (R u36 Z2228 36) 44),(R u57 Z3011 57),Z3996⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4147,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u121 Z1277 121),(R u121 Z2516 121),(R u96 Z3299 96)⟩,⟨(R u90 Z486 90),Z1712,(R u22 Z2762 22),Z3706⟩,⟨Z791,(R u36 Z2029 36),Z2911,(R Z3907 u93 93)⟩,⟨Z999,Z2276,(R u44 Z3062 44),Z4049⟩⟩,⟨⟨⟨(R u22 (R u14 Z261 14) 22),(R Z4163 u126 126),(R u22 (R u14 Z261 14) 22),(R u22 (R u14 Z261 14) 22)⟩,Z1384,Z2583,Z3338⟩,⟨Z538,(R u36 Z1819 36),Z2807,Z3787⟩,⟨Z859,(R u121 Z2093 121),(R u121 Z2933 121),Z3933⟩,⟨(R (R (R Z1074 u69 69) u86 86) u93 93),(R u14 Z2339 14),(R u57 Z3118 57),Z4085⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4119,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u71 Z1174 71),Z2411,Z3236⟩,⟨(R u71 Z366 71),Z1569,Z2675,Z3501⟩,⟨(R (R Z651 u69 69) u93 93),(R u101 (R Z1904 u69 69) 101),Z2856,Z3858⟩,⟨Z922,Z2214,(R u121 Z2974 121),Z3982⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4135,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u96 Z1228 96),Z2476,Z3269⟩,⟨Z440,(R u96 (R u94 Z1646 94) 96),(R u37 Z2716 37),Z3591⟩,⟨(R u71 Z742 71),(R u37 (R u7 Z1974 7) 37),Z2896,Z3881⟩,⟨Z958,(R u44 (R u36 Z2232 36) 44),(R u57 Z3015 57),Z4036⟩⟩,⟨⟨⟨(R u36 Z156 36),(R Z4151 u126 126),(R u36 Z156 36),(R u36 Z156 36)⟩,(R u94 (R u90 Z1332 90) 94),(R u121 Z2529 121),(R u96 Z3310 96)⟩,⟨Z499,(R u36 Z1728 36),(R u22 Z2768 22),Z3753⟩,⟨(R u96 Z803 96),Z2052,(R u57 Z2918 57),Z3920⟩,⟨Z1012,(R u37 Z2294 37),(R Z3100 u92 92),(R Z4055 u93 93)⟩⟩,⟨⟨⟨(R u7 Z306 7),(R Z4167 u126 126),(R u7 Z306 7),(R u7 Z306 7)⟩,(R Z1391 u92 92),Z2591,Z3385⟩,⟨Z545,(R u44 (R u36 Z1829 36) 44),Z2815,Z3820⟩,⟨(R u22 Z871 22),(R u121 Z2106 121),(R u121 Z2937 121),Z3940⟩,⟨(R u22 Z1089 22),(R u14 Z2345 14),(R u121 Z3143 121),Z4089⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4123,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u22 Z1183 22),Z2420,Z3256⟩,⟨(R u71 Z370 71),(R u96 Z1585 96),Z2682,Z3515⟩,⟨(R (R u14 Z675 14) u30 30),(R u101 Z1932 101),(R Z2881 u52 52),Z3862⟩,⟨Z935,(R Z2219 u108 108),(R u121 (R u90 Z2981 90) 121),Z3988⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4139,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u57 Z1250 57),Z2485,Z3276⟩,⟨(R u14 Z453 14),(R u37 (R u1 Z1666 1) 37),(R u101 Z2734 101),Z3620⟩,⟨(R u71 Z751 71),(R u101 (R u71 Z2000 71) 101),Z2901,Z3886⟩,⟨Z969,(R u44 Z2236 44),(R u121 Z3029 121),Z4041⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4155,(R u36 Z161 36),(R u36 Z161 36)⟩,Z1346,(R Z2563 u52 52),Z3321⟩,⟨Z520,Z1757,(R u22 Z2773 22),Z3763⟩,⟨(R u1 Z823 1),(R Z2060 u100 100),(R u57 Z2923 57),Z3924⟩,⟨(R Z1021 u92 92),(R u101 Z2310 101),(R (R Z3104 u92 92) u108 108),(R Z4059 u93 93)⟩⟩,⟨⟨(R u71 Z319 71),Z1404,(R Z2616 u52 52),Z3401⟩,⟨Z574,(R u37 Z1879 37),Z2830,Z3824⟩,⟨(R u22 Z883 22),Z2142,(R u121 Z2941 121),Z3947⟩,⟨(R (R u22 Z1102 22) u30 30),Z2366,(R Z3181 u30 30),Z4095⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4127,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u22 Z1198 22),Z2432,Z3260⟩,⟨(R u1 Z396 1),Z1597,Z2691,Z3574⟩,⟨(R u7 Z714 7),(R u101 Z1937 101),Z2886,Z3873⟩,⟨Z944,(R u44 Z2224 44),(R u57 Z3001 57),Z3992⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4143,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u121 (R u90 Z1265 90) 121),(R u57 Z2490 57),Z3295⟩,⟨(R u90 Z476 90),(R u101 (R u65 Z1692 65) 101),Z2748,Z3670⟩,⟨(R u14 Z769 14),Z2025,Z2907,Z3896⟩,⟨(R Z994 u52 52),(R u44 (R u36 Z2240 36) 44),(R u121 Z3039 121),Z4045⟩⟩,⟨⟨⟨Z184,Z4159,Z184,Z184⟩,Z1365,(R Z2567 u52 52),Z3327⟩,⟨Z526,Z1765,(R (R Z2803 u86 86) u126 126),Z3780⟩,⟨(R u65 Z845 65),(R u57 Z2074 57),(R u57 Z2929 57),Z3929⟩,⟨(R u22 Z1028 22),(R u101 Z2320 101),(R u57 Z3111 57),(R (R Z4063 u93 93) u126 126)⟩⟩,⟨⟨(R u71 Z328 71),(R Z1469 u30 30),Z2630,Z3427⟩,⟨(R (R Z595 u92 92) u108 108),(R u101 Z1890 101),Z2836,Z3828⟩,⟨(R u90 Z904 90),(R Z2165 u108 108),(R u121 Z2945 121),Z3952⟩,⟨(R u7 Z1146 7),(R (R Z2380 u78 78) u126 126),Z3211,(R Z4099 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4116,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u71 Z1167 71),Z2392,Z3233⟩,⟨Z334,Z1565,Z2645,Z3472⟩,⟨(R u14 Z605 14),(R u101 Z1898 101),Z2847,Z3837⟩,⟨Z917,Z2170,(R u57 Z2951 57),Z3957⟩⟩,⟨⟨⟨Z61,Z4132,Z61,Z61⟩,(R u96 Z1225 96),Z2465,Z3265⟩,⟨(R u65 Z427 65),(R u96 (R u94 Z1636 94) 96),(R Z2699 u100 100),Z3583⟩,⟨(R u71 Z736 71),(R u37 (R u7 Z1962 7) 37),Z2891,Z3878⟩,⟨Z952,(R u44 Z2229 44),(R u57 Z3012 57),(R Z3997 u126 126)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4148,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u94 (R u90 Z1319 90) 94),(R u121 Z2519 121),(R u96 Z3300 96)⟩,⟨(R Z488 u78 78),(R u36 Z1724 36),Z2764,Z3710⟩,⟨(R u96 Z794 96),(R u36 Z2030 36),(R u57 Z2914 57),(R Z3908 u93 93)⟩,⟨Z1000,(R u37 Z2281 37),(R u44 Z3071 44),(R Z4051 u93 93)⟩⟩,⟨⟨⟨(R u22 (R u14 Z264 14) 22),Z4164,(R u22 (R u14 Z264 14) 22),(R u22 (R u14 Z264 14) 22)⟩,(R Z1388 u92 92),Z2586,Z3339⟩,⟨Z540,(R u44 (R u36 Z1820 36) 44),Z2808,Z3789⟩,⟨Z864,(R u121 Z2096 121),(R u121 Z2934 121),Z3934⟩,⟨(R u22 Z1077 22),Z2341,(R u57 Z3123 57),Z4086⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4120,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u71 Z1175 71),Z2414,Z3237⟩,⟨(R u71 Z367 71),Z1571,Z2677,Z3508⟩,⟨(R u14 Z654 14),(R u37 Z1912 37),Z2858,Z3859⟩,⟨Z924,Z2215,(R u121 Z2975 121),(R Z3983 u93 93)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4136,(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z1231 u86 86),(R Z2482 u108 108),Z3270⟩,⟨(R u14 Z441 14),(R u96 (R u94 Z1647 94) 96),Z2722,Z3593⟩,⟨(R u71 Z745 71),(R u101 (R u71 Z1988 71) 101),Z2897,Z3882⟩,⟨Z961,(R u44 Z2233 44),(R u121 Z3026 121),Z4037⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4152,(R u36 Z157 36),(R u36 Z157 36)⟩,(R u94 (R u90 Z1333 90) 94),(R u121 Z2532 121),(R Z3311 u126 126)⟩,⟨Z500,Z1729,Z2770,Z3754⟩,⟨(R u96 Z804 96),Z2053,(R u57 Z2919 57),Z3921⟩,⟨(R Z1017 u92 92),Z2299,(R (R Z3101 u92 92) u108 108),(R Z4056 u93 93)⟩⟩,⟨⟨(R u7 Z315 7),(R Z1392 u92 92),Z2592,Z3386⟩,⟨Z546,(R u36 Z1831 36),Z2817,Z3821⟩,⟨(R u22 Z876 22),(R u121 Z2109 121),(R u121 Z2938 121),Z3943⟩,⟨(R u22 Z1092 22),(R u14 Z2348 14),(R (R Z3155 u93 93) u126 126),Z4090⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4124,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u22 Z1186 22),Z2424,Z3257⟩,⟨Z386,(R u96 Z1586 96),Z2684,Z3531⟩,⟨(R (R u14 Z676 14) u30 30),(R u101 Z1933 101),(R Z2882 u52 52),Z3864⟩,⟨Z938,(R Z2220 u108 108),(R u121 (R u90 Z2982 90) 121),Z3989⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4140,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u57 Z1251 57),(R Z2486 u108 108),Z3278⟩,⟨(R Z464 u26 26),(R u37 (R u1 Z1672 1) 37),(R u101 Z2736 101),Z3663⟩,⟨Z754,Z2011,Z2903,Z3888⟩,⟨Z970,(R u44 (R u36 Z2237 36) 44),(R u121 Z3036 121),Z4042⟩⟩,⟨⟨⟨Z178,(R Z4156 u126 126),Z178,Z178⟩,Z1362,(R Z2564 u52 52),Z3322⟩,⟨Z522,Z1758,Z2780,Z3775⟩,⟨Z833,Z2064,(R u57 Z2925 57),Z3925⟩,⟨(R Z1022 u92 92),(R u101 Z2311 101),Z3105,(R Z4060 u93 93)⟩⟩,⟨⟨(R u71 Z320 71),Z1414,(R Z2618 u52 52),Z3412⟩,⟨Z577,(R u37 Z1880 37),Z2832,Z3825⟩,⟨(R u90 Z892 90),Z2150,(R u121 Z2942 121),Z3949⟩,⟨(R u7 Z1139 7),(R Z2376 u126 126),(R Z3182 u30 30),Z4096⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z4128 u126 126),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1201,Z2434,Z3261⟩,⟨(R u1 Z398 1),Z1598,(R Z2694 u100 100),Z3575⟩,⟨(R u7 Z720 7),(R u101 Z1938 101),Z2887,Z3874⟩,⟨Z945,(R u44 (R u36 Z2225 36) 44),(R u57 Z3002 57),Z3993⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4144,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u121 (R u90 Z1270 90) 121),(R u57 Z2493 57),Z3296⟩,⟨(R u90 Z480 90),(R u101 (R u65 Z1698 65) 101),Z2753,Z3675⟩,⟨(R u14 Z771 14),Z2026,Z2908,Z3900⟩,⟨(R Z995 u52 52),(R u44 (R u36 Z2241 36) 44),(R u121 Z3040 121),Z4046⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z4160 u126 126),(R Z189 u100 100),(R Z189 u100 100)⟩,Z1366,Z2568,Z3328⟩,⟨Z529,(R u36 Z1773 36),(R (R Z2804 u86 86) u126 126),Z3783⟩,⟨(R u65 Z847 65),(R u57 Z2076 57),(R u121 Z2930 121),Z3930⟩,⟨(R u22 Z1032 22),(R u101 Z2322 101),(R u57 Z3112 57),(R Z4064 u93 93)⟩⟩,⟨⟨(R u71 Z330 71),(R Z1470 u30 30),Z2641,Z3430⟩,⟨(R (R Z596 u92 92) u108 108),(R u101 Z1891 101),Z2837,Z3829⟩,⟨(R u90 Z905 90),(R Z2166 u108 108),Z2946,Z3953⟩,⟨(R u7 Z1148 7),(R (R Z2381 u78 78) u126 126),Z3219,(R Z4100 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4117,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u71 Z1169 71),Z2404,Z3234⟩,⟨(R u7 Z338 7),Z1566,Z2646,Z3477⟩,⟨(R u14 Z609 14),(R u101 Z1899 101),Z2850,Z3839⟩,⟨Z919,(R u44 Z2172 44),(R u57 Z2952 57),(R Z3958 u126 126)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4133,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u96 Z1226 96),Z2470,Z3266⟩,⟨(R u65 Z428 65),(R u96 Z1640 96),Z2700,Z3585⟩,⟨(R u71 Z739 71),(R u37 (R u7 Z1971 7) 37),Z2892,Z3879⟩,⟨Z954,(R u44 Z2230 44),(R u57 Z3013 57),Z3998⟩⟩,⟨⟨⟨Z141,Z4149,Z141,Z141⟩,(R u94 (R u90 Z1320 90) 94),(R u121 Z2523 121),(R u96 Z3308 96)⟩,⟨Z493,(R u36 Z1725 36),(R u22 Z2766 22),Z3733⟩,⟨(R u96 Z801 96),Z2031,(R u57 Z2915 57),Z3914⟩,⟨Z1002,(R u37 Z2285 37),(R Z3074 u52 52),(R Z4052 u93 93)⟩⟩,⟨⟨⟨(R u22 (R u14 Z267 14) 22),(R Z4165 u126 126),(R u22 (R u14 Z267 14) 22),(R u22 (R u14 Z267 14) 22)⟩,(R Z1389 u92 92),Z2588,Z3382⟩,⟨Z541,(R u36 Z1825 36),Z2811,Z3792⟩,⟨(R u22 Z865 22),(R u121 Z2100 121),(R u121 Z2935 121),(R Z3936 u126 126)⟩,⟨(R u22 Z1080 22),(R u14 Z2342 14),(R u57 Z3124 57),Z4087⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4121,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1177,Z2415,Z3247⟩,⟨(R u71 Z368 71),Z1572,Z2678,Z3509⟩,⟨(R u14 Z657 14),(R u37 Z1913 37),Z2859,Z3860⟩,⟨Z926,(R Z2217 u108 108),(R u121 (R u90 Z2976 90) 121),Z3985⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4137,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1235,(R Z2483 u108 108),Z3272⟩,⟨Z444,(R u96 (R u94 Z1648 94) 96),(R u101 Z2729 101),Z3596⟩,⟨(R u71 Z748 71),(R u101 (R u71 Z1997 71) 101),Z2898,Z3883⟩,⟨Z964,(R u44 (R u36 Z2234 36) 44),(R u121 Z3027 121),Z4039⟩⟩,⟨⟨⟨Z158,Z4153,Z158,Z158⟩,(R (R u90 Z1338 90) u92 92),Z2541,Z3317⟩,⟨Z503,Z1731,(R u22 Z2771 22),Z3756⟩,⟨(R Z806 u78 78),Z2057,(R u57 Z2920 57),Z3922⟩,⟨(R Z1018 u92 92),(R u101 Z2304 101),(R (R Z3102 u92 92) u108 108),(R Z4057 u93 93)⟩⟩,⟨⟨(R u7 Z316 7),Z1402,Z2594,Z3388⟩,⟨(R u44 Z564 44),(R u44 (R u36 Z1836 36) 44),Z2824,Z3822⟩,⟨(R u22 Z877 22),Z2117,(R u121 Z2939 121),(R Z3944 u93 93)⟩,⟨(R (R u22 Z1098 22) u30 30),(R u14 Z2349 14),Z3179,Z4092⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4125,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u22 Z1194 22),Z2427,Z3258⟩,⟨Z387,(R u96 Z1588 96),Z2686,Z3534⟩,⟨(R (R u14 Z678 14) u30 30),(R u101 Z1934 101),(R Z2884 u52 52),Z3866⟩,⟨Z940,(R Z2221 u108 108),Z2999,Z3990⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4141,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u57 Z1253 57),(R Z2487 u108 108),Z3281⟩,⟨(R u90 Z469 90),(R u37 (R u1 Z1677 1) 37),(R u101 Z2740 101),Z3665⟩,⟨Z758,(R u36 Z2022 36),Z2904,Z3889⟩,⟨(R Z992 u52 52),(R u44 (R u36 Z2238 36) 44),(R u121 Z3037 121),Z4043⟩⟩,⟨⟨⟨Z179,Z4157,Z179,Z179⟩,Z1363,(R Z2565 u52 52),Z3323⟩,⟨Z523,(R Z1760 u100 100),Z2791,Z3776⟩,⟨(R u65 Z840 65),(R u57 Z2067 57),(R u57 Z2926 57),Z3926⟩,⟨Z1023,(R u101 Z2313 101),(R u57 Z3106 57),(R Z4061 u93 93)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z1415 u26 26) u32 32),(R Z2619 u52 52),Z3424⟩,⟨Z583,(R u37 (R Z1888 u5 5) 37),Z2833,Z3826⟩,⟨Z894,Z2161,(R u121 Z2943 121),Z3950⟩,⟨(R u7 Z1141 7),(R (R Z2378 u78 78) u126 126),(R Z3183 u30 30),Z4097⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R Z4129 u126 126),(R u1 Z42 1),(R u1 Z42 1)⟩,(R u96 Z1213 96),Z2435,Z3262⟩,⟨Z410,(R Z1605 u93 93),(R Z2696 u100 100),Z3577⟩,⟨(R u7 Z723 7),(R u101 Z1939 101),Z2888,Z3875⟩,⟨Z947,(R u44 Z2226 44),(R u57 Z3003 57),Z3994⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4145 u126 126),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u121 (R u90 Z1271 90) 121),(R u57 Z2497 57),(R u96 Z3297 96)⟩,⟨Z481,(R u101 (R u65 Z1703 65) 101),Z2755,Z3677⟩,⟨(R Z783 u32 32),Z2027,Z2909,Z3905⟩,⟨(R Z996 u52 52),(R u44 Z2242 44),(R u121 Z3041 121),Z4047⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4161,(R Z190 u100 100),(R Z190 u100 100)⟩,Z1367,Z2570,Z3335⟩,⟨Z531,(R Z1813 u100 100),(R (R Z2805 u86 86) u126 126),Z3784⟩,⟨(R u65 Z849 65),(R u57 Z2080 57),(R u121 Z2931 121),Z3931⟩,⟨Z1062,Z2329,(R u57 Z3116 57),Z4083⟩⟩,⟨⟨(R u71 Z331 71),(R Z1472 u30 30),Z2642,Z3458⟩,⟨(R (R Z597 u92 92) u108 108),(R u101 Z1892 101),Z2839,Z3830⟩,⟨Z906,(R Z2167 u108 108),(R u57 Z2947 57),Z3954⟩,⟨(R u7 Z1149 7),Z2382,Z3220,Z4102⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4118,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u71 Z1172 71),Z2409,Z3235⟩,⟨(R u71 Z365 71),Z1568,Z2674,Z3498⟩,⟨(R (R (R Z649 u69 69) u78 78) u93 93),(R u101 Z1901 101),Z2855,Z3854⟩,⟨Z921,Z2188,(R u57 Z2954 57),Z3959⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4134,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1227,Z2475,Z3267⟩,⟨Z436,(R u96 Z1641 96),(R u37 Z2703 37),Z3589⟩,⟨(R u71 Z740 71),(R u37 (R u7 Z1973 7) 37),Z2895,Z3880⟩,⟨Z956,(R u44 (R u36 Z2231 36) 44),(R u57 Z3014 57),(R Z4034 u93 93)⟩⟩,⟨⟨⟨Z155,Z4150,Z155,Z155⟩,(R u94 (R u90 Z1331 90) 94),(R u121 Z2525 121),(R u96 Z3309 96)⟩,⟨Z496,(R u36 Z1726 36),Z2767,Z3752⟩,⟨Z802,Z2051,(R u57 Z2916 57),Z3919⟩,⟨Z1006,(R u37 Z2291 37),(R Z3099 u108 108),(R Z4054 u93 93)⟩⟩,⟨⟨⟨(R (R (R Z298 u69 69) u78 78) u86 86),Z4166,(R (R (R Z298 u69 69) u78 78) u86 86),(R (R (R Z298 u69 69) u78 78) u86 86)⟩,(R Z1390 u92 92),Z2589,Z3384⟩,⟨Z544,(R u44 (R u36 Z1827 36) 44),Z2813,Z3809⟩,⟨Z868,(R u121 Z2102 121),(R u121 Z2936 121),Z3938⟩,⟨(R u22 Z1083 22),(R u14 Z2344 14),(R u121 Z3142 121),Z4088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4122,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1182,Z2418,Z3253⟩,⟨(R u71 Z369 71),(R u96 Z1584 96),Z2680,Z3512⟩,⟨(R u14 Z661 14),Z1931,(R Z2880 u52 52),Z3861⟩,⟨Z932,(R Z2218 u108 108),(R u121 Z2980 121),Z3986⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4138 u126 126),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u57 Z1248 57),(R Z2484 u108 108),Z3275⟩,⟨(R u14 Z451 14),(R u96 (R Z1657 u92 92) 96),(R u101 Z2732 101),Z3613⟩,⟨(R u71 Z749 71),(R u101 (R u71 Z1999 71) 101),Z2900,Z3884⟩,⟨Z966,(R u44 Z2235 44),(R u121 Z3028 121),Z4040⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4154,(R u36 Z160 36),(R u36 Z160 36)⟩,Z1341,(R Z2562 u52 52),Z3319⟩,⟨Z515,Z1755,(R u22 Z2772 22),Z3757⟩,⟨Z811,(R Z2059 u100 100),(R u57 Z2922 57),Z3923⟩,⟨(R Z1020 u92 92),(R u101 Z2307 101),(R (R Z3103 u92 92) u108 108),(R Z4058 u93 93)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1403,(R Z2615 u52 52),Z3390⟩,⟨Z573,(R u37 Z1873 37),Z2829,Z3823⟩,⟨Z880,(R u44 Z2119 44),(R u121 Z2940 121),Z3946⟩,⟨(R (R u22 Z1101 22) u30 30),Z2356,(R Z3180 u30 30),Z4093⟩⟩⟩,⟨⟨⟨⟨Z35,Z4126,Z35,Z35⟩,(R u22 Z1195 22),Z2430,Z3259⟩,⟨(R u1 Z389 1),(R u96 Z1589 96),Z2688,Z3572⟩,⟨(R u7 Z713 7),(R u101 Z1936 101),(R Z2885 u52 52),Z3868⟩,⟨Z943,Z2222,(R u57 Z3000 57),Z3991⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4142,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u57 Z1254 57),Z2488,(R Z3289 u32 32)⟩,⟨Z470,(R u37 (R u1 Z1678 1) 37),(R u101 Z2746 101),Z3666⟩,⟨(R u14 Z759 14),(R u36 Z2023 36),Z2906,Z3895⟩,⟨(R Z993 u52 52),(R u44 Z2239 44),(R u121 Z3038 121),Z4044⟩⟩,⟨⟨⟨Z181,Z4158,Z181,Z181⟩,Z1364,Z2566,Z3324⟩,⟨Z525,(R Z1761 u100 100),(R (R Z2801 u86 86) u126 126),Z3778⟩,⟨(R u65 Z843 65),(R u57 Z2070 57),(R u57 Z2927 57),Z3928⟩,⟨(R u22 Z1025 22),(R u101 Z2316 101),(R u57 Z3110 57),(R Z4062 u93 93)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z1420 u26 26) u32 32),Z2627,Z3425⟩,⟨(R Z593 u92 92),(R u101 Z1889 101),Z2834,Z3827⟩,⟨(R u90 Z899 90),(R Z2164 u108 108),(R u121 Z2944 121),Z3951⟩,⟨(R u7 Z1145 7),(R (R Z2379 u78 78) u126 126),(R Z3184 u30 30),Z4098⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4130,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1215,Z2463,Z3263⟩,⟨(R u65 Z415 65),(R u96 (R u94 Z1634 94) 96),(R Z2697 u100 100),Z3579⟩,⟨(R u7 Z725 7),(R u101 Z1940 101),Z2889,Z3876⟩,⟨Z948,(R u44 Z2227 44),(R u57 Z3010 57),Z3995⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4146,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u121 Z1276 121),(R u57 Z2503 57),Z3298⟩,⟨(R u90 Z482 90),(R u101 (R u65 Z1704 65) 101),(R u22 Z2760 22),Z3703⟩,⟨(R u96 Z790 96),(R u36 Z2028 36),Z2910,Z3906⟩,⟨Z997,(R u44 (R u36 Z2243 36) 44),Z3052,(R Z4048 u126 126)⟩⟩,⟨⟨⟨(R Z191 u100 100),Z4162,(R Z191 u100 100),(R Z191 u100 100)⟩,Z1379,Z2574,Z3336⟩,⟨Z535,(R Z1814 u100 100),Z2806,Z3786⟩,⟨(R u65 Z851 65),Z2086,(R u121 Z2932 121),Z3932⟩,⟨(R (R (R Z1073 u69 69) u86 86) u93 93),Z2330,(R u57 Z3117 57),Z4084⟩⟩,⟨⟨(R u71 Z332 71),Z1553,Z2643,Z3464⟩,⟨(R (R Z598 u92 92) u108 108),(R u101 Z1895 101),Z2841,Z3832⟩,⟨(R u90 Z910 90),Z2168,(R u57 Z2948 57),Z3955⟩,⟨(R u71 Z1161 71),Z2385,Z3231,Z4114⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
