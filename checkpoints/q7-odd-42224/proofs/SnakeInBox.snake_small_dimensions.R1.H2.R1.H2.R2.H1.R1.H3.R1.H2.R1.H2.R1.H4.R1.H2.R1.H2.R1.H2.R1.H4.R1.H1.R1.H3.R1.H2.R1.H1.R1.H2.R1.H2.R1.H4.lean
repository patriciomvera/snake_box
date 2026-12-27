import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s2305422 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 100066027552796) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1053937981860438178) (lf 1744981) (lf 8523800631)) (node (node (lf 14026940557) (lf 116560447045686) (lf 14026940557) (lf 14026940557)) (lf 11437512784544503480342) (lf 9150562459341049888920) (lf 3244301)) (node (node (lf 32437673631771) (lf 126458199326806) (lf 32437673631771) (lf 32437673631771)) (lf 1564735) (lf 123710025113761) (lf 3342663)) (node (lf 15100813465) (lf 99135754527527676485877768) (lf 1117020816129425576) (lf 3219847))) (node (node (node (lf 581639) (lf 100066832859176) (lf 581639) (lf 581639)) (lf 4228259887) (lf 48934106488855) (lf 8255135803)) (node (node (lf 29139004497941) (lf 126456320278586) (lf 29139004497941) (lf 29139004497941)) (lf 2039961) (lf 53332555767837) (lf 3244315)) (node (node (lf 33537319477269) (lf 138555109113976) (lf 33537319477269) (lf 33537319477269)) (lf 140200551866551) (lf 1603340847951945796) (lf 3391829)) (node (lf 29140078370853) (lf 1925339) (lf 7315693645) (lf 12080021511))) (node (node (node (lf 756688309946753158) (lf 102266124582956) (lf 756688309946753158) (lf 756688309946753158)) (lf 3288702993) (lf 66526963769431) (lf 17114710206)) (node (node (lf 1237015) (lf 117661166649416) (lf 1237015) (lf 1237015)) (lf 1548349) (lf 123709890863261) (lf 3522857)) (node (lf 4228112407) (lf 55531042054213) (lf 131407277777095) (lf 3490145)) (node (lf 56627600613411) (lf 14027432077) (lf 1067481769849749676) (lf 15033491552))) (node (node (node (lf 1302673) (lf 109963242962996) (lf 1302673) (lf 1302673)) (lf 1482805) (lf 119311441764553) (lf 3252619)) (node (node (lf 963870386419851398) (lf 15436734566) (lf 963870386419851398) (lf 963870386419851398)) (lf 12685107357) (lf 140202833862815) (lf 3473719)) (node (lf 53328528744465) (lf 56630687899719) (lf 7047258153) (lf 3441009)) (node (lf 10920940892388331929608) (lf 1712209) (lf 892977) (lf 102264782405656)))) (node (node (node (node (lf 1409359877) (lf 10469629980) (lf 1409359877) (lf 1409359877)) (lf 90673421238059478307651620) (lf 48933972254741) (lf 2039929)) (node (node (lf 14027202705) (lf 126456051843126) (lf 14027202705) (lf 14027202705)) (lf 16711606453) (lf 104576584825608357357961242) (lf 3260687)) (node (node (lf 10404368998033204142098) (lf 125359358771296) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 69823216705567) (lf 1013431976714764448) (lf 3457353)) (node (lf 2886000675) (lf 128107132035271) (lf 16040960235) (lf 3473789))) (node (node (node (lf 1630343) (lf 11274936360) (lf 1630343) (lf 1630343)) (lf 4228243495) (lf 103367511432038939215052822) (lf 14020088513050138345532)) (node (node (lf 46732801155093) (lf 13422362691) (lf 46732801155093) (lf 46732801155093)) (lf 34638576050203) (lf 105180088500219139439820828) (lf 3178785)) (node (lf 88521223397525) (lf 12819341473) (lf 1603340847750348836) (lf 3539285)) (node (lf 55528894308389) (lf 6241787981) (lf 7315497005) (lf 12482723847))) (node (node (node (lf 24740957888517) (lf 13892943916) (lf 24740957888517) (lf 24740957888517)) (lf 11879686313) (lf 66526426882073) (lf 1040509)) (node (node (lf 30238650343447) (lf 136352864600136) (lf 30238650343447) (lf 30238650343447)) (lf 33539064438813) (lf 139103053717661) (lf 3440941)) (node (lf 10805829783) (lf 55530505150469) (lf 7047274597) (lf 3391845)) (node (lf 56628540137507) (lf 15906611405) (lf 8523735143) (lf 15436144742))) (node (node (node (lf 1433759) (lf 117659824472116) (lf 1433759) (lf 1433759)) (lf 1387137825643986964) (lf 123709622509721) (lf 3350935)) (node (node (lf 10330573015638421454868) (lf 16913129596) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 139100906021037) (lf 8265145767599913156766) (lf 3391803)) (node (lf 123705863954589) (lf 127008023060679) (lf 8121032777) (lf 3359091)) (node (lf 8560081976655523119240) (lf 123709085556937) (lf 974931) (lf 13892780056)))) (node (node (node (node (lf 2483200005) (lf 123155772080156) (lf 2483200005) (lf 2483200005)) (lf 130303739125901) (lf 12544200349672429617172) (lf 8523849851)) (node (node (lf 1220629) (lf 12482797626) (lf 1220629) (lf 1220629)) (lf 16711606441) (lf 122060556427418) (lf 3358995)) (node (node (lf 102265185861787) (lf 139653010145376) (lf 102265185861787) (lf 102265185861787)) (lf 12819325111) (lf 1892581) (lf 3195211)) (node (lf 11476983971) (lf 7969930299079227113608) (lf 16040943787) (lf 10200743943))) (node (node (node (lf 22541666230281) (lf 123156577386536) (lf 22541666230281) (lf 22541666230281)) (lf 16040452267) (lf 118761685827734) (lf 16980345020)) (node (node (lf 46732801122309) (lf 15301640259) (lf 46732801122309) (lf 46732801122309)) (lf 94905178124558541550600218) (lf 123709890977949) (lf 3211559)) (node (lf 8117414157133615939732) (lf 1548449) (lf 1062977070777794724) (lf 3490135)) (node (lf 55528357404677) (lf 5167947789) (lf 139104127639781) (lf 13422878792))) (node (node (node (lf 95118293082253) (lf 125355869110316) (lf 95118293082253) (lf 95118293082253)) (lf 3691421747) (lf 66526426865737) (lf 1024121)) (node (node (lf 47832446984211) (lf 14228774996) (lf 47832446984211) (lf 47832446984211)) (lf 68723570810925) (lf 1826911) (lf 3391797)) (node (lf 12819095703) (lf 117111747322053) (lf 8121032807) (lf 3539301)) (node (lf 127004935774371) (lf 663631) (lf 140203773485231) (lf 16912539772))) (node (node (node (lf 2214731789) (lf 136351522422836) (lf 2214731789) (lf 2214731789)) (lf 103366241058964) (lf 136904298930389) (lf 3514795)) (node (node (lf 88520954929301) (lf 123159530176596) (lf 88520954929301) (lf 88520954929301)) (lf 16980091061) (lf 6510338141) (lf 3277119)) (node (lf 88521223381137) (lf 1646665) (lf 136904835916005) (lf 3375481)) (node (lf 58827831877675) (lf 1008921229322191048) (lf 679987) (lf 125354526933016)))) (node (node (node (node (lf 1105927) (lf 138548935098396) (lf 1105927) (lf 1105927)) (lf 8707709976289488486540) (lf 120960776315028) (lf 8523833451)) (node (node (lf 29139004465171) (lf 116560715481146) (lf 29139004465171) (lf 29139004465171)) (lf 2039989) (lf 51133398294557) (lf 3424537)) (node (node (lf 18143888236565) (lf 139653278580836) (lf 18143888236565) (lf 18143888236565)) (lf 17114325175) (lf 1892515) (lf 3342667)) (node (lf 55528088969251) (lf 8560262142083443753096) (lf 8389501035) (lf 11274616839))) (node (node (node (lf 79791760533807327459983364) (lf 138549740404776) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 26941189365801) (lf 53332287348821) (lf 8523735103)) (node (node (lf 117110136348821) (lf 17046683715) (lf 117110136348821) (lf 117110136348821)) (lf 104466222637226) (lf 123709890928845) (lf 3408169)) (node (lf 2214846487) (lf 680003) (lf 13208400238713586106406) (lf 3211615)) (node (lf 125905692565667) (lf 100344827939109294114897932) (lf 139104127590573) (lf 14228185172))) (node (node (node (lf 112161729937549) (lf 139649520484396) (lf 112161729937549) (lf 112161729937549)) (lf 3959873587) (lf 53332287234073) (lf 3162371)) (node (node (lf 819742003801809030) (lf 15034081376) (lf 819742003801809030) (lf 819742003801809030)) (lf 11658900734477227950108) (lf 123710025195735) (lf 3522869)) (node (lf 18144022470681) (lf 116561924391109) (lf 66527500754985) (lf 3506535)) (node (lf 26940786663433) (lf 1712335) (lf 7449976881) (lf 92369177608216))) (node (node (node (lf 3288604689) (lf 12214362166) (lf 3288604689) (lf 3288604689)) (lf 11437260579116744491030) (lf 136903762026649) (lf 3178761)) (node (node (lf 14563877013) (lf 138552693194836) (lf 14563877013) (lf 14563877013)) (lf 139100905971885) (lf 106389051217826615441096736) (lf 3342661)) (node (lf 123705863938193) (lf 57729259986953) (lf 136904835899593) (lf 3473785)) (node (lf 102816082665643) (lf 6107603027) (lf 8121147479) (lf 139648178307096))))) (node (node (node (node (node (lf 1335431) (lf 102265050841116) (lf 1335431) (lf 1335431)) (lf 1053944579064422562) (lf 51132995625029) (lf 7986798679)) (node (node (lf 10805715081) (lf 117659958689846) (lf 10805715081) (lf 10805715081)) (lf 12819292311) (lf 1794139) (lf 3162383)) (node (node (lf 32437539397651) (lf 136353804124246) (lf 32437539397651) (lf 32437539397651)) (lf 34638576148527) (lf 123709890961617) (lf 3375433)) (node (lf 15100813457) (lf 99135754527527676485861384) (lf 1049465172316979368) (lf 3391869))) (node (node (node (lf 1122439) (lf 102265856147496) (lf 1122439) (lf 1122439)) (lf 7449485359) (lf 103367511432038939215151174) (lf 2072701)) (node (node (lf 46731190542357) (lf 136351925076026) (lf 46731190542357) (lf 46731190542357)) (lf 16711491737) (lf 68725718556749) (lf 3277083)) (node (node (lf 51129505521677) (lf 139654620758136) (lf 51129505521677) (lf 51129505521677)) (lf 140200551866543) (lf 1603340847951945764) (lf 3424597)) (node (lf 24741763391493) (lf 128657491869900) (lf 7315693613) (lf 12080701492))) (node (node (node (lf 900812294652502150) (lf 11543273516) (lf 900812294652502150) (lf 900812294652502150)) (lf 3288670225) (lf 53332287348761) (lf 17114579134)) (node (node (lf 17044108140563) (lf 123158724870216) (lf 17044108140563) (lf 17044108140563)) (lf 33539064504365) (lf 139103322218653) (lf 3195179)) (node (lf 6375596055) (lf 46734143692805) (lf 128108608413863) (lf 3514795)) (node (lf 30239724216359) (lf 14832738501) (lf 1957999) (lf 15301640199))) (node (node (node (lf 1433745) (lf 12080242740) (lf 1433745) (lf 1433745)) (lf 33538661720085) (lf 136903762043093) (lf 3285391)) (node (node (lf 1253401) (lf 16643981391) (lf 1253401) (lf 1253401)) (lf 16980091067) (lf 140202699612375) (lf 3506487)) (node (lf 10625756950164884652048) (lf 98530627489893313900199942) (lf 66527500738633) (lf 3457393)) (node (lf 10920940892388331913224) (lf 6510223433) (lf 663601) (lf 10201096216)))) (node (node (node (node (lf 2483101701) (lf 13892812828) (lf 2483101701) (lf 2483101701)) (lf 90673421238057828838834188) (lf 12544200349672429731908) (lf 1693419988264484952)) (node (node (lf 7674638256168252833928) (lf 136351656640566) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1499305) (lf 14967087323) (lf 3293455)) (node (node (lf 102815008792731) (lf 126458870415456) (lf 102815008792731) (lf 102815008792731)) (lf 69823216672815) (lf 1013431976714698912) (lf 3490121)) (node (lf 10699336765825203077155) (lf 128107668906183) (lf 1941739) (lf 3359103))) (node (node (node (lf 1122313) (lf 13892911144) (lf 1122313) (lf 1122313)) (lf 7449600047) (lf 122060287959238) (lf 139104127525053)) (node (node (lf 29139004465157) (lf 14227767363) (lf 29139004465157) (lf 29139004465157)) (lf 94902964506261946789871642) (lf 105181121531399715726917660) (lf 3277089)) (node (lf 103914654638229) (lf 1564849) (lf 13134568226422339960868) (lf 3359063)) (node (lf 55528088969221) (lf 7315529805) (lf 68726792429645) (lf 12483354682))) (node (node (node (lf 42333143932933) (lf 116559775957036) (lf 42333143932933) (lf 42333143932933)) (lf 11879686289) (lf 53332287332425) (lf 1040505)) (node (node (lf 47830836387863) (lf 138551887888456) (lf 47830836387863) (lf 47830836387863)) (lf 68723570860077) (lf 139103053652125) (lf 3457325)) (node (lf 10671579287) (lf 55531042021381) (lf 66527500755045) (lf 3424613)) (node (lf 56628540203047) (lf 14832738445) (lf 7449927727) (lf 16643981319))) (node (node (node (lf 927837191354318982) (lf 123157382692916) (lf 927837191354318982) (lf 927837191354318982)) (lf 11363464594523139899412) (lf 136903762043081) (lf 3416479)) (node (node (lf 10330573011789929414664) (lf 17046683727) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 139100906021021) (lf 9371954918371161129118) (lf 3440955)) (node (lf 10805829785) (lf 963883583378350214) (lf 8121032745) (lf 3391859)) (node (lf 1400875) (lf 114912724066449) (lf 974899) (lf 116558433779736)))) (node (node (node (node (lf 4630683653) (lf 125354795368476) (lf 4630683653) (lf 4630683653)) (lf 6936768500368374268044) (lf 121510330671253) (lf 8389615723)) (node (node (lf 15944596496403) (lf 109963645616186) (lf 15944596496403) (lf 15944596496403)) (lf 16711606425) (lf 1810525) (lf 3490067)) (node (node (lf 119857371906203) (lf 126459138850916) (lf 119857371906203) (lf 119857371906203)) (lf 12819325103) (lf 1925349) (lf 3244363)) (node (lf 1351717) (lf 8560226109437932765320) (lf 1925291) (lf 10201653272))) (node (node (node (lf 40133852274697) (lf 125355600674856) (lf 40133852274697) (lf 40133852274697)) (lf 16040583343) (lf 999917878962077846) (lf 139104060407996)) (node (node (lf 99516339658901) (lf 15435874371) (lf 99516339658901) (lf 99516339658901)) (lf 94905178115550791936065562) (lf 139103053766869) (lf 3227943)) (node (lf 8117414157133615939724) (lf 104466222547104) (lf 1892455) (lf 3539287)) (node (lf 55528894275589) (lf 7315628109) (lf 130307900350637) (lf 1105999))) (node (node (node (lf 112710479126669) (lf 126455380754476) (lf 112710479126669) (lf 112710479126669)) (lf 3959857203) (lf 48933972287513) (lf 8389599329)) (node (node (lf 47832447049751) (lf 14362001487) (lf 47832447049751) (lf 47832447049751)) (lf 68723570810909) (lf 53332690001951) (lf 3424565)) (node (lf 14966579351) (lf 125907840344261) (lf 7047274569) (lf 3359079)) (node (lf 6715398561535624495238) (lf 647239) (lf 140203773452463) (lf 17046683655))) (node (node (node (lf 2214731785) (lf 138550545711156) (lf 2214731785) (lf 2214731785)) (lf 1499191) (lf 123709622493337) (lf 3522821)) (node (node (lf 10268893333) (lf 125358553464916) (lf 10268893333) (lf 10268893333)) (lf 12684992669) (lf 53332690051105) (lf 3547567)) (node (lf 10805813401) (lf 44535120453701) (lf 136904835915977) (lf 3408249)) (node (lf 10994736874783114616866) (lf 941365585509941392) (lf 1666398940255895602) (lf 126454038577176)))) (node (node (node (node (lf 73735) (lf 139648446742556) (lf 73735) (lf 73735)) (lf 8707709974640019669132) (lf 118761551593620) (lf 8523833435)) (node (node (lf 46731190509587) (lf 117660227125306) (lf 46731190509587) (lf 46731190509587)) (lf 16711590057) (lf 68725718605853) (lf 3473689)) (node (node (lf 15944730714125) (lf 136354877866086) (lf 15944730714125) (lf 15944730714125)) (lf 17114325167) (lf 1925283) (lf 3539277)) (node (lf 29140078338083) (lf 12175328519692063703106) (lf 68726792478821) (lf 11275395112))) (node (node (node (lf 79791760605864921497911300) (lf 139649252048936) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 3288719401) (lf 48934106603593) (lf 69826438225983)) (node (node (lf 98966516727957) (lf 13422420040) (lf 98966516727957) (lf 98966516727957)) (lf 104466222637210) (lf 139103322218709) (lf 3424553)) (node (lf 4228128799) (lf 1613893) (lf 108203214782563847118569510) (lf 3277151)) (node (lf 1026919682362613922) (lf 14027432133) (lf 130307497500845) (lf 14362001415))) (node (node (node (lf 385041) (lf 100067638165556) (lf 385041) (lf 385041)) (lf 3691405347) (lf 66526963769369) (lf 3187075)) (node (node (lf 963857191877664902) (lf 15301640271) (lf 963857191877664902) (lf 963857191877664902)) (lf 11658900734477227884572) (lf 140202833862875) (lf 3359031)) (node (lf 53328528793625) (lf 125358017413317) (lf 57731273269289) (lf 3539303)) (node (lf 57727649128487) (lf 1695943) (lf 909361) (lf 94568200896536))) (node (node (node (lf 82209907429036952849055752) (lf 109963377180726) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 11437512784544503578662) (lf 136904298930377) (lf 3211529)) (node (node (lf 14563877001) (lf 139652204838996) (lf 14563877001) (lf 14563877001)) (lf 139100905971869) (lf 123710025212121) (lf 3211591)) (node (lf 15100813469) (lf 48933166948361) (lf 136904835899561) (lf 3506553)) (node (lf 102815948431523) (lf 5704933395) (lf 8121147447) (lf 92369446043676))))) (node (node (node (node (node (lf 1327238) (lf 10469531676) (lf 1327238) (lf 1327238)) (lf 1417261) (lf 46734814781461) (lf 7986798647)) (node (node (lf 14026940553) (lf 123157516910646) (lf 14026940553) (lf 14026940553)) (lf 104465886920854) (lf 6376104027) (lf 3211535)) (node (node (lf 50031738724379) (lf 138552827412566) (lf 50031738724379) (lf 50031738724379)) (lf 34638576148511) (lf 123709890896033) (lf 3408201)) (node (lf 8264866511433774596240) (lf 114912455614661) (lf 1925227) (lf 3416479))) (node (node (node (lf 1237127) (lf 11274838056) (lf 1237127) (lf 1237127)) (lf 3154468903) (lf 103367511432038939215151126) (lf 8389615677)) (node (node (lf 29138736029701) (lf 138550948364346) (lf 29138736029701) (lf 29138736029701)) (lf 1116992775226982552) (lf 68725718556701) (lf 3490077)) (node (node (lf 85837127663781805736280084) (lf 139654889193596) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 140200551866527) (lf 13134568226422339960868) (lf 3473749)) (node (lf 55528357437477) (lf 1679437) (lf 8389501005) (lf 12214255623))) (node (node (node (lf 1155085) (lf 109962706092076) (lf 1155085) (lf 1155085)) (lf 11879702701) (lf 66526426882121) (lf 140203706269886)) (node (node (lf 30238247673875) (lf 125357748158536) (lf 30238247673875) (lf 30238247673875)) (lf 33539064504349) (lf 139103053717709) (lf 3244331)) (node (lf 6375858207) (lf 55530236715013) (lf 1071984270166769830) (lf 3539297)) (node (lf 56628003282983) (lf 15906480325) (lf 7449960551) (lf 15301927012))) (node (node (node (lf 1302663) (lf 13893009460) (lf 1302663) (lf 1302663)) (lf 1387141674136125476) (lf 123709622509769) (lf 3293443)) (node (node (lf 13745439023113) (lf 16644694136) (lf 13745439023113) (lf 13745439023113)) (lf 139100906021045) (lf 140202699612319) (lf 3522871)) (node (lf 10625756950164884619280) (lf 98531217785703672605851654) (lf 66527500738601) (lf 3482023)) (node (lf 11342749833) (lf 5436416017) (lf 13577299093589848621104) (lf 109961363914776)))) (node (node (node (node (lf 4630585349) (lf 116558702215196) (lf 4630585349) (lf 4630585349)) (lf 90673421238059478307602444) (lf 12544200349672429731860) (lf 16712016089)) (node (node (lf 1543675923) (lf 138550679928886) (lf 1543675923) (lf 1543675923)) (lf 1499289) (lf 14832853147) (lf 3326223)) (node (node (lf 120407194837147) (lf 136354475212896) (lf 120407194837147) (lf 120407194837147)) (lf 69823216672799) (lf 1013431976446263456) (lf 3539273)) (node (lf 11476967587) (lf 114912455598217) (lf 15906726059) (lf 3383707))) (node (node (node (lf 22541666164741) (lf 116559507521576) (lf 22541666164741) (lf 22541666164741)) (lf 16040468655) (lf 999917878962077846) (lf 16980476124)) (node (node (lf 46731190509573) (lf 14362001475) (lf 46731190509573) (lf 46731190509573)) (lf 94905178124558541550665770) (lf 123709890978005) (lf 3359011)) (node (lf 121506572181645) (lf 1564833) (lf 15906676933) (lf 3408215)) (node (lf 29140078338053) (lf 6241755205) (lf 68726792429613) (lf 1105987))) (node (node (node (lf 42334217805837) (lf 117659287601196) (lf 42334217805837) (lf 42334217805837)) (lf 11879653521) (lf 66526963769429) (lf 8523817057)) (node (node (lf 47832447000599) (lf 139651399532616) (lf 47832447000599) (lf 47832447000599)) (lf 68723570860061) (lf 8265136760400524181660) (lf 3522861)) (node (lf 12819095707) (lf 97926090784102505085681668) (lf 57731273498697) (lf 3457381)) (node (lf 88859811084653856798556166) (lf 15906480269) (lf 110621361574202983892762670) (lf 16644104312))) (node (node (node (lf 1187857) (lf 125356405981236) (lf 1187857) (lf 1187857)) (lf 1387141674136010772) (lf 119311441666201) (lf 3449251)) (node (node (lf 10330573015638421454856) (lf 17047347326) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 12685058221) (lf 9371950412022486253726) (lf 3244349)) (node (lf 123705863954585) (lf 1035941177416278150) (lf 7047028777) (lf 3539315)) (node (lf 32438747504683) (lf 123709085556881) (lf 1007699) (lf 117657945423896)))) (node (node (node (node (lf 4630814725) (lf 126454307012636) (lf 4630814725) (lf 4630814725)) (lf 8707709976289488486564) (lf 120960776315076) (lf 8389615707)) (node (node (lf 29138736029715) (lf 12482895930) (lf 29138736029715) (lf 29138736029715)) (lf 1482921) (lf 53332555817045) (lf 3375385)) (node (node (lf 119859250970779) (lf 136354743648356) (lf 119859250970779) (lf 119859250970779)) (lf 12819325087) (lf 1876131) (lf 3260747)) (node (lf 24741763391523) (lf 8560262138234951729288) (lf 1941613) (lf 10469212167))) (node (node (node (lf 40134926082057) (lf 126455112319016) (lf 40134926082057) (lf 40134926082057)) (lf 8781505959783715651750) (lf 122060220711062) (lf 139104060407996)) (node (node (lf 117108525703317) (lf 16643981379) (lf 117108525703317) (lf 117108525703317)) (lf 105016045559963) (lf 121510733455517) (lf 3309863)) (node (lf 8117414157133615890572) (lf 565315) (lf 13208400242012188368966) (lf 3359067)) (node (lf 95119098552483) (lf 6241755149) (lf 139104127639725) (lf 1695879))) (node (node (node (lf 112711552966797) (lf 136350985551916) (lf 112711552966797) (lf 112711552966797)) (lf 3557187619) (lf 66526426865689) (lf 1024097)) (node (node (lf 118209782161559) (lf 14362992726) (lf 118209782161559) (lf 118209782161559)) (lf 68723570745373) (lf 105784551419033653416149022) (lf 3473717)) (node (lf 8191210140627843104918) (lf 125908377215173) (lf 7047274537) (lf 3408231)) (node (lf 1384489) (lf 778319) (lf 1076488969238724782) (lf 17046757502))) (node (node (node (lf 3288473609) (lf 139650057355316) (lf 3288473609) (lf 3288473609)) (lf 34638307581975) (lf 136903762026697) (lf 3547567)) (node (node (lf 88520954912905) (lf 126458065109076) (lf 88520954912905) (lf 88520954912905)) (lf 16980091053) (lf 53332689952801) (lf 3178821)) (node (lf 123705863938201) (lf 40136939708425) (lf 136904835915945) (lf 3424633)) (node (lf 10994736881380318601250) (lf 1008921229322190992) (lf 8523817079) (lf 136349643374616)))) (node (node (node (node (lf 188423) (lf 94569274638376) (lf 188423) (lf 188423)) (lf 8707709976289488437388) (lf 120960574849172) (lf 8523833403)) (node (node (lf 46732801122323) (lf 123157785346106) (lf 46732801122323) (lf 46732801122323)) (lf 1384601) (lf 53332555767885) (lf 3490073)) (node (node (lf 51129237069845) (lf 138553901154406) (lf 51129237069845) (lf 51129237069845)) (lf 17114325151) (lf 1876069) (lf 3244369)) (node (lf 55528357404707) (lf 1794253) (lf 59930565189677) (lf 11543085063))) (node (node (node (lf 110511187435657) (lf 98967589650476) (lf 110511187435657) (lf 110511187435657)) (lf 26941055115281) (lf 66526426882133) (lf 115457101795695841518534718)) (node (node (lf 116558702772373) (lf 13893173320) (lf 116558702772373) (lf 116558702772373)) (lf 855787295844155546) (lf 123709890928797) (lf 3457321)) (node (lf 6375612447) (lf 46734412161093) (lf 13208400242012120989734) (lf 3318163)) (node (lf 1368103) (lf 14832771277) (lf 139104127393965) (lf 14362402902))) (node (node (node (lf 9961593105864873607174) (lf 102266661453876) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 3691405331) (lf 66526426767385) (lf 3195139)) (node (node (lf 963870386017198214) (lf 15302516836) (lf 963870386017198214) (lf 963870386017198214)) (lf 12685107381) (lf 140202833862871) (lf 3408183)) (node (lf 18143888220177) (lf 125358554316997) (lf 8121032805) (lf 3211631)) (node (lf 10920940892388331929636) (lf 1827023) (lf 893033) (lf 98966247473176))) (node (node (node (lf 10805715085) (lf 12214460470) (lf 10805715085) (lf 10805715085)) (lf 11437512784544503578646) (lf 123709622395033) (lf 3227913)) (node (node (lf 7969714099905612644488) (lf 123159664394326) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 139100905906333) (lf 123710025212113) (lf 3227975)) (node (lf 10805780625) (lf 99135754527527676485877828) (lf 128108474212521) (lf 3539321)) (node (lf 129204227498147) (lf 6107619411) (lf 8523800679) (lf 94568469331996))))) (node (node (node (node (node (lf 872488965) (lf 109961632350236) (lf 872488965) (lf 872488965)) (lf 90671650296583557193433100) (lf 51133264076869) (lf 7986667575)) (node (node (lf 14027071633) (lf 125356540198966) (lf 14027071633) (lf 14027071633)) (lf 1499317) (lf 6376087635) (lf 3244303)) (node (node (lf 50029859659795) (lf 139652339056726) (lf 50029859659795) (lf 50029859659795)) (lf 69823216705591) (lf 1013431976714764496) (lf 3424585)) (node (lf 2617548835) (lf 128106595147973) (lf 7315742763) (lf 3441021))) (node (node (node (lf 1368199) (lf 109962437656616) (lf 1368199) (lf 1368199)) (lf 4228243499) (lf 103367511405016791359471638) (lf 8389369917)) (node (node (lf 46730922074117) (lf 139650460008506) (lf 46730922074117) (lf 46730922074117)) (lf 1531963) (lf 68725718491165) (lf 3440927)) (node (lf 85837127663781805736230924) (lf 1564861) (lf 1603338648727093284) (lf 3490133)) (node (lf 29139809902597) (lf 5436448837) (lf 8389500973) (lf 12214919222))) (node (node (node (lf 24740957921293) (lf 11543371820) (lf 24740957921293) (lf 24740957921293)) (lf 11879702697) (lf 48934106505241) (lf 8523849849)) (node (node (lf 47830433718291) (lf 126457259802696) (lf 47830433718291) (lf 47830433718291)) (lf 68723570860085) (lf 121510330736797) (lf 3309867)) (node (lf 86441664369572614550798358) (lf 55531042086981) (lf 1908841) (lf 3375461)) (node (lf 56628540153895) (lf 13758931085) (lf 7449960495) (lf 15435874311))) (node (node (node (lf 1433735) (lf 116560312827956) (lf 1433735) (lf 1433735)) (lf 1387141674136125460) (lf 136904298930391) (lf 3326211)) (node (node (lf 10330320810210796666888) (lf 16912449615) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 103916399599773) (lf 140202699579551) (lf 3359035)) (node (lf 10805829789) (lf 98531217821735768159698950) (lf 57731139051561) (lf 3539313)) (node (lf 15637749897) (lf 101553310987325458780586000) (lf 1007735) (lf 10201194520)))) (node (node (node (node (lf 4630618117) (lf 117658213859356) (lf 4630618117) (lf 4630618117)) (lf 130304007577771) (lf 12544182333624451366932) (lf 16712007896)) (node (node (lf 82814444134824463330082835) (lf 139650191573046) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 2039991) (lf 14967070875) (lf 3440913)) (node (node (lf 120409073885339) (lf 138553498501216) (lf 120409073885339) (lf 120409073885339)) (lf 11732696719070832476190) (lf 1013430876934635680) (lf 3162443)) (node (lf 1351843) (lf 8560262142083443769540) (lf 1958123) (lf 3441023))) (node (node (node (lf 40133852209157) (lf 117659019165736) (lf 40133852209157) (lf 40133852209157)) (lf 11745452199) (lf 122060287959190) (lf 16980476092)) (node (node (lf 46732801187861) (lf 15033172035) (lf 46732801187861) (lf 46732801187861)) (lf 94905178124558541550665754) (lf 139103322218715) (lf 3457315)) (node (lf 6936696433977169445004) (lf 1548465) (lf 130307766132933) (lf 3473751)) (node (lf 55528894341157) (lf 7315497029) (lf 59930162339885) (lf 13422362631))) (node (node (node (lf 9887797112474236461060) (lf 123156845821996) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 797232803100295312) (lf 53332287332377) (lf 1040481)) (node (node (lf 30238650327059) (lf 14227767375) (lf 30238650327059) (lf 30238650327059)) (lf 33538661785629) (lf 9298154428528259072156) (lf 3375413)) (node (lf 14966579355) (lf 97926681079912863791333380) (lf 57731273498665) (lf 3506533)) (node (lf 88859811120685952352403462) (lf 8707854109071898083468) (lf 140203773485287) (lf 16912449543))) (node (node (node (lf 1140957193) (lf 126455917625396) (lf 1140957193) (lf 1140957193)) (lf 12148056213) (lf 123709622493385) (lf 3482023)) (node (node (lf 10330573015638421438472) (lf 117661971955796) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 12685058205) (lf 1843297) (lf 3309885)) (node (lf 15100813471) (lf 1035945575865442438) (lf 66527500509225) (lf 3252619)) (node (lf 32438613270563) (lf 123709085524113) (lf 1007667) (lf 123155503644696)))) (node (node (node (node (lf 78582687194285503361908741) (lf 136349911810076) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 8707655931444491223180) (lf 990910679573102740) (lf 8389615675)) (node (node (lf 46730922074131) (lf 13893058618) (lf 46730922074131) (lf 46730922074131)) (lf 1482905) (lf 68725718605909) (lf 3408153)) (node (node (lf 1286173) (lf 138553766936676) (lf 1286173) (lf 1286173)) (lf 17114325179) (lf 1925351) (lf 3293515)) (node (lf 29139809902627) (lf 8560262142083443769480) (lf 7315742821) (lf 10470088732))) (node (node (node (lf 79790579942186610048679940) (lf 136350717116456) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 1450033) (lf 1777753) (lf 2089087)) (node (node (lf 117110136316053) (lf 16912449603) (lf 117110136316053) (lf 117110136316053)) (lf 855787295844155546) (lf 139103053766813) (lf 3375401)) (node (lf 1302559) (lf 581699) (lf 13208400242012188368934) (lf 3277149)) (node (lf 99517413499043) (lf 7315496973) (lf 139104127590605) (lf 14227767303))) (node (node (node (lf 112160656195725) (lf 138550008840236) (lf 112160656195725) (lf 112160656195725)) (lf 3557187603) (lf 66526963769417) (lf 991329)) (node (node (lf 118209782210711) (lf 15033172047) (lf 118209782210711) (lf 118209782210711)) (lf 11658617006051033448476) (lf 105785658228184424664121374) (lf 3506485)) (node (lf 1318945) (lf 125908377247941) (lf 66527500755017) (lf 3457383)) (node (lf 22542605918217) (lf 909391) (lf 1144045712696787118) (lf 85772107743256))) (node (node (node (lf 5435957257) (lf 102266795671606) (lf 5435957257) (lf 5435957257)) (lf 65424633159703) (lf 119311307448473) (lf 3383707)) (node (node (lf 10805780629) (lf 136353669906516) (lf 10805780629) (lf 10805780629)) (lf 16980091037) (lf 6510288929) (lf 3227973)) (node (lf 10805813393) (lf 44535120453641) (lf 128108608430249) (lf 3449251)) (node (lf 96218878664867) (lf 5839167571) (lf 8121147495) (lf 138548666662936)))) (node (node (node (node (lf 319495) (lf 98967321215016) (lf 319495) (lf 319495)) (lf 3288719399) (lf 1761367) (lf 8255266875)) (node (node (lf 15944596496389) (lf 125356808634426) (lf 15944596496389) (lf 15944596496389)) (lf 2039977) (lf 68725987057749) (lf 3522841)) (node (node (lf 51131384569883) (lf 139653412798566) (lf 51131384569883) (lf 51131384569883)) (lf 105015911309487) (lf 59930162274341) (lf 3375445)) (node (lf 55528894275619) (lf 1925325) (lf 8389501029) (lf 11543830572))) (node (node (node (lf 110512261177481) (lf 100067101294636) (lf 110512261177481) (lf 110512261177481)) (lf 3288703017) (lf 48934106603545) (lf 17114710238)) (node (node (lf 116560313385109) (lf 116561655005256) (lf 116560313385109) (lf 116560313385109)) (lf 103366643761306) (lf 139103322218701) (lf 3506473)) (node (lf 4228112411) (lf 55530505183301) (lf 15638257863) (lf 3440993)) (node (lf 30239321546787) (lf 15906513101) (lf 1135037413930598604) (lf 15033171975))) (node (node (node (lf 1187975) (lf 12080144436) (lf 1187975) (lf 1187975)) (lf 3959840803) (lf 123709622509781) (lf 3227907)) (node (node (lf 7896026205551489900678) (lf 15435874383) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 12685107373) (lf 123710025162911) (lf 3424567)) (node (lf 53328528777241) (lf 1630279) (lf 7047258185) (lf 3285391)) (node (lf 10920940888539839889416) (lf 1958095) (lf 893009) (lf 100065759117336))) (node (node (node (lf 11879456909) (lf 13893025846) (lf 11879456909) (lf 11879456909)) (lf 11437512780695877238806) (lf 136904298930329) (lf 3178765)) (node (node (lf 1269787) (lf 125358687682646) (lf 1269787) (lf 1269787)) (lf 9298010295745849426076) (lf 123710025212065) (lf 3260743)) (node (lf 123705863905425) (lf 99135754527523827993837576) (lf 136904835670185) (lf 3187075)) (node (lf 129205167038635) (lf 5839151123) (lf 8523800663) (lf 98966515908636))))))
set_option maxRecDepth 524288 in
private def p2305422 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2b1e48c8511123d2b161628266958712cc2484ac1815203ba55fc5ef0c521d363a68522957b127c2064abb8bda103255cc25114a92ade06480c512a12ad60d489e892bf0b1c4af4ab386821482558c26913b717c420646bd93b61af251cc62914721032557c0cd0c0e09f2545c315056f042c15b478984960914035474d8f121d3234fc45915151a663bb86988ceb19d434f46858d0a0172556c6d101dd2aae4a5826a94bf297c3054aa992d2099a553c24f0665053e0a78114954b15cc30749f593ea1af2337c66f0d792a8e2de8a7894cb168c335c66b14c92a8649c8522953f17e41fb860b1366103235dc7770d752a760518a8a8e931d2433587730c1617a429389df081d2a6e2fd888e8e271c4c1cd47498e92149a4bdc97b0e412a664ea86b889e713cc0744a978a8e148a54ac3410abe14aa549c5a30a452a462258a90938f0d044e34a9186821042545c15f15152a3e2bc860e951b114c545c03501dd2a2617a8632950f17dc48f4a858152103a541c5f708a22a062ab860a94ff0bdc0b98633079a04d253ec47d143129ee0d181e28e2b1cdc331c39b0cc61c5253cc055043929de0e1830304f51a763a1869c94eb19bc3a6852294e70b0c538c25312e129be2b683e3070129b630281c704f529ae2fd84570c1529a62a3852094cf007400f827e94cb1d242914a638a9e071c0ee4a61838e156c0ef4a5f926e099252ec4b30839296e054826c8e571e343954a5986220aea52ac2d104c91bc6344875f0de106e60dc800494271364215444188821e5c509879714a714640024a4f9026144440a4a13902a152c4aa88128883284c52784410e1f192c40d44418c1610dc387880f0882112421e88110fae20345298a550976295e328881894ab06042844a538c161c3c40784411022138426d843d101a111440384490fae10dc40587970ca220640c084bb0a1e18b41f483ef074601ac2c48a5186361902387ca13086e202c3cb84dd0ca2206431f864304660c7403581830a1a14241f784bb0e1d293e325881b0bf217ec4078801149b13744bc40d581aa10ba387c80d08a2201a32dc65b0e1e0e6a525c6010b9215544994a4987ee1092523c37f00ee0df2522c0a908a6099c521c5f1081d290630e82ac947f149c51ec94b04c928ee43881a9122928e63c387238eee1c8a51bc601060e09f251ac1fb05710c7e0fc831e9467124c20e4a318b2a18d2517c36908691c46388839a863f0c7c15c46a58b2a18b2338c6710d4905560858154945b21dc161883e945725fc1354a2989ba190a513c1fb057d289621887bc93c30c4c4f04a23899228861758630943f0c8c15c4207840e08342c381f4943b130c3184a1b85f618c250cc3e90a1d285e2648a1585ee18c2509c657102128463278922941f0c6c18e806a941b25dc2074a0b89921062504c51b0745281e2938a058e9a19bc36a826c94070bd43184a01836e09c24ffc595092618b24fec3c5078618b24fdc4750c1d27e623d860e93ef16e431646ff8ebe1bfa4fac66f0ef127ce1b4843093e31de44a489e693df192c3fc49ed8ca21fda3c4c7650f1127ae4bf826893d3094413449e78a96149a4f2c3190c81278e134894b0a4d278618a806a93bf1d343b2872493bb195449049db8cde1b524ecc6570f811b2e3b286ca927324e43a449d7848e01aa4eac7850e91274e18b82ba93a30b5416488a4939f0c5c32149cd872e0e541dd835c939716e44e149c9830203f24e3c3f7081d271626e842e93870bd431749bf85a6129431446d3937e1b4a4e0c7cd000926fe3bb86c8937b1e8c00249bb892610524dcc5b90c5d26de3cf80048d871e0436149b5881e26ce4a18772936316e431a49af852e207a4d6c29d054220da4d5c7b911a201aa3a5c7770e9526a63d58004934f0bc431849a58302143a4d1c909123223fc26e863e930f16c44c349a18ae2183a4ccc0c1133209fa4cfc27f12ae1ada4cec14f0225266e1e1835a933303a436dc6db0f1a1a524cbc05d07361a143c08710932b11c44c9c4bd083126462648630931f0c042688642931b12ec20c47418e861d02372c6750dc91e2e3c6878a8eeb1ddc3ba498b92b21dc24c4c14b01b11e3e3c786df8eee1b7a4c3c5b7074526162ca862e93071124460498184ce25fe33a86d892fb03ac368c6d112f71e1434b49798632190a4bbc7270dad1da63b485f28cf3017401d86830efe19e24bac6050a6d25ce028821c8d1b1c04334c05d0cd21a324b8c1a104c925be168896d835e09924b5c16f030601aa4b4c6d90c1619d43be49678dc219bc3ab853692cb06a4132496384a618a413389618cda1e1a393c6710e4d257e1298266831b087410c818d04051e0e3c2878292bb255c3b8495b8c0a06940e385230a6e1d1c4acc78d0ea5255e3c686da92ab14540024953824e0494024810302022546000805d0cba1e0434246618002197e330865e929f09944a6c52312971b544a4c7650e99251e1288266928b12cc26283a292871e143904941812209c249fc0010736197c3b78712927b12ec316493b85e218ba336c66d0da5199e00086690ccd24e63c287728cef19dc06986db04f924de3b989358f0a1b42499c1c70a6d24c630380cd0886109a497c4b709960e8a2e5c1cb0b9614da496c4250be209f2495c8ef088223c2494c3550829249e2ae85511225) (q (ReplayFast.packedGroup 6 0x71c01a80311773199437e8364842f020410b4bb78c0a071c2a7853889e703341fb844f0d9e1b5c395869d0e4e13ca5dac0a904d21b54337803514c202a413486d70daa1a74353866f089e2e8c01a856d151a077c537815b03862daa279c76d09e610325d9c46b151d2ec60d48baf8ace0d042934bad886e114c307857311252eae48d8ba98a2224525d3caf504d12e965018854974700c40b080ee974300d42b681e2973f144448d4b9d8a32246a0ecc5610a45048e303843f019a048c13f80eb03b208325cdc1ef03152e6601681de824710fc1fb80cd081a048c074408f87f603140474b97847a011c1064b95858218c25c9c3fb08192e4650a87fe971f1b043864b8d88ce183a5c5c0a904cd2e262d18a94970f241448e88cb170b15cc5c1c46b0c1d2e06347869a96ff000436381f296fb00d422c8a6e96f3070c5bc498f955e263c3b64b5f86062d7a5bdc1ed12a12de60df8ab696ef0a644394b758b92168c4ad4b73834a148a5b8c34308212dbe45289a710b908e655b81c3047207825b6c1bf032a077a5b5c3d30d1a0d9a5b4c1a515252d9e2ca852296cb27cc4854b63834a078a5b0c60104f52d7e12c81c303da09ec2f382ac96bb24242b2883096b7052c0704b558ec6112439e4b2584a21dfc1338af5926a1b724c1c7f908ba23323dcc7b913061f923dcc44508ba1fb23dac7b50fde117446147b588b6115c3f2479784aa095c330478d86420ae215bc2df048a092c15b47858b3e20ca15bc9e1056e01aa3c0c7fb0352204a3bfc25104f91dde128827a8edf225c57a476d8c0e2c923b5c7c100091d963e880048ec71e4c00247578f4e00123a1c7b900091cf63de80048e6b1e5c00247318f8a001238dc7d500091c5e3cd80048e231ec4002470b8f6a0e8a384c02900090dbe1ed836e86d70f6c1b5436d87b60db2383c7b500090d9e1e9836686cb0f4c1b2436387a60d8a1b3c33706cd0d9619b836486c70cdc1b1439b8e7a0e6a02ec73d00b9000639e80008d671dbc35946fd8ede1bf2379c7810e2119763c0865c8ce71dfc33940178de6005a360c6f30d811b3637986cc8dd31ddc383468b8f0a1a2a357c7850dd11a0e3a186828d5b1d0c39846a78e861c2a343c7650d0d1a4e3b287628d231d943ab468f8eca1c22244c78d0911062e3c6818a811f1e3404745f38eda17ca345c76b0be5122639a848887731c6c1dc439b8e2e0e6a0c5c6ad03151a1e357818a828f1a9c0a3408f8d22023a341c693011d01ee347807a80bb1a2c02e46738d060172332c68700b9005e33980168003199400049538592254a55bc01d156d2a762258a9c953f10f454f495b8a9e256a33cc01b0cf12c9621f8b54958311545604a7f899629fa2e5c6050b952bce1888af2946f152c29145cd84b228da0e7c01f039d073600f81cc869f0cd41a744d787ae173226ac3d509a90fce1ea84d6869b0cd41a6403b803600ea01cc01b007100de00d803686cf00841b3436580420d921b1c02106c50f9e1e883e68083008c02043d987b20fca1fac3d907e90fc61ec83f081b7009406d40e1804a038206cc02501b1037e01280de8bab0f7c2ea41d3804e074a495cb25125513ae1ee84ea8baf0f7c2eb44ed87ba13b2274c3dd09d1037601280dc8087008c0214ae784622b9a041c02301052626012898896b30fbc0354b5789ba14225aac3f7019a1092344c68900b9197632e800096a703042184b518ef225242954b4f855e1b3c373c78d0dcd2d3626d86428ed315bc30546a18f1a1da232fc1090002197c3504b4b887a11543f647218916190a36cc77d0ee61bcc3c286d90e42276e4ed82669693009401382848ea71e343a9853495d3225c5744b478b1218fa5a2c7d903521fc25a1c5890c812d062b1860a8c8f191c42c4b3f85a60b1c4014b3d862e0ae2202c40508152cee1af84308d531aa402e4b3988a211344614b378a221f22354c6830efe1aa259ac31714512cce2e7864096630f741ec850c95eb1eac57a889a965f172429b443386d210ca3afc8530a222142378c23b04860c3e18786f100b91a263af8688965b144444f4a9b8bea2a6a595c44d08aa1fba594c1a910a10f2e09783cb00b12c9e1288a6c964b113421e88fc964717e42fd888296430c041994b1f85be0c5c1994b1d82ae0cca58dc117099d2bd62328af4963309442fd85650352297a58bca0f00d609141994b1583fe0ae2589c94d04d12c461348b0f8d7a0772202c4050a4d2c361fb840c961714444444b098f920012545c2e115152c1e2a88569118d2c1628889189607122c2154a878bea2a1a580c3c3077a0e3a57ac4dd15ea143257fcabf129d2bf60d781a110652bee128897095f3137421549d7815e1f5a126c24d13ad035623480d495ef0fbc28640d589ba035257ac3ef141e190a579c2e105752bc61fb842695df14444854aed921614444844aeb8bd617a456b4ae98f5601aa573c59104012b9612982c704d505c60288171026919663bf865900011bde3b786f695c7190c180827a95c303340754adf818a03aa33ec76f0cf926ce4d9840a95bb094405080e68107020c07a804095b7119c2174ad992b21ada56bc26712ee103256ac0a115991c6638c839a81cf099c36880e695a706a42b081e295a3153c5318acf9532148a566c0ef0da2099a565c25104fd2b2641d85650ab2) (ReplayFast.packedGroup 6 0x31644ff812294d321042d18a68991b2dbc44c82a10fc20a7c411829910ba0a3c43b8c0b0daa252436b87270152225c3178c8d0c62165444f8493097e12bc62c83a3113616d45348b8c981702a46058ab5191a227a635c23f17412dbe238860f0a8e12ec50188410c462dbc14f882303420a3c43b82a10fc2094431882c105ee25c440186d5014219bc11f8ba11622224c0e38c6a994b11c43074bad8ace0d045d64ca389b6190c650c63f0466175264fc0a91649327635e8ba094d321042a38a690682224c2bf8b731045326e0d7826c993314ac64bc33b082932562da83a2975b2eb4346c0a90d19324e31786310b6a2512648c95712b20cf24b3c555038e17244b3827e928b225c4a24c8f82be03a2646c6310c5e12bc6424c8b8b1218ba644c58f0c81266e4cd8418990f27f41ad4c85912e261a641c44f04a202a455e8c8192ee099a63fc463085531f62f483f707f614e432e86fb06c508be1a085671522277c2954191845e064263dc1b304d1317e005800d18f92ef65578c5f0ed906460c882008bbf177c5bbc29f107129162338af88e4724d44a18a448bbf177c2a387d10e46245c2b88579123a232c1b68b770d3a1a9c39386ad006a114c0518a8d01d6055c0608bbd120a119c2184bbd88a6180c1fb836118b20e04211849317792dde39189170af2232c2b8891d0a8e1b8c35f8b77006a239c45b87cf18f6090c11d828f111a18140e3825104fe298406480c5188b069c62240c78d2e250c33a80a30c06316424c80c698f700d40f081c70bc51c8e051854718f624742b988cb08a60d043914c7d941a09a263dc0a30a8e0a3c4468605038e31ec29b8b7703522f9c55a85d9129931ee3ad897f156a2dda5f3c1a904a22c424ccc26904a2178a391cb770d1b06a45f345df8bbe178e147888c8bbf243c05185470bbe245c2b885790af624744658c7b1071177e051890f02be1284306844f0a8e239c3e7872310722f544658573123a18140e3868d178631642f889051332071c3028431085e0d7c26885390eb21d0427c85df0bc62b440d48b768d1b071c302871f0e52256433a85cb0a7203a460c80cd01921a341b14723889e1f442bf857511960db41f18a910e521c8c33a873f01d213e406080cd09a210b44824c7b8c0a071c01a869f0d2a1a6c4ac866f03c2176c29b4c798292036263bc1c714da14ec63ac6910dc131ce1ad841496b3142428784e116b131c625684db0a1131be016809f01dd2b160508ac498db16745b94bd987fa0ffc49f45c7834a08fc2d18ad084b7096c12e865c87cb0f8c22980350b3e0d042908bd907050d0e2e88640867b18140e385370b86304c13d40c786c2114c01a870d0e661d6c1bf838115e214e429a8343067a0f9406380cb0382171a34cc6990e7d31ae2b988a098d325c40d086d50cde2982633c2f3066508f601a855b0c0a071c5308b6d04fe07840d1823d156d31962d68b7298c7103c4bd80ea98c30d042b38520836f06dc3b54c5f8d5a1b8a62ec7ff05e620f262dc68f0e49316621f8b0c98af138458b4c5590c215cc4374c53889e2af2628c30506061992627c8c306d223f2626c5110a2a2c224b9c24b12e5312e1fd840e827304e40754b21846e2c8253bc25914ed308612c80c9184130be26e8c2e98932754623c34b0356149a622c685032e1972621c25914d9310661d8908987f0fe42054c3d8a2a1c6a61dc5150ed530e60ad80c901d91c5622e88be89531c542544c3785de0bb43fe4c3584ea0aba619c511150d005600a834e9863299c3d24c2f88ca1422616c5c50a6929ee0168a7a985706540df81dc985309ec5bc827c984f137428546fd8dfa0d8c29c43b7876e013a612c02d0356078a611c1e3030e0782610c30504f9307e2d085970a3e1c6433383fb012e103a474c8e90745307646883a2983708f40f14c19806205740774a498bf2292260bc253171530562fd885a98270c043204c1189a218fa185c30d06161a12607c5950b72227c606c1a90a45302e16082f514b606844204c098332148a255c6630955171e32e86610d0a171c3894c0784b21a8243cc03503bd1bbe600825910f1000600086ee8e6f1c64333825f0d410056016801503c5198e20683ad081d12ae33187370955301632e86b089130fe408284990d521222601c339066a103a354c3f9090a10320b1c6a902c5300619c86a097ff2fb429383470de52ff641583a2810b0e54020c38f010a01025fdc5a10e252fe617b87fa97ef245c28a876497eb11ec5474bf38d66073a5f8c6d517df25240d0868297db165c291449587f212542064beb8ac22dca5cec9c10a9e2e725f4c51913812f9e29387510e9e25fc39382690be22a12061c1a114b61b5436586d7172e0834104804d0092030a341c5611525030e054825303de07b40f887130e32198433483fb0206030c3414be5869e1bdc3404be3851e20fa594c1a116512f8600e801b01d52f7e17e863497bb1a4436a4bdb8a9e148a5eac0a309422f5454e4bd993aa1c125ebc7510a4d2f5634b894315212f4e3ad853497a316dc2d88bcf90ca0e8a5e6c5890ba92f2e43f83a2979310945e3c72b0d2929960d28a64978b28c42914bc3889e028c250840c978327542934bbf858218d25dec4d107c2142a5ddc0cd0c0e096436786d712ae1cac34e8aaf04fe109c07583050606))) (q (q (ReplayFast.packedGroup 6 0x228c3b787ab8cae227237ac2c1059e324c42046598cb21bd41a6476f88fa060406388a30aca225c3d5876f05820b3c1698841114a324c44c80af19ee143c28483ef18ae192c4534cf7992622640c080c71146124c54f8cf68edf33a445281810352031c45185650c96229c67c86d512921dbc2914a518ba629423b7c0c7114615942ca85a3127a210444c82f5015e18cc2498a9f0edd33e64fd828d10ed33de325876f114d33d61b48af8940f12ec20c841501220cec5034cf399d22292678c6b30cc9088e111821f0a6d33be0cf866099db06bc52f4ceb835214aa0b3c17702ce01aa1e5c3cb026132862458ca10e4133a6063865111452a86550860a99b724e4305498b931614ea668c9d518c9333e2318418979310fc0668251015225f45c54a69814a025432e40c7818e29a2269c15b09a62f240764ccd8afe183a39cc73907e532de06686750dca03b409d8aae92a3070c0df8950818f031c65b4be783ae03aa590c4bd02f6105428783bb06b5031e06388a5164233446674b21999e2c842a78cda96432c845f380c7114a33b444c8ce90122028420c8803097a3332674cce9051e21dc66780c719d62292676cce9051e21dc6678be7018e22940548ceb99d62ecc44f4ceb956a252c6064ce9851e21dc1288ccf038e18145f380c7114a226c066827f0dba27546068cda9677255c4ac827f0a72030459d4ccf851e21dc5f381c71126156c63a889b018e22946678be7051e21dc449855b038e31d444d85330f560db466ac0e302a531d630280cd088e0d8466a84270be209fc63a853899ab181466a872e99cf118c0a94ce58b36066449f4ce38c0a03341b08af0996f32dc4504ce193aa148266fc097014e1972049c0930cc1337612d827e99b72a3c44f4cd9835e210266bc94d157133563488538955b2ab41364cd38b3e06a45678ad2981b167c6064cd188f63332667c467199b195444e4ccb86821a32664c4930819331e2b081a903b933162c2893e9987084c2c682028b27164c1014c5b98b60e0a660c55306c20e0265fc5490bfa32c265ec549165d32ee048841899730cec2904cb78a3226a265ac54f1265321625d8509082a136431689fd190a0d6a0a9c43102a610aa659c5bd0c69054e0a980d89963172429a4caf8342078a656c36f08d60db2339c6730cff19fc0274cab87ee108a5fdc59717f532a617c862e8ea71d4c3a34ca781421a7a5edc1a917b52dbe2f885e918512cb612880a909e62e2a54bc2c11759281633386f893f709444b24945896618c22bdc475154913d62e08123879218c2063c9fb09ea031c3178123113a193c4538631096625142c484798c7e190418e84e8818f29a444c84f505421f844fd889b08f2151c091889d0f52224444a857b0af215c459688931142200c051815f018e2a322bdc89909ea0a843f089fb1136227c14c885d035202a42bd8985975a31622bdc4f508f21c944a48985152d13d615087e105ee200c178885d01420bd442082c108f2151c27a88230af6227c0d785a3140a148a27ac2a10fc20bdc40182f110ba028427a8b6e8b0714cc2c149fb93f62f9e15087e0975b124c31849fb94d227ec5b7c28f10ed2cb631884b7190a18ba4fdc9fb16430a6442e49fb89ea024405080a9100622642318a0a89eb11e42a38123113a13d44508605038e27ec4498579113e2ad40d48be70d9e1b544ac89490a6e176429149fb8246227423c84f5114209442a38891112a27ec1348267156a0684160889f137221024fdc25108b2071c302803518d21b3c36b86d512ae1a743378a6d174629840f08197034e088455b44f58a8e224444a85710ae6227c4498ab503520f8c01a84590dae1b5434e86a70cde03ac5d1838303be0d145bc44798532217427a88a10c1e0a8414f87e1104611e444d846b08c6224c44c8bad165911e627a88a1053e208c15087e10c1e10dc14c885d051e21dc0668b21113211d4449803513f611e40508a15100527ee0758697126a27ea590c123113a02a427989fb956a2cb227ac4f51706226c53484f505421f8414c885d02460a3c43b89fb113202a40e3860504a2227406684f304fe09a455a86dd0342227c4a1884118b2124c4fb44f5851e21dc14c885d04a22dbc091889d11260a8414f87e11046071c01a84f511362c8444c8c8d88c6183a590c89305421f8414f8823006a0a3c43b81c70246227422c8605053221741288b6f0c461ea444880a918d20314646869d153a03bc401815705ee329c36786d512ae19bc5368b2103c1329e0548b8b04d206840cb81a700020b6a646c035038e094444888950dc61afc53681e114c208840cb81a704862ada634c27f0db603aa27ac4590c0a0d84066827f0dc21b8c347869d0d5a0e0407684f5085111e623c84c90fc202844014b6f96de22842aa8a6896df2cb41478877024622745b788a10c1e0a8414f82990fc2208c42e856711262e1423a889b1132302e05484f315692dbe2a78a69853e208a091cb6f11320a8414f8299051e1f84411885d10ee02a41288c0b0dae1b5434e8949191a0b0417a88410246224c2298035176203ac634889f019a228444d85711719048e0918bf5113d048e14c885d053e208c64682f51082068417b880305822dbc44c82a10fc20a3c43b8c0b0daa252436586d70e4e1a74367895704a202a45348b8d1136) (ReplayFast.packedGroup 6 0x2482263c8f91032131c25a88e891b3132425984c510151c1e1a08a8487b71c1c14f83da91ab2f043b948d1859e251a45ec6670e0120ae0668c9e87b70f6c415487f92a209fa432c4bb134d1fa60e38cbc87b70f6c383c8e5181e192c47643df8352356a1eeccf1039d0f6e1ed829910c90f6e1ef83db0fd22cc46c443db87be0f6c147887f0c9e2364233847b08e2235445e88d11a5e332c470851111b90f6e14783df10fe09441ed83dd085623544b387068da303ac3688ab492cf03344b34d9d85d226e2598c47f16612b560af8ad49b3706841364d99807219f43324d9788be10aa6cac1c704f12d8612c8b609b270b8c3174bbf84da124c5df421f843e077a6c8c45519b52d46228834116a2182a598c1811661363e0d481de8e0f238428c8706811b023413f4d8d84ba031413f4d8b835228f45ed4d898c9e23621efc3df07ba18fc4764d879a3606bc51e4d85828203a26c1c8f301521fc26c0c1c7162135fe32488749afb255c5938649111d35ee48981a910dd31864ea8c60850315840d5834b1abd09e614085eb04f135e667086b89aef25344fd4d75869614a26b9c6d101d135c6311865519f535be1a088ca9adb27545ed4d6b81521fd26b4c651122d359e48a859f124135964918c958c92248215bc399072215cc1b74055800601540fd82b6944f35842af8832831f0944557405580aa07ec173818f042501565138054941316f464a405580aa28226b1cd630ac215544894d639066152441a4d618ac215b44624d5f8b3e14aa091c1230c5d29a66a780eb14d21a125b0c30716c12fe6418883909422fe2513c2e7021e289a6aec2f30266014458b4d5b8f5609a228fc0a918f6147c1344d59815210326abc097172535561dd84169aa7010c0454d518ac62aca4f5c9eb0ef9353e0b08ae5806203b2558c9431561258616885ad035e185c57289610c51353608782ba9a97163415c4d49896e18c26a3c1a7032e19820e9c5450a32279452881d299b7336c5b94d4589ba11a42844d43897a11bc287415182a228a254cc1a516c6168c54c8a9496c7159c5b14d418a9e18140e38ab517ba14e269fc4a1015e0fdc21c8ad698fb12cc3164339867231f2669c56119a5344e2258d1287cb157c1f2408f812e023a39bc3350e6d030e16780c2976b09445da4d138abe344a650c3a1194124b6303892c92a3007c4a84b6f86722dba499c6051265259e300896698ef181463b4c5f8162317a5accb3116b1122631084889a7b15546064659866a19625ecc33917b1338e21d8ce2958b094c5624c5d84be2e6a047c25d011d15362a68ab292e70bcc4b94a49887a29225b5c02116d530de61b8c5c909321241d14cad91ca0e8a2a1c0270a8530b60148cac86df00a41b7436d80520db2451c0c711451c661fc83fb0cce1c0438c8363185934ee4bd8bc2974f09440548ba704fd34e655786e50be534de35e826497030e045c080ec9a6b16d43174d33819a110c6474d318b3e2532697c1c70ab631d2696c8ed074534ae5f4891a881f0d042074d29857207ec4e04d278b2a32e21c5c435071610ba692c0550319348e2d8862e9a43009401484308a3f067c28f474592fe1d121b5c02906d5316e62d840a9a3f132c3194d1d85ee18c431784b717a1346e0d785a31a0934663c186289a2f0fdc25280a31471345639f84f89a270d041f18c5b152134261cf8d089a231ab43a74d0f8b4606bc5558d049a1b0b440d7826a9337266c20d4d0b9a1621cc16188569a170b1c165883c9a130e842664d078b3e34162a4852293af0b0417b89d704d5340e2fe8cbc9a03152429b46a38d463404478844311dd3406227843f11f91a8e3f587ef08721fb20a5c35d071d042634486a3132e042430f82ae81b7052c06d498d88be26322a1c54306d933fe3a5852299fb129462c4ccb88a6159c6654cfb922219244874cf9815e02843f5480b90160e8a679c65719db192c488498791ca261a674c03508b203ba66cc2c9055d3316002873d0e12009421a4c8583421f6c4298845190a2132649c1a1104132160e38c7498af09442fd8a5e983f1c2c0024c0f87be0f7431f4be7815e2a7a503cbe704fd225e0d48257012a09a228fc51f183e0fe420747ab8bd62a8237ac0c711461bd43d548938bf609441678cec8f5332e420a47498b4606bc29146f58e921bd414e87e08deb33cc44987a9018e228c44b860b086e115444c84bb0dea280c66c8a06912f031c2ae88a28f5333cc06388a30aba1df44bf80c71146225c3f080a10f52115444c84bb0dea280c66c826c912f0a743a447a98ee6250c0508c0f035e067c0d9884105ea324c44c8a03112e1ea44488895092612fc257840d08220e8c1fd83f9068e3312607c77313aa250c3be897f04da09a416086f50be22264291840d0edf16546424749818e228c411856503521d243f080a119d222943b7889d1126315c305877d0ee625fc4a189d504da09a416082cf0dea17c44208899181e1034642c4930c65315e06388a3104615940d487490fc21dbc44e8ce9114a10dc22a8c571131224e06388a30bf217ec2fa889b10ee2934453476f818e195c4514749818e228c411876f11261d2444c828d10ee33a445286f5163210dc2228457113622740c08c8499ef07744fac9f50c15315e37a8a068e9306a42b280af068211443a4476f818e)) (q (ReplayFast.packedGroup 6 0xa4444786050c0e247c48385751719131e2ff8b171222131c42c80430bd606844b886d70daa1a743378949178a23ec0548beb12322fd4466803508a60a3c075888f04ee15b40ef4bc5927a11c42ca860f0a8e2dcc48c8bf518d6233258bc0430bfe17a458b8925178a20ec148888f0c0a181c641891f120e23ec2ba8c8c978b17fc58b8a0f941e2cf6147888e962f0a7c2ff84c710b2010c2f485eb107625c436b8727162e23ec054844f15ae2f0c2498a1510352c5e2f580430bfe131c42c883b12e21b544a48b1717d6246258bc5ff051e223c3028607123e2f1448344c7808617fc2f485eb098e0a4444786050c0e247c4838575170a183c466843708c623ec5c586d70a221c9c3838918898f010c2ff883b051e223c2638a0f8bfe181c4838605123e010c4928a0f171a151c2b88a2d923206a469889fa941f17fc6b88924898f0bd42634a098a2634b2497c0550e350f6e1ed892e80ab0f6c02a424d87b609324f1c3db1411059e1ed81668f130f6c3c443a387b60e8a4f0c3db162d25ae1ed8a0e8eaf0f6c4b5459387b62782035c3db00d5131e2f5862f1372165448c81a90ac2253a021c29f00850c4e45e836684032004302881480fb146438d4043858218242ff8a2d051e010c0c6807d058e0b44451883f062e181432088530b9e174c28c8201167901f62ff818d0c12223441c87cf10ae36fc302860703420b0c167891d11462e1418b88cb1452190448785cf00fa183c5da846311f1063642c82d11249010e1478a2d0582182418988a3058e0b14021881880fb151c2b889170352332c47c84c713c5010e1ed888d0c0a24742ff89251b7e1f44528807d06560c74507805100860e741cf818d079204546ae404387b61f44528816701c6098428c804287e304bc09a848d0229010e0288b850086022c0288593170a084c0dd8571171a0fc203ec5ff124a36fc03e86410c86138c69b4313851e17fc18983170faa223c3028a53123d0c4e189828f145a0b0451a8c1f00fa0b4c3ab87349b7b08ec5b54757946a1d5c3d386070e7a28a46cfc6550ed52c162cf8522896b20844438881062b02a4589407d87b6190c2f5888d10721f446df86051452139c48e890f0f1229445c2833300d6232c0b3807d1032028434f8697126a09a455a8193122e16ec10e431387b60a3c51682c10bfe36f418b831506260cb441d89250faa223c169806b0c0a181c40d8051123e241c5c285171a5a043c09984b5096223ec6cf8b049b7b0b0460f86431b7a123c15d4d5d87b6059c6ae4dc19002181c4074dbf911a181c4824dbd8c820b0451a8d3705a636f43ab87a70e1618142e78b089b7b200440586050b9e20523abc643146a0f6c3ab86050c0e2c2439e8a5109ce059c3c48b1e9a6f223447486050b9e247260fc2c1146a17fc38d4a2d87b60b04304828f0c62048c3178493183e36f44518a2d05860b14302860710a620743fe884d132212dc5c2884b074621142d88b291a6d36f660f82c1051e18bc09186311b7a0c5c1ed8b430e420e8a6dec5ff058218c4249883b10b2223c0d082cf0c0a181c40d891f120e26445c288fb1a6e233260fc3db05820a3c31781230c6218244dc85b51b7a307c45183a3058a12bc2598ca1096e1fec40688011022204c6058ccb101e2e144034c1f862e1c8451a8c1e9b7b17fc69684af0bfe20ec3e98911111e246469686050c0e06a4259891f120e23ec5c28bb5119936ee1ed881b00aa1c6a598cb210176266a2ffc5ff1661282e04880a11416205a6dcc4b3098a32b2643cc87082917fe300828f0bfe36de14f88209b6b25fc5c54db3889e114c4614d378bd602a469b8dab8bd2114c6ac4da78a321d5a667c5750c1d32f62ba857110652eae2ba8573104d289e16982c7102e32f445145ff8bea17fc2fe8d2a91cb17ac20a88e50831278e23185eb199e1054472c0910676278a2ffc6490bfa18045d58da91b56038c6d380350c9e17fc147888d097622122ffc6010bfa36a40ea8da706e2289c2ff8463082a0d6c1e2828f111a24f444245ff8bfe241447f81a9172a23944b386d5047e25246d8c84d0a4636be2ca8a889b4f15ec6d34dab8bfa17d46d58b9e9b5b11844944dab8bfa18042ff8bab051e22244418bc58ae232325d5c6010bfa2eac5e28da9851e22225e2cbab0c022f146d2c28f11012f162888bab0bfe18045e28da4962717ac0d485610b3e2c4a6d2cbab0c0236946658da7851e21ea6d2cbab0c02368e14788869b43245c6cfc1a90bd217ac0548ccb04d2232c46186d70e4e314a6c4c8c111de332c47f4d3792ee09a25e2cb85051e220a5d5c5f50bd217ac47b80a90c9224845d5890d089e2f1442a81a104d21b5c3938bc31ab233c640b849314292f162fa85fd1236098467885f511ee192449082f51756243422780a90bd217ac13486d70e4e35642498bc5136224525e2c5f511ee2eac486844f0bd217ac05482690dae1c9c6ac84930daa252432489210ac22f125d5c5f50c9224845d58d3710a92eae05485eb034209a42fa85fd0daa25245d58beb8b462faa69bc2f50c6212fc2578d35195933c62888a3a997b0f6c02a89c0930302844c04c0f8a321daa598c5fd0bea34aa4b3c5eb1a6e078a472c5eb04ca099c0d488e491db240466788f491cb02446c18ccf11fd238647f85b91099237647b88170992) (ReplayFast.packedGroup 6 0x17e40d48565120e239447d80a908aa09a436b86d50e4e25246ac8beb0a46124c6d7885891cb12ec22f88e4856b0ad45858ad497530b1440c4b0b8bf617e457585fb0bee2bbc5a78a2906322c2a5a7c5f90bee2c8c480831913ca2d342e783a295df12fc5d44aeb911a29344824ad598660ad602185ff1246248456a82b511ee282c40b8aeb086e10fc2298b4f1206246c51486050632222a575c0a900862b543e588b511c62bac24984990c5a18c42ca85b905c621544518a1d847e030a505c2f714391dbe2f485eb1416314c05484550ede2bbc329881116bb12941698ad695df282c6298455015217a42f58aef19e2243c4848b5d035209a436b86d50e4e25246ac8beb0a46124c6d7884e8edf282c3288cf115de282c6298455015217a42f5890f12122d7417b81a90edd33c632b8a0a8edf09a436b86d50e4e25246ac876f0a45314e5058c530cae23c265ec2c1059e26e44254c5398a619445054c8d86ae0e8a629ca0b15de314c32b890e98a7282c2f58a170cae20444848b5d014206a413486d512922fac29185951b992bbe50585f70cae2bba60fc4c5175316dc3164b218b9e2792505c043121a282c22780a9008609842f485eb164228ec13486d70e4e314c5e18d5919e22482590c44f015217fc02189230bd217ac5908921093e2b5c16082d110aa0b1c45183171a512c8656a8aeb0926128431882f7102d2b5616086310c5e26e44c38855096e0b3c40b4a0b8086243447b8ba91416232401a845913ba010c59089910c5e2fe440b85b515aa0b3c42a4b2180860b0417b8ad5102d282e02188f7183e118402182610bd62c845058915147609a436a8949190715845f585231b9221525d4c04312062ea4021890d183f010c4ee4ba98bfe010c49186071116180c48d85eb13ca173c5fc82c105ea21544b886d512922fac5d44bf98c62048c2598cac8257137422f84bb131a18c4284812b01752fce48184dd1b2d2d3e4648cf512050ad62f385eb097624f431889870b722d3426d8ac310aa0c0407f82b512e22d3c4514bc5906e17dc41a85190e2d2c866d684c50966144c6564b179996214257cc917199623e256ac5eb15a929d6466857f107529a632a88388e8b23c4261880c8a7f2444261881a898f12dc2da8bfc80870a7c0214277896e0e8a021c53f008617a42f58745086e183413b8dc5105a2e340548ad71062124c24f883917f218c213bc745086e010c2f485eb04ee02a45c586d70e4e131c55e8a68898f09dc263828f0e8a183458b8a75171a2f1253acd5d199634da534c27701521d1421b85eb00862e2c36b869d17c21c9c2f48ad70926131c147860d09de2f0c534841f1706368431882f505ee283c4008bb5100d29a66df8a151b8109de263828f0e8a183421b853f0086220446787b7115623cc30381a913f623bc36b86d5171a2e0c34e866f11e222fc01a85671872077c0e18277037e29a2263c28f0e8a183421b853f098e010c2f485eb0a2229d457c80a915ae2e342498b211a2a127c485860511092c865f984e316412c5e235847b162d2fce31883270c852f164848ccb11851a963528d8a92cf2fcc34047458a7e010c2f485eb0c1e0a3c3a2882d10422e2c30286d7106a1c9c5d5870719791d16147860f0a8e14fc02185eb0e8a259c53a8bc5171606a436a89490a4616542d1859f183d259e14787450c1e151c29f84c7008617a42f5857312ce12d43038d89191a02a45c58c8316261b5c48488c50d3a1c9c5468dab02ae124c5ab4c8d91e6323445f49678bd217ac6e5803512ce02a45c5845319961b5c36a8ad7122e221c34e866f092603ac318827705ea283c0ef4967910223e447989fb03521b544b38949047e148c6e4884a8e8b14fc02185eb151e26841b6874515f200d453a80a91716114c6e1c6d70d3a2d4c0754d15923a18144464b218c5a16c42db83a294eb220430288f48e0f114c383453f853e14fc23184751b8637140218035164234dc2b38a749643118c2888af88a7f14fc5908835051e18144104b218a7e183c2a380430bd62c8468a828f178a06a42cf894e9b9f167c6c54d158a7e2c843078547008617ac1478bc50352099436a894917d6148c2ca8c1f983e181444689c3107d307e48e89c310a52f164898605110d2c8657c8a8f06da10c4012895495f30a3c5e28c1e8e8b231c147860510f514fe30784c70e8a195457c8dc50a7e20c257cc4c70c1e195457c854700862c84646c03514e92be62b88d37121214fe29f8af89643183c2b98571118a230c58980a11642201a3a2c60f0ae615c4263804301c617ac6468839104e37141478153190e150424984c9097618fc3fd883109a202840af83e308b2099c3a284f8991b183c2b985710a8e131c02180e31b9600d453a89171a6e0a3c0a98c8706be150424984c90c7e204c2688c8d07c611645be86e902be345253ac5eb035209944b386d50bc229d26e5c5eb118a06a4132894b1b95373648789c3109d323648b8c8d1211372e46588c517d6148c4228dc98b2a270a69bc28f1a6d371e14788849b8b20bc14786071041370e1478d5c9ae3231c22389009abb21ec30388c09a6f221c30388fe9a6312cc6434c8d8976321a5e2c6051789307e444860712012f163018882962f23f43038884941f2bf4594881c898f17fc58b8911178a20ec2638a0e978b)))) (q (q (q (ReplayFast.packedGroup 6 0x2f0436e41138572044c15f414d813a2e4a089c14d0225320e1fd8ad698cb071c2ac897498a7071c5b04c278a9e2c9c36e893513aa2ad420485268bff12cc2ff48bd815e251a295c8bd06c90ece1d9852a87e3043c1f84c0f84f609f40688950981b0d2c2934a8390a20d0442249f195060d044f84bdf99e624325dcc5ef129d2b6656c853a85d30ba441e4b0990a601545844b4f8a9e3192586c4c917bd0ebe1d78658950f144c1d145538aa632c24edc9351286276a526c4cb1a5915d6011857487e312dc098412f87e205340974a47894202bc58645f58dea227a2f5c6170d4113ae02a876a880b0f4c5dc437f803a008457887ba82fb12cc2f540d589d610d203ec34113aa250c2028a90801f01f40be85f70bea242c543800f0fe6182451385fb01aa222201bc37f148e00da2d4c5a90c8528fe0d7884e80fb01f40be85f9147e29345a7831914522e363288904969f29340be85fb169d293603e8a3f02fa17ec0078a4d16461f7c26e8469030218fc28685090b9e0ef42578bca949b28fc0be807d0bf2003c18c8a29051a1fb251fc17d0bf6003c51f828d0cae221251fc6570fdd275e09183a28beb195c0be45eb898a145c1d143dd803e0f7203ec17d0bea01f22d4c4e700d5112e2d4804d041905f6007844b0fea05f448d860509030a34445417d88962fa20b5c17d02d601aa225c2a1001e112c1478c2688970a84607800f0a221fc4240829f051e1f643ef844b0fee17ac2a38c0d0ea225fc4fd82c7018e0c5c5148c8c8bd7003c22587f70a220a7c5a287d9181e1fc45c2860f171a1f9423187ef0fd6127c6418bae8897003c14787df0a220a7c5a287d9181e1fc42408b850fca159c2f589d70fd60d045d78a3f0ea21d3c160897f0e4e18c455a849319f2112c3eb8a0b0fdd275e306800f0fe20a7c3ec87e50ace0a3c3ef8b4502a6285c2a087d70c820c5c19380c70c5e0b142ca8d768bd7159c00785eb0c1e2e3421b84630fde1fac1a08baf149a1d3c4eb8c52981f003c1478c0e991b19543f74c8393be112a240c00f0901314e3938bad08951206150828f090130ce271863e9303260440b4c278fbe18143f94c0f8fbe181c3f64bf98b6221225f2c2e90c5d131e3fd84c710392f16585884e974b048c13bc2770c612e7e28d8cac961716d41d14a4d8bd21b5c36a87271292102c4ff852093f315cc4fc4a3f8bd628fa2bac03d00d5112e2f483410896102a240c7f90c021f7a1e7c5750afe0db2021c5bd1a3d003e0218b0b001e17dc2fd83cf0902289c5268888970305ec40b4b5d8b6218b25a7c65111191c5622a8714964316d46564b0b801e17dc5858b13981e242a585c657001d260625b84cb1959003e0218481001e246c3028980944f289c2fb85f91201289e48186031235120624085fb1b4e0a2c0074a13898a321a4c0c28b111523962898c8c8edf252c29445ff898a0e8a1bec3ad06f9179e2b4855d118916ee1a883a2896b2524294448180862fa21e7c5ff0086248c03e8a86862b131415ac4b31a59003e00780431789003e3b782b5001e0c5424086510926188c02182610bce17ac48a8a3b079e0c5c45182c704ca19b43c38d670c510f3e02183ce89031dbc18a800f056a120418c831b0b7617ec59187a709ba1d5c284845f096916ee02189150f9a222c3ab860712062d5c617845f1192332c47b4481856a19443b78315001e0ad40218261122a28ec1e7c3cf1452240a1e7cb4d0086180c303891b11162c4c050881702f62c8465683cf0152232457588f6879f010c2b383cf0ea230321e7c5eb12fe25bc1328a2710a90e966aa850e862b003c15a876f0bfe246418a83a5097a206c0508b12862b17fc0078919056a0c5447d43a58bfe010c49185f9120e159454380e308be0e941e784d9142610bc1af8369018223344c180350a12141c0ab83e117010f3e2ff8043124617e4483845f1a5a2c4c04880a1082e206c1dd817b0a1d0e962ff80431246145c543400f856a19443b788e5001e0ad2029c43715ad003e02187cd161602a42f485e70bd6003c1808319062e0c6c4b5888b11461d5c3028607058e257c48d89030d9e1b5c26e86e70e4e18fc15785cf01fe014c2498ad71b5610dc67a88c880a7137461383ed092232b2007c0430f9a2c2c05484010a3a038c2f485eb14522d34321864112061384301843f1236260452885cf102e1d5c0358cad098201b402983ed074a143c240837106a60f3c2ca85bb10aa0b440d08a55047e1b5c36a87270d962a14106800f17ca013a585c04301c623dc585890308be13742178a2906320c7406c4b0b8086180c5cf4aeb897211bc50c49818bd217ac5ae48e58bfe010c6198922856b1dbc15a88e5130217e42fd8aeb0bf6038c1308b0b09ba04ac5148319063a0c6c44388810f4e332c3ab806b10f60fbc232850c961717e42f588ff169e06a42b284bf161623bc05482690daa25245f58db0961717ac50b893d0c62203c2ca82c101422b56291894b04cd260615a804301c60984490891514762604481812b145223dc18c8ccb11162324302846519ea246a4c0c0430bd6180c303891b11160c644f28b4d0b9e32b425f898111ee02a413486d512922fac5d249818086180c48d8607111627942e785eb142e2fe46418817058226043a848e58ede0ad402185ff0bd217ac49189251232) (ReplayFast.packedGroup 6 0x350e43982cd0ffd34666a187a310e621b442d886f103e2d6430b859f04b229b42498d190db9350e7038d43110e22244108dcf1119350e6a18e45084e20bc72187fa884f35544fd8901084e1b3a722c8ff1c86204a6a1c7d90fe635543f840e1862e228c18e831b060211bc49088710f9a222c163896b0eae0fbc6a1850d102e13744818e430fea00f40704e43819a36c2720c00f0bf221a21a8ce4106a137de2ae8df686a312ec49e846f082a0d447024e41897611bc49483a1073a24f42d7c63105ea17021d8c5af041a0ec429241d79c5a1b544a48d1a830f075c0c34e3f848607820eec1a103b938de0e38e369c7b057c27c4b5396a631a20b0c03302c203b271dc0a11a650ebe06684490bf615940d48e390c16025405287710ee6255c4ea827f037e148c1d785269c7317ec2b28969156921fe12c8c2110fd2dc60538b709a7734ec71541b18ab606c271bc5f30dca09fa3a9c00f0a9e1d4c5ed497d92fa09b271acc131b2938ce121823b132d38c637b871c9c5f0ae41188640961f068412881c7161e29521e7c291079d38b612981af05860992715c0a31a6538a622d860a968311745a04e27948e38962ec8a629c470e741d085c09c43118c20a4e1f88be10524e3c9df138d14ae21e83f71492108c068852a9bcf08fc6f34a4b92b2292a70ec56308ba297a6a1c3ef1a85050e0a1877e9c3732e420e4d73892601140934b218b7a2c825f9cd73128d0f3e231860f079e339a397c8f108c623f229ecbf311ed121e302853d0e5d109e4ab818e87e7109c214848707e5378e6f18946938b23dc06080cd1206117c4e24cef836633ba70ccc59120d385e25b8bce92bb182c4ae8aae886b10d43de4e1593aa365c2904e1393aa0762708c5c3148d25ee05184a112f5383e00784550ac60d0430587230ee527fe2b1860b0ee6250c4ea89fe9bff37fc480497b92f634ca67ec0a319f90e2e21a838b06d924ce305877112b224ca1c7c36f071d383648488c3199620c2662c0031989382e0148a449c132bbc5594ab1835e2a5224ec49d1561381e128825310ed2ef62688bbc9b93138c6e44e058b160e8a701c1231c0318bc559c5b1074527fe2b18341156627fc20844e589ca190a6ffc86f105622226fec55516d100ee036803a9bf7185c1fb825919b537e6054825315ad24e62b1860b12722aca6fbc1af1beb1eac52f4df3920628a4486461f8c3e1a8256dc4dd15b537c623d83ef0a1d37be69486cf0e56255c128898e9bd337a43184ded8c8218c439081230b2318bc2c483a28463164411885d49bd70fe42064de99452048c39084cc9bcf15840d281dc98bb06540e08c5c9b0b2064260890e978f1284092437f887e107c1bf8bc717c104ee09d8d849bcb02a4694843f1bc703346b94de1948e21b26c4cd89105d377e367872b0ed925ee4bd8c589bbb0f4c65588d2933b0aec321848f133928d651a876a960b15845824ddb89a21db2672c25f03de290261fcc3f0a4e3394290453d8d2214f26dcc86f06d221a261fc497187d072e13d827d0396072455b4beb8c6234d46dc4b9f93aa2faa4e0cb9f138137662ff8630810b11d40424dd78b761052042c57906aa0212666c4751999375623a8a8e9ba70d7c6734dd18b6230726e6c259155d372e40788011a5e2052556c0a115590a162598bce832306441424dc9886a26242484dc59b4e1072460c69501d5121624288c3090a110c4604dc1918623f44428d2f121536fe23881529b6302845924daf826a369c20b4dab88c6266a242c459088e23f21fec48507fa108a070c0e101f935564fd8af5164d34e635782ae996b1e1c607c74b03b114e6010801f0a7122462d585208ddf224430e86ee96a3167c6aa45e987ee17a200bc09f002d19ce2b18b5089a717dc26940cb8886032a00dc01b0ce5291e3028cb4887310e45234719877a0efc31945e98bd21c62308c607181d12ae30884aa99b7181c69c4017868a005a269c54f19b5032e06584d28ce701bc3394b25801e2c9252fc00f14bd04b617e812c813b095c04e44c78792131a1d2c4b9074920ae303882a95a306a456847e98bfa1fa25d3c00f174d327e0078c9e95ef05fc57b404385fa010a202c02108091dfe007877e8eef003c3bb4da7878e0d6a174c2e505d136862b581e08c37096c13e44ab8c32186c2f684aa96132c244504d97926a250c28f4d5d956621826aac3411a6f157c2904d2984a22e2a4e3c43b138d33c667888c69a3f17042c6811298ab31543074d158b6e21224f1c9e3108933d625f8cb299e716f45e54bd7895e0e8a584cb0910292b660c481cc836300d40f0402f8042006c00f8ad903c1005e02481b1005e005c5eb4af788fa2bda678c5190e210cde19b853499c333843b943db8a9e2dca10dc3f7087a10320fec259114504b609684b707b6278c0fe821a9963214428a89b6991b07ac1044c4b8996312a255c4ab157519ce00386728a530cd429488b0808327341ae8040990315fc5c14c4b8b6e18d2558c347082124be49a8ab08767095c62543ad875a0eca1f8c92f10b1027604e8c8107e1074657886fb06c906d60da81d103d1320e2898908941b152c29a407d889a158c03e4187830e0732058c0b1069628345e0497781620d2c5e089770821312e04e8c82978302c463d4b938a262f3a1f8c09d18950bae17583f0857f)) (q (ReplayFast.packedGroup 6 0xc5c5a1862e827f0c5c5a140bf817e14f443786550c9e247448f8ca1027e0b043178123074612442c488530c820b0c18b88a0827f195448e8657123602fc19184930a7a21bc46f88b30f8e13dc09f88f50766276c34b86b90e0a0f3c41a87410dae1b543938949092a31642088901029a231c5d9828f122635ec6b1888906960d1c5f681d9127e17840df8cc6829b2e8c01a8ce9029a29bc0ad8dbd17411d0647a853d10de34a46d443cf8cae0a7c48d413f8c9e02fc48f8ca10caa2474191853d10de13141d1849110a604fc13681af15c904fe3278655123a195c48d80bf123e328426283a30922214c264881502be13dc19180e3092614f443786cf0dae1b544ab869d0ce21d043378125027e231c1f18ca709f220d426883cf0c86240418c8de3111104fe29e886f11be22cc3e38475151e0a3c3078913053e22242a38835047e04fa27bc6571236193c05f891f1942195448e8323092614f443788df11661f1c21b844f08b213dc147860f11ea231c14f88890a8e15e426484c5106a244c40a83a313f6124436786d70daa214c4ab86710cde08fc09f81248627249c0d78d5a829b069c22786a70e4e0534189469f872e2ad2191c53d10de0284054832289230bd469a413f84a2003c5698cc7184a00c40e18c29027e0c3c0818950864723d42648814817f02fc24842918e2624fc6a38c230d7a2d9205fc657123631e43f98ca5017e14f44378b950d3e23d44768323106a285c40a80a102be1fcc29e886f1bc60a4444443238cae246c5b5869f11ea11d44638c790fe600d45ca8ca50a7a21bc50b8815064635ec0d08be88d3f2e5429e886f16f62284129869f1a7e337234fc53d10de31e43f980a90cae246c5ca8b7b1142305c36b869d16d6240423588c7053e20d434f8cdc96d7195c48d8c790fe6329429e886f001e237c45987c7198623d40548b7b051e2e544508889182e2cb436786d70daa255c34e86a70e4e25243078c21092a0a7c2a38835174629dc3428b6b16fa231c2bc89131af62ffa66eca15102932966528c790fe5330e05f8418994b195c48d80bf089e110c4764c798cae31c6150891a970319945c08996988b0d5420e4be993ee214a5c0ccef17d902fe05f8864870f14f443782cf05a22054510891c817f0e1c150853d017d0c4e0cb831316f90e1e5c084370cae246c30782a1051e1fcc22184591202231c710838702a52e065c088a10cae246c6228655123a0a8450b87f3102a057c638846317d23882638c7f3012214f443789011bc636a2622c53d10de0b04163863112392fa6147860f1737054c1c3836c9703195448e8b7b85c618c25b6c31105712d9612982c704c916a64b585a896b3094c0d78e1c96170bdc3174b09987209440078d4f01d609fc052809512a12ab622c803515592bde30b868a95d718c4091862f09663812543c4af150d2b962898912938b08fc53d418580c601a40c2453d8a7a242c14c88658cae246a2bec5651c5114f614a8835138a2474178857d10a62b9448981a50532246c14388890bf60a5c3f9856b0b46219429e88f495cb271448e82f1134e2b6e25f84af1c01271e4ab8a770cca1984202c103011d0fce34484050e760fca09ec0c90efa19d43b8872b12ae03a409d813d1259271614c875693830574572499386ca101437d81c319b925ce064815901d11d5e328891a8e3f192448f46d38ca2247207ac4dd0f92060457b8d450a1a25ac65083bd01ea0e8a35ac9c7171115f667a89a70c5e12bc585453d88aa182c70987728a0b06fc5cd44918caa2472213c78900d60144661897288270b4416982c716110f1e325891e84732db411c43978daa25240ec438f89a2101421443898b3e34da191c15f1559053e247814e83cf0f1c1ae4151967211345b2400b819a02a4128800f0e3e1ca44ab872b12fe19d40c7827f15e209a407580e9027608a4503800b00e619e402e83610d6a061a088c1a1047e09ac369820c81cf18741578a410202040c5bd40e18eae2d6206cc4490c15020e1a8846f01c202440418bf5194a15ec2bf82a101b2039c25e817b18e22bac6f8850f0746044407a87a30f8a1f443d3879b0f9204a655a894b1a790446180896b062e000c3d187c50fa21e9c3cd876311460b1c21340d995b6054406c40e781c2020c15080ba81072fa41a887cd01c2020c07383e903ce1414280875700d20e2465684910252044419186428713174431f41e786a2038404181e701cd03d6321834309fa2d62073c46f08020e24073850d0a1e1374209838e81cf02440ab899301ea039c3fa438988de0e641cb841306de137428340e790e2222c12889c501ce2c940158301072e28a41b7408388de100404189030a7a137421783890a1a03c60788c788107020c0c0817b0175020e04181e787d211bc63889c08107107c1b7854710e2222c490809108de020c2be8d67122a079c1c8833b08261484287875112fe251c4c9c87112420b4c5c04083883e0dbc2a3891b1116094400788e30f9622d4048846f106e16040e38355072200ac041850f097a205c16989470d9e1b544ab866f04fe2c9c0ef81e101a603441218221188903860708b4d1912264a4fcce0704c9264e23785bb083503861a8830108de0c5c18d88a301c20a7c4fc860f17ea0a84196899317523464522838708352ea66a18b3f1751) (ReplayFast.packedGroup 6 0x34bc22380cd0f9226843e28ccb13561b4404880a1074a05ec39a4027873a014c3e6806700ca017c001802701aa1f242b985710f621f143d387630a8a0d4c14c87a319962cc44d5454580a618343e6435380061a2c3ea40d580a61f3406a82a10f2503563ea80530f9a03840328029004a1d243e285790f6234bc3de80d5064703846978322804f019c1cf85d7073a03840148027000600942a280bf06a61ec43d387631a5e1ef421880530f9a038469787bd00ca00a401280d588ce03523d3c05305421f321a9c067073e175c01480270a8a02fc3ea83530f8a1d2607081c71a061d544ea875b0dca014c3e6806700ca017c5b08ae91b261f4469e874185321e8a1a9c0290faa008c001835307260fa4345c64f0ed510d60298e0b0f99014e029874085bb0b744e9405380061d2439a80e10f4e014c4d387a304a2145c05f84350b6a16c43cf87c50a6f0b3c6c344358c5a014e00186570f8212ec3a184930f4e1d2439a80e100520094325871b0a2e02fc2a885370f4609443458be70f7a2cd426e89a9086a10b416280528a6f1e9c001864b0a2e02fc2a886570f8212ec3a184930f8e14da3d3c7a713b212bc25f870a8f8f000c3a48735153e028c14b87928f5b24ec3d1411f8966047a3d3c7a70c961f523d3c631064e269c3d186570f82000c31882c105ea1e7c316859514522d343858e09077e1f146fb8437134a2d523a4c9d90e92130c3a047578342297a3a4c7490ca218c43e8474985ee1d0632887d08e3f0ccc12482a48da7125c6f5468b8122019c032805f0046009405780a113561e4c23989c88c330b1445e453d862e267229bc7bd00061c6c26e8cc487830f041ec4435805200941fb8434882733dc03a81de878f09d429b438781c21eb43d9803516110c8e69087bc8627029463d412b8b7226da08fc4c50e1503863d380e10f4e192c001871b06322d2207acccb0f89038614787cc817f02fc42983870e3e247205fc11f017e24743288c70817f14f443780e101ea23d40578815017e282c48540f581c2024405f890b0646246c1c3891d082626341e3890081c30384191891a81c303d44808313078e23d429e886f122606bc49386b5118e03842498a9e81c302fc485811f08fa192c48f81810f9229f4070812b06360d0c1d143c78a7a21bc48981af017e242c36984bb172a249c2d18351118e11146fa40f581ea23d4369811f017e242c0c084bb1a8a0f1a07ac3131226047c05f890b08d214f443781af001e168c325891f01ea19cc4634313817e242c08f81810626240423482a11236194448e864b123e2d5c514832715b512ae228876886270c4c47a8413070e2472209c3231236047c05f890b08e6060425d893d0a1216dc2d883a30c96136c48f438786461d5a189c11f18e214f44378313106a068405f890b082629cc13688a105a20b3c1c3891d09862052209c53d10de10f400789350ee61d021f9c7730ad2182a191c2a1023d0c4e14e811e82b716b44a68abf12e104ae1d08ca2823f056c48d86d30a7a21bc08f88f5082620d414588890fe602fc48584bb172a04ac3be897f128e028466e412b823e04ac47a411f82b6246c36983f30fe614f44378313023e0c8c432411f8626244c1f987f302b6246c22a853d10de02a400789270c161dcc4ea87490c6616546ad81af0e3e214a047c94308061a2c30c84ab127e047c04747498a7a21bc17a874910a50c4e05f890b0fe6056c48d83f30a7a21bc2618815158a228417187c712261154054871f1b26214c2ca83128f8f02fc56d890a87e702fc48587f302b6246c22a853d10de003c49a87730c16249c5778a870fe6056c48d84550dae1a7429e886f001e24d43b9860b0ad620d41458889015202fc48589270c96282c40a8973123e0c8c58385690d9e1cac46f87c716f618c44508331185e24046ff8bc91bca0334181807307e51d062b5860a882702fc4858413123a12ec095877d12fe14f4437871f10a629cc3a0412b8a7a21bc0ad891b017e242c007864b123e0d4409587b9160e182a432cc170e832dec450471f817e242c17a849119ea22ca209c75702b7056c14f883482b7056c48e853d10de104c147874111ea02fc485871f02b624745fa88ec8e8314f40ad891d0e3e182405f890b0c92020c48f471f8e8214f443787f3017e242c1b688c7006a1c7c47a828f1112251c36b869d1b7e219238fc7f3118e00d41b6815b123a0a3c4be871e90cb21943f9497d8fe602fc485853d10de22245228bc9120123b60ea87f30a7a21bc4898d631af6167c4a68a5a90cb24046b88ae08e831fcc29e886f015223d404880bf121602844ca881482b702fc485815b11ea12ec5ca828f111211c43f9853d10de183c14f8547106a1d0420f80cd10ca231c6b88035142e18c440a82f5014232144be486582b602fc485835111e91d0605f890b11ea11c44808b9b1c3d056e0ad80bf12160a7c23d828f111220d45fa89131ac61d0443282f5092222ce5eb863090cb14f443787f301522ad436a894916d2214a3a0c4bf02460cc450c44f787ee002c6f78a971ab10f3e559862c82b736a405f890b118e14f443787f3053e20d46658913064600d4229836d0152056c48084671b86251a191c0bf12160b0456d8b9482b71fcc29e886f0152237c3e3800b17922a5c62c40bf90ca02fc15087f2829b))) (q (q (ReplayFast.packedGroup 6 0x2ad4418414186c2180c5788d110a9901d60e38251001e09fc593814114c6363c11080751b31044e0e38251001e02a45d389e91a822c4406680c90d9e1b541b189590cde1c041118d8f006219a202ac1fb00aa044a06dc0db0321000e00185a8856f000c213424d80061e4a0b5c00302d508e6001824c82cf000c0b341b9800606e2095c0030f11047e00189e081cf000c4b540e18006164a06ac00312a901ae001806a8177111454040838592039a033c1a50ce5019622a860a80bf0b3c6cd4053806a08e4075404185862d62014c0a1191d009e05082d3128d00160018004804b129405782d3003209ac36b866d0e4e1e1c011cabb0c5100662f785f11471000e15b80190a66000c029871108ea0384012873d0c0e1c5c020802700be00a401187a70ec6021406687310aee071c2a783f507220cec14c89bd04a206a415f827e80a7000c020876b00a6000c1b88019004a1cf438b8533004e03841508a170ec60d4c697835b06da1c2c08f8a5d134e02ea012c5330052009423184308033000c00c87a70ec5014e32a87648033000c041873d00be019c03289ab0e2e010429980270052008c14c89bd00321cc41ae8ccb0e2211ac0294019800614cc14c89bd01061cf438b8029004a006430684308033000c39e85331766009c1ac805f00ce01944d580d500321d9206ac0030082367a00cc0030e7a14cc5d9871100821dac0708019176a064c0d0812b0a61020e001805f00ce01944d580410ed6113c07087170a661ecc00c83f7053226f45968c0b04a202a41608731001613cc55e8d5904d21d9424981a1136226da029c3f50721010629980030082119c238847b08fe1cf438880d50ec5010615b80030a660a843b1871700821c4402983231899014e001853305421d8c38b80410e2200d40708273004e019c032805f00521cc41ad8299137a332c4d58ce70e7a033422386d10122028420b84bd0e69010629982a100061c5c013802900a61c6c1ca873101060e4c2bb8040872b0384001853300460a843b1806700ca017c01487b300322ecc04285790e7a26ac1ca8299087e0fdc19d89bd00162a12041c0e1000614cc3a487e90b2a1d544ea8bdb053226f2029c0030a66008c15087630e2e0384139805300ce019402f8029086a0a645fa873d137a020c39880cd035226ac4e68ba7038e0e4a299c0530f9908c629982308f6314cc71747ad8a662f321c5c53307151e8e2998dc08f3f14cc6e540bf999e02fa3cdcaa5017d06d60da80be82fb05f405f479394a602fa3a0c533144d1a3659980be8d172eac05f42018a660802219c433017d17562998d6283a7074c05f45d3945e02fa2e7ca51017d16062998ca08af714cc61645778af602fa2b9cc4f017d15c65c280be8a8b27cc05f4541934202fa1b4c369017d14662e980be8a2f173c05f45118a3202fa23cc541017d0f962b880be879715dc05f43938ae602fa1c3c5330ba90dbe299892686db145c05f42158a660dba101c5330b0103d6299836c804f08543d8820300a61f34001802708fe11c423387630f7a0356001874300a61f3414f82990f361e8c1f280f4804f014c3e6851100ca0e741018027077e0f2402987cd00060a843b18507042a1ec406a8d2109d908561018027077e0f1402987cd0052008c23d83908407009c1df83c5073e0e7402987cd00ce0194014802300061dac10187b107220e4c235857309d2175432782148407080c001876b004e0f141e480530f9a019c032805f08f226ac71087bd079616f41c38511853e1e6a1c3c79f06a61f1407080cd08b2014c3e68035047e2d8c14c86b70d7e1e8c4ab869d070d0f2e00183cb0ed50d4e0708511017e34bc1a9447980061dac01383c90b2a11e43e286550fa216f45bd879f1352269c3d18e2d12962ac223cc0030ed6009c2db83ca87cb1a2c07043cb8caa1f42013c02706a71e6c15bc053053e1f3210ac63f0e35009e01382038f4e1e4a013c0530f9a009c1cf839d00ce080c3d882150f8a14445fa8bb306a5085610187b101c2014c3e68027073e0e74139806700ca017c0148025042a26ac2bd829908ea10c42ea808308f108562b082030f62014c3e68023042a1ef41e5843f08f60fa414c82b70f460cec34643cb81c2080c3d882150f7a014c3e680030ed6302c3a043538baa11e210ac0530f9a00a4012846b0861080e07180530f9a009c07082730052000c2a287c504062914673876b0e860f9466587ad0fa1080e2a287c500a61f3400182030e86332c3a042038f7a0d4c1ce80530f9a019423884e901c203342a287c506a610dc01a80530f9a009c0ea839f073a019c032805f00060a6432187a303760c5c195832d064e1b441018115042a024405083cb0e69151607085450f7a1a2e6978b368a8b0d4c07080530f9a009c1cf80670052000c52284630ed61d0c28880bf0baa0e944d482590a8a175e6098a6c8a8b03840e3839f00ce000c37086e30cde1a740d88a9d046e08fc39a89b705e634921d2c3170c810d4e02987cd01c200a40128353134202fc6978a2486a7000c01380d50ed6116402987cd05321e8c01a80e303aa0e74070827300ce019402f80290f8a06ec66589ab19ce1ef427480cd0da2024405087350c860c5c195832d064e045453c83ca81ab014c3e682990f4600d4070806700ca017c00184350f7a) (ReplayFast.packedGroup 6 0xc45bc887f05b207d410383b7041102f6427803b10d606dc42783df06ba0774487803b10d60bc43b58a01025a02f21f5c1dd121e00ec43582f11bd224421efc03b052e21aa1aec03b10d6269c48741dd921e00ec43582f115d506d64da860a80a700ec14a886a8077243c01d81b500a612cc31683a1073a30ec2e0410d81ce139403540b19bea149421b8c9680a706d4427803b00a6243c058810d03b90bae2a88c4c847b06bc2ae8a9283bb22140ee890c84470da40a941dd8fde003c50b8811059e02844a386d5126a25243b981dd086e1ed415b822306d90436427810d051620c2086c90d047a06843f7800f0ad608fc08686d5126a19bc3b98ba10c96182c4618911086e322415bc5ff1bad08f618c8cec81630a34058410d94e6227417183111b2618c46a585fe816306d4427890f00760a74418888504a202c4487805300760a74418823d001e243441889350ee615ac3058437021a0db42ff83a3078a105211ec251036a213c029890d121e00ec2ac81c703221ae449a80b194e625c444e82cf0161088e68d8c8283cf339404141b580760d4c487418596c217340e680c5180905f612982c504c904360be862c8163288c408403b8162221401d883100a6243408688f10152003c2b5818500ca24dc4f440b1807620c4029890d021a23c422a80a9001e243c2b580650efa25fc0c280b10299061601d8831121e06a40d089091396213a0a6c77d12fe1dcc5df892e816316541ef89090b7216c42db884f07460684539805f04da227440882c10622353201dc053121a0434478800f121e0a2c4428bdf00760c0418e80e706360c5c0a680b11a51053644e806d0472094422a80a9001e1efc45788d705820b0c1628531109e2044484855d00ca1dc43be877312ae25fc70a89e917820d040c981cb11860adc1e5803f036900ee22a80a9001e1efc46b80b1128e0b0401d842711f900ee054800f0162251c16089e90326075407186410c86139c271823900760ccc2e88185074605345518a3f121102c649a87730162019201dc25108aa02a400787bf115e235c160833302ae059c40882cf109e272c484855d00ca1df43b9897f0cea27546cb89e917822b040748d51033e033406288fd0cba000c33d803a821b1fbc086829d1061077630580b18aa202c20b8c2cf193505ae0608544825f2d9c585410d8446014c48687ef121e08f4488828d11e215ac3f78885025e204405789e90daa19bc08689091396213c0a8c1dd032104362b588f1021a1d44007877d0c16114421e8811015e27a436a866f02e21b3c4ab892b167210dc3ad851d061a173c0b58003007a054432184e307460fac17581e7078a0f0c045832f0c65054621b83010efe03040a8430d94c6176c52342eb8b9e15cc001803d072105c61cf83a11a122d744848171109e2f1454441719a360db2097c00f0ad623c43f7810d0efa182c17b8173025e05c4691890882e322140b886d50cde0afc1808c2706d905c6442810d0ea227a420489e706d905366258276825f0bdc5d2410d92fe1b040a6889d04a629cc1348265109e024405782c10a622044146890902e629fc442812f074612dc0988171021a047a097c2bf01ce014409742bf86661a3411b8a62829b0b8c146888513d20244057881102e629fc175814d074508f6029864b1219088e0d48c4083bb071c6264191847e0772058c55d15d9014e150890f0446014c48888f10fde02c46e381910c5e18c4091829f047a213c5e289cb0b0215c4706423d815220c40d089e90daa19bc15f87bf11ae08f20c8c8f11b8e02a43df88d705820b8c17a8947018e213c36786d512ae1b9c337829f106206845af8191047b0dc45d9853312110646418825111e222bc46b88c31c1a08f462640b1921e088c02989110fde23c43df88d711fa1a8c27b8dc680a7014c484843505ea213c0d788f100a60a843f7835d118602a4484800f0f7e22bc46b8dc7053e064412888310d9e255c395853311fa1a8c1fb80cd155e02c45d386d115e20c340e38031132510d6478805305421fbc1ae88c3015224243df88d7053e20c40d48dc7032210d4299c5710227158408944358dae1c9c3f788f1130a23f2213c00b13090d761b8829f1c190d6e162826a80a723c4304843509260d6c4518d9305c6367409185b1109e0e8c25b848d102229642188885059e02bc45788d7117a1b5c36a869d0e4e19bc62c88fd17660a7c4618db310622dc460c856d00a50d6e478853106ba0a8446187ef084e0bd417b884f10220d6c6264427886a380c24184b70c5e26e44088595084e213a298c2c1058626e4427443596f6031c318862d0b6216dc1d1848305ee20444fb884f0b2a109c218c2a10fdd109e3df88af11ae0a7c50e883086bb2ecc150828f11fa1fbc44283071055088e487835d0bfe280c42784270542088a213c90906460d742ff8b7b018e280c42782c304a61a941ae85ff1406213c5bd80c70aee0a8446187ef006a0fd671686d50cde0e5611f8b6286bb0d74248884f0aee0a3c44285131212171c191435d918612444278a1710220a843f7836d06b7028414f88310342017c01a855b0daa19bc1acc23f03c50d4e17a84911bb10c8e14f8830857f31ac46142238fde285c40880a1053e20c46ea81a1047e017c64e88c283f70c5c171899c83230a6414f8dc710d6)) (q (ReplayFast.packedGroup 6 0x92237c4c10049119e25f802487d30fa40124435897a00920bac175004905e60bc80248863130c012442789f60092204c47300490f7e25d802487af11fc01243d188ce00921dbc471004905ee0bd8024870311bc01242d988f60092151ca23114504a609488e305420a8a15ac9fb17ba291a151c2a3056a0b62186c3d507ae0f4c066848708510b6632a8024856b1f9c16c812911c6003c21b847b11760c3415a42d98fce0a8c09488e3001e0a3c43e82510c920a3c43e83d707a623ac3078547053e20a40e38c770a760c043ad86e504fe033451488d2854704a447182d9086e0a8c07a88bb07021f9c22388d307670a3c0a9438182520d4615088e285470b6421b812911c6239c1eb83d3001e0d4415188290c1e151c2bc88db0ea606a403885950b461d6c3aa884712fe27545f28527112a094c0be82691012102458688ce86a30b6421b812911c6239c3f383510c1e04a447183d707a6003c2a3857f0af220a446d8753035201c42ca85a30eb6211c4bf8be5112a094c49e82690152233a1a8c2d90252238c47383d707a6003c012844f0886233c4698c8117062ecc414854711b61d4c0d480710b2a168c3ad884712fe2c345f2880902fa225216cc8e70702233c1a8800f07aa0b646ee872d12861ccc4bf88d307ee04a447182a10fce02a46ac849316f622541298c1714e609a41608847035218cc2dc88da85b30b6409488e307a60a3c1508bb310fa1f9c46d80a91a810b6609488e307a60f4400788bb0ab60a843f3803505b10e061a8812911c60f5c1e9800f070222ec23a8a8f0aaa236c5e9875303521b0414785e114c621f21c0c12911c6003c18682a10fcd0d4609482b511c50c361e983d1006a156c16cc38100f21c0a15ac29f10510a4635e8190844f0b3c4b64129801e035446d854b00e225643b8875b0d820f5c1e981290fce0a74146882910fa06a43a985e114c504a62a8800f025238a4032865111760094467835111cd04a622e8a8080f32564038c3d307ae14d201dc1230c6216d415a40058a360012012c07905b220c401d8651121a0a644358025012201c44428b13044e37540948908844f2c4c038803b00f2194448682a101ea339c1ef402580761944486829910d6188c67d82d91062009461d89090352089c69e87470ea225644bf86c116ca0c3444e888505be0c82113cc3b007601e4328890d0aee36ac01d8651121a371c01d80790ca2243415087ef0aee121447e82d91062230c01a829910d630ec48481a90ac2167c1d9864911ae1efc06686d1014220442138ceb06760a4411383b6884f094401a87470ea2255c4bf86c1196e063c5b286f117410f7e01d8651121a0a843f782d910620a3c3d143b38c4a2ee2148c03b0b3e0b6465a8830844f00ec2cf8651121a0a644358079058e28cc31441dd862e1ec203cc079113a0774488802505be0c5c51a407991e20b64418803b044e21ac1638651121a0f7c3f78c170daa252421880791212383469e857080f310c4478822710d600ec16383df0fde305c3678957001e194448683b3051e221461082d9106229dc36b869d0152185c46b88af0f7e0a4424b8bb311862a340b180790ada305c3678957001e308436a866f0dae1a7437380a904a62e840d38426886300ec328890d051e2214113886b11e20f7c3f780a9058e305c16c883111ae1efc47e86a307ee2eea213c03508a603ac61181e1018a197c61a429191e2089c435803b058e0f7c3f78c170cda1e1c36b872701521944486861705b220c446b88af0f7e316431488fd0b4a16642f085dd05210ece478822710d600ec16383df0fde305c33687870dae1c9c0548651121a185c16c883111ae22bc3df84a519fa26fc47e859f0b4a16642f085dd12120a465d988c31b6600d45b88deb07660a42113c22700750ede1db889c87d72afc56a438993be0e22190c3210f610ede275802486bb12940114323874e0d3471883e6804b00ec012886b044f0a641ae420784b217aa038c3b7051e2432012c025076e371c4864025840e094401d884f07be0edc4868025121206bc4b786d512920c8c01d85a703b100963f7803b0b4e094416883eb14aa1b3c36a872b0cde1b2c14f8831047e2e84104820d1186089c2bc87ef0076235c3df860f1766375421b88fd11e200943b68de5028a01c40b143eb83420c8a1efc03b05420d72103c207076f194401d4207840e213c1db83eb121209441ef86d5129200ec4188b4f035e19bc48684270726230c11f82a117421fba213c431031e23f42b88e0d0e5e183a1f5c251040e20c45368c4c87bf243401d82d112e20c8a1dbc2510076213c16886dd126a25c441882d985b200ea1aec65112190b663288207853e24320eec6490075014e66886b88077014c486803b053221aa0dbc1a5171104b617880bd8b1618ba029c1dd11e2014c418803b10d61efc45788d70ad60d7424983df0fde2cac05e823f025a204414380a3110a2a7c2fd88fd00ca1dc43be877312ae19d43608943183230ac53d8d57081a2dbc32e830106160faa096c03b10d604b41438884825b0d7448784cb096e0e8c2c2811700a620c405e823f07be1fbc0ee88f11656124c2b5803b0f7e22bc46b85fb00ca1dc43be877312ae1b343608943185629ec6ab86610d021b14376812d034a320a096ca7b185617ec67b81e30386) (ReplayFast.packedGroup 6 0x24a2187c297052a1f62114c0e9087603aa039c275045202844a386d70d3a25cc0758bf300e60c3a0c6c623058e0b4c0c68dbb114d20260d380a513d1135e26b85e48dfb033406486fd0a69186e12d861b04f603140df865c8fe730e432d47ef919a08be3e88925045e0b0417182f705e20bd4453881b10ea216412980a1034209b436b869d0fde183c5c1828f05b2241c699888e8fdf15e41c98d87123108be49287d10c5e18c42ca8493045e21643f788fb06e21f4c14c828f10ea223c05481a113d21b5c3938c59120e14cc5d989188fdf1f446ea857712320a3c14c888f047e2b4443a422f924a1f4401d822f11f51f4614f883a845f1f4449286310c5e16d43e3881b024634b424684af092616544dc89190fa606a4057822f119a0a843fc87ef058a229c52c888f181614cc48347ef924a26e448c82a10ff22cf44fd89350ee61b5c39381a9124a1f4c3f789230fe623ec66580a9022623343188571092638623f9c925007700ec31747ef801e15942be80650a0223ea3f3c1ab17311f560078aca8fa30a6443a47cd806238fa3e4c7c70c6105d60ba847d09811f1e25b8a4c8f8b0c0459347c188be10623dfc657095d1ef62578d2c8f671ecc49247b58ca224923d9c65112451e9e23384af14111e8e1ef862c8f130f7c3a9c62d0b2a02c238dcb031b911c4e23983d108551b7e1d288fa8d772504075417982f201aa026c71b009919de2578467183918860b784850049184626c84df877a0092172c4670c5901363c4804d1132137c328865711f2364c17283171a961c4a026c04d05e21d4a026c7a711e6195c02644df8c9623ea026c7a3109608fc0d287b3060215742d187b71156192c47d831901ce220403682590bf6194447c893b0e26137c2c285890c7e11cc477804d0d761b7c3a581e304fa149400680d30c2101361648259034a1bac364820d0412013402481ef03da040c66c862116e616ec33b87468207040c082865e8f67194447c864b11f624ec38987b30b12279444047b38f46212c389868d0b8e1e9e14a882c899f17041d084cc87870f0c26747a38f121d4c65487938f2623e42de85b5183a0be431884af0cae1e223c9c6510f130a6447b476b873a0e842df476586d22c0a3b1c46509851d6625786308ea7194447c474982de060c03547138c62048c389474588e610aa3a1c3d10c1d1cf6170873b82f60cca39bc251001e267c6c747358c2e258a398c47f0c8507a62398642807f00fc0f444438af20a3c4408443170623ba221c7eb02be33e4221872f11f232f46f1472f85a6378a38dc5150e851c5e22488ee89bf137c3184713895e3072388c4ad12510e6605083988e172e845c78b7c8dff1bfc39d4703869a1bdc2a946f38b6a33ca378cc1f07be2d74261847b07451af61db860e8d4b003c12982670d9e255c61084f3155e37945e48303087701cc0b141e787ee10ec206407180e2079a299c0710a6501d60388074822701c408946a380e2271a047c071011d1a260388b8087bb01c41ee400b80e2002a342c07117f519e60388e328cd301c443f408380e2020a332c071187d197e038893e839701c40e5401b80e2006a308c0710c2117a603885e88a3f01c428f410980e2042232dc07112a118960388b6e8bff01c45ec430f80e20c3a2f5c07118a1058e03881628bbb01c4614430b80e20c2a061c071018516ee03889968b7301c439b44a980e212a22d4c07117fd0e6e038839a8b4f01c432d45a580e21bca2ccc0710d11164e038868480bb01c402e457f80e22eea2b9c07116f1154e03887128a6b01c4332453180e22ada295c0710cf1146e03889528a1f02a44f580648a1b35ac47b450988a2182a283c0a9193a09aa1eac33109810f4e4068b8b0fad0e6611f81a1193a017a1a8c3ef03060092186c5bb073101e623884c080e301e4038865111cd021e26c8087098504a6233850480e30934094886300e20a6432588e28513119c319407185120934094886305e201c4475893b08e62d1c28342898cae01e2038c3d311c601c412688d30c0604a443183510fce110c144829b10fa0c34414435186a20f4e32b8070861b071c1864079849a04a403c886280e30934094886300e201e614c88e280e3234c03c88bb0a1a01c4126812910c610dc21e8449119e14243f34071849a180c1ea83d300e21d543ac89d50d5a32ac467838107be24a431684151a4e236a286c551049901c6038824c80f309342ab88d300f21dc405d40798c0601e2285c3df134d142605b83df0831141e31881230a0b12bc1d1450388e618fa280c3df0c6113fe23e81810981079e16481e689fb181c29541cb8c0a072a27dc6051c6d056e0d0815a89ef067428244ef8b4637da275c1a9184d0ade1c082b68177180c05d416188b20582274c5a3156113962fe855289c30a9c5d444df87be1d12266c4ef0999137627784e8804b143401244db8a16009226cc5090049130e28380248983143c012417f82fe00920c1c183004905a60b4802482db05b4012416f82de009225fc4d9004912c62588024895f12bc01244ad895a00920c0c1810049117e22f802488d311a4012446588ca009223ec47d004912f6281802487db0fb401244bb8a0200921f7c3ef004912e627f8024890f13f4012448589be009223fc4e1004911ee26d802488e7137401244718972))))) (q (q (q (ReplayFast.packedGroup 6 0xd5c0a6883f028217ec50b87fd07f6182c3be897f128e02843ed80b707be189e32b81408b170e0438845158b162122077c75911cd004e1a68013001a03ba275c431143510ee21d80b509d6106223bc141142e233a21dc477108a10ec275c14109921c2c21a40b3816620f44db80b50122207428a814d107e05044258ab51c721b3c21b844d087a11442758957109a21143bf8369018210b4239870c8c2b039c5534553852a2072296c6b30a6910ee0a088cf016f05042b48357087618c416080b7083910ee21d88510aa614b431a455386ae05042b482c10aa602de0a0814d107e17ec04880b7107a25a44a345538282106432b8408887705042b48357029a20fc2fd86310582269c316883d0b2a182c3be877312fe27544a380911c350d5e1b88141086e111422e8457109a1f6c2a9852f10ae321c20a83570f46239c25f80870875154e0a0845707be234a1fdc5570281097630986150aa500461fd88910cc90026004801103bd023612e808c8a5f19440a0415588fe0552221c93910890a6e2fd8559126505360a0870d05360a1c41e828d0fb602a4145881d08860504461877d0ee625fc2978851165215946ad826d125e1654313814d10ad14be46d81410cae194442b89790a5e18ba46dc8c305820a6c143883d051a1f6c05484430efa1b644bf8c1710820b8c1708857094a1ff2461c287107a003c14687db051620740a0829b1186019243cc56f10f11d7e32688588e1b192c42c44438536050422a84428a2b1454428429b8e1a0a6a2abc5630aae1d7a386c70d11af21643c6c64b02811c36145878d06320504425870d1082233c1718dec8e1b2074386858f13c91c3612981410ad6212446984b318fa18c42e082c10a5a1c32469c141119f194442b48558b3e384a3c6c8551095036e18c81e915e60b843c6828d01b521560a086570ca211c442b89fd183e140442882c105c6157442082530e1b003c20e8415012210dc554470b8ca6215a2bcc4c50c59156e22f84148a6715740a0452f88f6239a221c28d0fb5065e5be870d12fe202436080350ada1c2c4f481df0486025432d4141832e215c32a814087cb196c04a85730da10ece0e387d48443118c1d941a78942028c6894197832e20f414c8854832f21545f18855053e069c3fe82f711b6065c4288141103a08844268c0b142e212a110ca0f103a214446d83e5108a332c11043e591b621543ce83710a6608864c8884a834f236c0cb885110aa050405088d3103a283c55a86cf0dae1b544ac869d0cde25246538e3b108a21342b88a4714c617645ed419790aa0a7c42a852f11b60f9441f885511c61ff40a080e30f3a02840cb8dd508862ecc22784a1109a002c62c4197903a20fc46d80a10282210c4228ca70d2a1a6c4ab866f189a116401a8251001e156c0e38b2714c231a40d88221032e069c3e6853087cb0a3c42a41418282313442a83e5076e212c0a088d3103a236c463884510a2332c297c29910790f96297885507ca215c0a088c7108a234c40e88db0a820a64428883d119e332c280884a8a5f21541f288571b2621040a088d3103a236c317862d0f460b041788493109620f4054825317161b5c3938c59109a0f442b88541162e21120a0c85507ca215c46d852f086e0f441db884d10960fdc0a08d93108218bc31682c105e2124c6fc883c85370a1c41e414190aa2f8c2ca88550a5e0edc42582d9108a0f44426843707ca215c46d80cd1a5e338c0a0881d0e66214414d897f11ce20f42578b951a5114be42a83e510ae0a3c41f860511b6183c2a3829f0532207441e81c704a2235c4288579108a03d463a8035109a14bc47648e78b623452297c7a30b6e14ba46bc855053e20740e388db0a3a235c42280f518ea239a46bc855053e207414c883d035214741f2885711b61e741b881131096140446b87a291d7002c38343e590aa236c14f828f0532207441f883d07ca0f4416c83b7109a211442588e5162d0f9642a828f107e0a6441e8251053e2074475854707ca21142bc839310a2192469e885919221d1a476c84b0152114c5a943e590aa236c147829f103a20fc14c88eb0a8e23b4472884d06e20f9407a8cd491db20741b8883d10a2283c665884b10a2167c41e88ed0ffa02844a68ab491db05ec21a83bb882a31cc1dd84c091d7183c42a48e7909a214446d80e310aa0a3c14c8ce7107a332c42548e59a5e313246dc8db0fb5238e17b8631024618bc25b8bf891bf147450780748a5f16c429788490966105246dc2a110a9235e467881d11a70a7c42a48cf8b2a0b0459488d3119e1b544a481d910a1234e17b87fc919f21444fd883f1652215413680a105261f6a463c2d90f35230e2b285590ebd22ee02480470107096404148b3852a20da457c45f085522ae21f85ad1a2d228614588368e731b544a485208d5311ec25784da8bdf198c35485a50e710ac608281010b750aae15585ef056121f6129887c86b7094c1ad489d8c92245a44ac64f1035020e6728082910b221448348898caa21ca442cd0311fd21fe24584dc90fb0b0c687486f9aca21ae32587b490cb2454431c64b1231214e32b8a10909f12fc472417f88be1d120b6c17f02da01aa423c3ef00d520d61f784c0906306842b78a5e8877102421d83d9098520a62188630902b11942a2481187fe0344212443b88ee) (q (ReplayFast.packedGroup 6 0x18cc24984311522098c03e40ef88a2158c670860a817b117449c409f800621140a0845d11a6023c05b82c1029a20fc2fd88e313222144425812d107a02a44ff408f8282027c2978857011e20f414b87db0cae061a047c09f10961ff405781410cae000c422852f10ae0504228814d107e17ec04789ff10a1027e3fe8141016e0b0404f88570167195c280409f816e0b4c41e8553016e0b4c41e82970fb60504001884506ae053441f85fb0ed21df433a8653013e30644e0809101820334426845f085e106c427899a813f210c0a0814d107e02dc001884506ae0b4c41e82970fb6194c2fd87690efa1b0433a8035013e03ac06080cd109a117c21784730c8d027e01a82c10122027c090827101da064c2b988788007000c469408f816e0b040774003816e0b0431380030a6603bc42840038c4e0504001884d017a212c047883d0166124c2188be70ff903ce31f8641063a137205ec08f107a02dc16081410a02193442c862f142e18c409187fd09660b14424813f1081023e001884d052e1f6c1fd814d107e212c0c383f7025a34ec3fe40038a5e215c047883d025a000c230852f10ae023c41e8465016e0b0449d89a701e6048c28e84ce811f000c23280b70582050404787fd058a2104326853d10b1023e0018461109611b43ed8465086e14bc42b80b70582023c2658630811f14bc42b88e310a2053441f8251028217ec421879d011e124c25b88490b0a02f42a5836c817b25dc05480650a1e1dcc0cf89431bd6355c24e865e811f14bc05988568007234c05b82c10c5e16540a0825b1096000c3fe80bd0fb603cc111854b029a20fc2fd80650ee62754291852106960d1c4a1877102d620740518455016e210c3ce8295107a09440cf822b178610341e48499011e2162115c141029a20fc2fd80650ee225641b888430f3a17a2111c0bd029a088a0b5c25b1096000c3fe80bd0fb603cc051814108aa053441f83710bf6159471c822b00ca20f43be81870cea057c0b580e881e702dc160814101e6214205ec0030ffa02dc05e8841058a0a5c41e424786da13d431740bd800602dc1608141017a03ce32b80ee817b02dc160862f0246388c68f40b3972a02da001c0b7058235240a6883f0282096c096883d04a2238c428884b0bf602cc3ed80bd0006030413e89570ee2157403240bd829a20fc0a088e310a2096c096883d109602a422a8e39103a02dc1608301017a10c40bd84d90666121411c40bd82821d7c180814d107e0504471885104b604b441e884b0152115471c881d016e0b042fd85330c86190471484e70b861dc43be823912b219d4199815702ce03a41e385ce80070504001865702f5000e05987db016e0b04414814d107e0504471885104b604b441e884b0152115471c881d04a202dc16085fb1086193442c85331c52143c3b881b312ae15140e5806d01ce000c12383328167096c096883d109602f4079829d02e6053441f814111c6214405b82c10bf6207450780b30aca29fc07e8849007a016409a8431089a193c30588590efa039c36082be81e702f40b9814d107e04b441e88e310a202dc160830106660a7411b881d0c5e16545688544817b02dc16080f314fe02f4424425b88ee1ff405b825b10820b34162885707f620f212dc7fd04f220f412d82dd11ad09e605b82c105a6215c31883430c5d096e12d83c911ad096e0a68297131215143ed87fd083e0dc441f814110861e7414a825b103902de3c6814d107e050413c883d04a202dc42585fb10b2110c426843d07ee14bc42b8515108a155c3fe80af117a34fc56b893509261dcc305853310a218b42a888e70b9e043423d87490afb0fbc26d455784f220f40a080b71096110c426843d029a20fc297885711c6214458c881d04a217ec2ae860b053a1df46da87da8a2b110c426852f10ae189c28a87fd05ee20a228ac0b71096050421e814d107e09e441e85fb0aad110e42c814d107e050413c883d016e212c2fd852f10ae110c42284510a2a1ff42abc8bd126a1dcc2ab860a8a2b145440e814104f220f405b884b11c60a744288e0f0fb514560a080b7109611440a6883f04f220f42fd876916321df4428897f11c622f43fe44438282104e32b83c988ca11cc0f4835101cd09e646980b70826189c0c3412d934e12dc265812d1091061e0a0884b08aa053441f82f10bf603bc428862f0b2a110c17880ef10a2053441f884b06e214542be82f101de21440a0862f0b2a0a5440e8565029a20fc2fd80650ee6275460484551892250c3be86750ee2255c1b8851510861e740c38301134e124c1e48431095e355c42487fd0cba1a340518c19061621620c3c5650bf6186c13e82790d621eac0e18193030e1aea2bec0c1019a205442645158456154a077c0ef0c5d08ae0a0814d107e17ec2ac80650efa1b043b889590e56255c3b9845510861e746248a470456170c066876d1b2a1344180863b0c8a2162209c2970fb5096e658815f08b617ec2be87710efa255c4ac86750d8231bc115c5650bf6071c5238bb71b1a0d8c37d861b0cba096c115819904fe104c37e40b7816e20f40a088cf07f70bc44d3893b0687048c2598514816f05043c68859016e0fec469865707020f7c3d18e230c6a0c6c1a182b68c6b1d2426c84c108fe211a1fdc141119e050432b87a30b16239a05bc8d3108a) (ReplayFast.packedGroup 6 0x96430380cd184229dc13f898f0b2606fc399872d19be19d44ea8a0703b102160d3886108d611d42bd829f10d2180c43383f70c12207c04285c304620a3c42d80cd038e25ec3ff811f11460c5c1708a8b057a190c24784dc823f096413f86dd0dc21a44680886d15ee34744394085903e21a443383f7074a2174042886d0446033412c84fb0b8e185c001811f10e502161d2885d103e180c071828f10b603340e3825904fe1b8c3568c110109069e0ee81a710da0a7c40f81d3847e000c4e58888834f0774115829f103e00d411f800303a6145c02188670caa21cc17a863102460a12021c0030caa069c43987ff186e010c70b863083a70774115829f103e08fc001803503a6118c61988670caa069c43987ff0922010c5e741d3853e0dc41b5860d03a508ae11581dc84b70c0418b827d04b22172115c65510e6047c001823f037907760de83e3086e15b401a81dd10da096c3b0822b0dd233041c188690682118c433425b83ba21b401a856d07c610dc32a887302ce096c433834107063184382425b88c6059c2f285c301e60e741d084b30b5e31f2115c1dd10da00d42b683e3086e1d9c3b086c10dd20e0c1a0886708c61954439822b096613140798517179d08ae01a863105ea2d8c00141dd989a07743b086e916fa0d84434846310ce08ac12d888884c70c0418c831710b60976621885c84b71d843748b7d06c221a412d8bd10f5a138c18d864284b71d9c33a862f05ee2a743ff41dd8ada0f8c21b81dd10ce08ac2e185e50caa1654439862f0c5a0bdc24987ff02be31342c084cd073e0e1c18d864309a213e434c8a9c845731341d2885d13ca216c12c81c703621adc4ab85d683bb0774444422393ca216a0eec46310d215b41f181dd0bca170c4f288e510b5077660f859518fa2e4a0e5cbd10f45064e147885b00c60dc43ee80f51a5e1c4c43441878abe21cc0c3843707a20edc434886707ee0d040c98493095e119c2058bcf0e4a059c24889490a4a000c14f81a5103d064e0c383b710ce0f4443483f707ae1f7421b88730326103c392829f1292207c0db819f9406000a0c9c0a31721061e43982a10fba061c0cf8193037b0a7c40f419f85ea14020c9c03507be157c00185a3047e06945b186b913aa32620c3c87310ce061c318887310ce0a843ee82f500060a7c40f8035047e2a620c3c2a10fba114c1a08873092610c425784670ffe2f3c0518167092210440018725129215340db80bf103d05e626c84c3010e0cc438c83d882eb08dc11f833300d30b7c001406390c2018c547886c80c70a7c40f8c55051e216c031887300d221d408f85c70005047e17a8491024618c42c08bce80d3071c30487e90eb61b943608c531bce228c00182e916f612440918bcf0c9e12ba031c29f103e3154147885b0b8e000c2cf855505421f74304806310ce01a44ea85210676047c45182df03ba35fa08fc7830c46185c20a84930c52195421a84e080d31e843aa87e900d1018e14f881f18aa0a3c42d85c705421f7443087a100c6192408f806980d221d2031c64900c621d208fc64910ea05d4227843f079221a2034c555038e181436e87550d72291c2e587cd0b861bf471a40638006124c24f84a50c6a1ffc61b806300d205ec08f41758aaa167c4ea8521068e302462487831286171c42f87a11aae1984376825d0caa18a41e48869019a0fdc67e84fb04b20b5a042c7dd010a1db4433403f807e0a7c40b416b85820bd46c3800282cf16542d1862f029b0bd4001403f94ae204c220877d12fe00fc17882f50ffe38b4001403f90260534145880108821df44bf87710c96206c14e87d70ee6250c4ab82590bf6157440287951c5a0c4c001824902d62034287819302ce01f40ab880706660c04073827b00da06f40e583cb007d059e2fd80a908821df422a867502ce201c07480cd0826203a0b5c631092223620b3c4410ee6250c3be897f100a1e5403e80b31019053614a87fe82832b142fa413f814205c2096c2df05ea229206dc16902f102f600784aa816f15740474061942e02f445f8003025a018414f88f70c960bdc05b88f30aba000c2d188fb0b9e195c17b80b711e6000c0268867035e003c2188635086e2a82030c00305ee02dc47985a3009a219c0d788bf0f6e20b42b0813f11f6173c0b3861500c2050447b865708620f2431a83ef02ea23bc21b87eb0f5613bc1d782c311020db406d889882830bdc46385710c62048c317887f096e2d1c60e413f917e192c47b864f118d04be335872c825b0bdc05b88f3009a219c68d875112fe38b444c812d105a171c4408321051e23ec32588f6825b013443382f7016e23cc68d89d50ee61524007829f11ee0a7432586570c161fac47d8449079223ba077ca650ee502f650b8003017a20b417b80ef016e000c479804d10ce0bdc5f786d514e6031c5bd8d93024610c42e085890c9e1b7a077c82d009a219c47b856f001e0bdc077860b0c62115c21840ef8efa25fc53988991442195c21840bd853e02f414a8866817b23dc00782f7053a1fac50a84b70996307469188f316821dcc4ea81af0ac604ba05bc631189618bc25b8dd0813f2284445408f835e149203ec45d0a3e02f2001c09f0fb6000c469808f0876212c14b883d0282211422880b70582053441f85fb11c6214454185630c161dcc4a180ef0b2a))) (q (q (ReplayFast.packedGroup 6 0x192c3f083a50ff1098e21887d70252124400182cf07be33e43f58493017e364c10d87e0845711cc4bc421b84a61fd400782670dae24d4393877304361fb411587e504b715a4284422b8fea0f244f741dd99520be431885b50251074e274894b1c5902fe05f87f104460bc43ee82f500060b04147829f0fbe31340e987d8817f07740cf81dd017e0edc1e887ed05b21f943f589a70c621f7417b81af0fae33e435a41dd817e0edc3f582d90fca0d041e887ed07ee10dc2498129081612443928003129206dc14f87d8817f077411187f10456231c05f87e505321f745a2825b08620f7c09487d70fd612440b38cf9152a000c4a5817084b70774318422b83ba18c40ee82230fe20a3c3ef843107be04a43eb8491000608ac14c87dc8457094467c81af1a360b3c55542238c62348c09441dd85ea000c17887dd051e0b8c3f082c10fbe0a7c3ec81a103a615043f885a3072e38b20e9c1c70aaa07460c886b9126a2bea0e5c30312ae1b9c3bb8225055506f623e8350836b17dc50641658b321aac0b241a7819a337c0e84119896204620d1c4650049065625784671959064e0e3824c830f158406688ad038e061c35b86cf0f9a1f9c0ca85310332077c0728ab50325065606681870d6e071c11d8cc703270a644344187819a256452385c3038e1474442856112ae1824320833d04b20c5c45140438532010a0bcc605167504862f188cb107237542bb8b75122d047e6a787f2823304642338d84823323a4218880a81e711f40318871079221a4090822d0c6a0f7c233886701e610f42a881190ee2256408f412188fa060409085d102f20f7c26084d907d211ec5e7417983020484119828d10b60ccc171885d04b20a7440f82f5000608fc23e85cf038e018c438855107923904434837110be1e8443385c7087a0fdc08c8cf70ee21df43b981a3032a255c360894304fe368406080d10056199c07e86f9012206d4331834e824311f431a8467095e163c5e7411f88fa170c116863508ce12bc0798bcf051a0a74197885b103e348c6f0411980c621c41e48e410c1503ce3a48517179e1aa41f7810c81db09641838a40800b10dc031887108b61124434845510ce117443080ed000a0f7c316859510d2046443a8dad10da03cc20a833b06be36e4290874712b232fa002c42b097e001415b411987be1054239842b070a130a076c06310e21174430844910d2116c07683c910e903ce031855d10e103ae1718500814f0704597406381d63134031804310ea029c07940eb814e018c021887501d603ce4368649030d03ae15087dd00c60dc407a80eb10ce0a3c42d829f103e34bc110886881d7010c43a80eb01db192443940eb80c60a843ee80a701d60f44434829f103e34bc08f40eb853e010c43a80a7051e216c15087dd0b9217f4031881f1a5e21a407584d1097e2f446c9885d0c3a0c1c629878f0c7903ae053804310ea018c15087dd051e216c40f8d2f10d200d4229837101ea05e4216843101821ffc52580a31181029e021864f10e9018e021887500c6218432782d8802300d42b384530682316c1c18705128627546248010810b307c1ef86f103960f6423d80868087010c15087dc8087038c0428063014e21a4075845907c6183c2a3829f103e00d4076822110ce03cc436834107061c144ea804281e7021403180eb051e0a7c40f860f0a8e216c2a0851302321adc35f895704c603ca08cc1c7006a074c0f040f381c6021403180a710d203ac076822110ce0a7c40f869d153a07743ff40ed810a018c075829f103e183c1b880f50a8211e422c835f16fa1ba439f870513aa21b41b883e30c7e134402188671112285c64387ff092638f2021c0350caa06dc43980030922010a075c0a710d211cc32180e7010a060c0128087077a0c6431f80e30c1e0a7c40f819308f2145c38d8bce814f02140318371088e029c433828f0c1e216c2a3829f019a181c40f80351a5e1504079865501d610d40de832704b61b6c0d340eb9a5e00d430380cd088e1ffc11180eb01da046409081bd06020c5c12d885d0dba096430b8d38837b173c3468643037a11fc23d806b07da2f3a111cd2f006a181c06684470d2a1a6c4ab868f04b6088c1c1833b0c8606f4243841484470f840dec68d0b9e190c3a4847b098211c45e741a781d603b404881571b5d03ce0428063014e0a3c42d829f103e34bc2a0886d10ce107c1b88873030e34c4079851714262f3a053c08500c6111c1fb828f10b603340d3854110da157c1a0829f103e00d463180a30ffe029c439818705ee0f8c318849318b5029e2238655014d069e147885b010a069c0314085810a047e147885a810b02141e8886905b221840de886d023e061a0dec29f11ca207a08fc08507a221a416c8861023e069e69781bc823f02141e8886905b221841db8867086e0a7c40f8c4d10da029e1a0855f0c0e03341fb885f0f4200d463180a7012e028c3ff817b07120d041fb840b0926128c33287470e9e1cac3538425070613441f084da810b10dc0d3886108ea11ac4348085051e047a0eec88905ee0774318411f989a0db442d8607019a219c1fb885f0f4221b432a8873053e059c40f85610446217408f87290e661d44498842518120d9437d84f119be316208fc0cd0cea1b946a7811e84470c5c1718b7b03bb048c3908bce823f) (ReplayFast.packedGroup 6 0x6bc21587070be21dbc686442b835e16b425a8724884302a435242d585aa22aa20dc1a10835107e16082f7165a200220dc15f059e2ab220ac1930eed104e16384118532018a0e0c1c90382208207bc0f7098100262a780210f220022089c44707ee23aa010c0a91a8200840d48112837706ec10e440f81421cba205c8ff165a1fc21fdc5fb12b90f5e32a888c878f201c3cf87d687870db41dec47107450ebe3c189d50b3e32e430b82cd137618a21cec3411af10e463248838817f20ec466888f01ea34bc0a98906800702fc001421f843e000a1a9c353000508161028614871308147114061840a0182123c205048d0e1e10288de825b04b40014385840a342a1b0c6f300050d5e654800286ab32cc001434f8f26000a01dc03b0005015602a800286871244001433d8e3e000a194cbeb00050c7e59080028627272c001412b8256000a187cb1f00050bfe1028ae685fb2c5400142f99512000a17ac31f0005014602880028423084400141f783ee000a107c20f000507fe0ff800285e716d400142ed840a1702174c2fd00050926124800280b3081402c424f840a093a10cc21900050b9e2de8002843b087400142df840a0bfa125c24b00050b76179800285af0b9c00142bf85da000a155c62517850a460188c1a812f025c56f428588d2136213cc233070d09c61fb80a304b20b146f18e43179205740ac830318be14aa131c0a3153d09760078ac5048b24dc032422387ee336a0aac155047107e64dc8002828b07e40014143828a050a109c213000507360e687de843717240174005800a1f7210bc50111e5077629f8a1483731f5c066880e817f04ac63340bb82461ef2017c0bf052e02ec05f8657005e11a40e385590bf606e437086910a760d7c325874510e906e605d8657005e06e43258874837307a4180831704b903ce07a842c817707740e380bb148e331c3aa85e11ad902ee328864b038e15640ee8191000609440178657017e11a40c080bb124a245c23984d9004a16041de88e90b6606e40f4863f01ce08c40448216817702144dc891903d211cc073831b065618fc012808104621eb410c402f8cae02fc0e385590ca20a1416b802f052e21a4128808501761adc4ac8a47044623fa05dc191198e0aaa042c2f504c60a44001402f8c960b5c32b80bf052e0b7c01783df0a020bd4001821b04f221d44948084805f02fc14b82df0cae060416b85590bf60a14017864b01c6071c05d80f304f2000c138800905ba231448c88f30602099c31a8245057e0cca138c27100e909e60ee81c70436379c43640f3817e0a5c16b865701e626e431881231a46000c257821b179d03ce16b85fb0ab2071c05f82970176192c32b8327057e086c43a827901e6190216fc1dd05ae15642fd8285005e195c05f80e3038e11f413c80bb0322002400189cb118907760e3855903ba1ada16bc651017e241416b800304360a6e14b88728437071c2ac85fb03221adc14d821a85af02fc32b86510302192c49289050ab217ec10a81c7040a0a5c05d82bf05be0b5c19942df82560cac39842858ca2195c05f81c70ab217ec11f82df050a02ec482428586e21564142829704f10a16001855901760aac17a850103520a1216fc23f000608dc3258651042a195c05f855903020afc1998301052e0b5c4dc850105ba21a4138886685bb194405f80e30ab217ec1288b2718ee255c01087710012182c155843d11e50b5e0c080e30f9e232c492887308fa039c18d800907de06f401e808b0c6a245c23d839100a20d541e142bf8006194405f80e30ab20bd417687cf10e600245fb42ab8006241447089c28537255c4ac87d5084214ea004c1c7148e06a43ad897f0dca1b040048ab4850b27c4477427990d2218405dc361131602ea138c43d0535099e249843117ce204a03ac04d10cd0026004807484c70b0417a8971000502fe06a80be843715642fd89f481b311c447440bf817e194432b85590436291c2e3829b01b2000c22e864b043e232c48283c910d5087e22a82f50a0223bc47d83c90e29086e2ac85fb122e31943ad895912fe1dc403288f307be036447f87c10122269c4368b95128d03664ac87710bf6036205fc0bf04e618240ea82a4817f02fc4f641dd92b225d205fc299017e1fd20e6c0bf051e1fd20e5c2f9000502fe32b8036815b19ec01c8593043e2b4a01bc03705e2072c00182710ff200dc05f87f5044618bc318850110521fc42ca849302521fac3eb8589061e27943ef85fb0aba1e443f181a5047e019c2e387e5079218fc3f68b4b09a22a7c3058cf7015a1dc40df872b09f9072e0ee8037806e1f720d6c4bf09b1043623d8978806f086c316821b017e1fd400787910fc6098c16082f705c60bd43eb87e10006094c13887f9050a1fc42db85b104f20e8c3b8877d0ef611ec086895712fe1a9c4bc817d04ce29c43ef81ad0336024467c80990f82311452e8ac30cba1fb43f287b9067603fc33d86b1006e072c1b081cd15c50a1617a8003058205ac27785cf086e1d2431a84d908e61ee213cc21b04c609c43fc80bf0fea003c2db85b1074611ec086860b086e1364261808706520f640f4892916961faa086c47b0aa215a42e787e50e9215f40864271817e192c3fa42638c62086e05f87f5092610c41ef81290fae1fac2488cf900060b3c13185890436)) (q (ReplayFast.packedGroup 6 0x3c1f8828d062201a400087f905fa21bc2b583130a02182c48c88fb0efa1dcc4bf8675128627546248012837308f442986090caa24940a68313007606e448c423d861e08f400086550cae249417b8a170c5e18c40dc87c70b622462187c23d00020a3c0ee886e847b08f414687f8847b08f4147886e847b065c43a80a100be24d43b986d512920e6446682cf0342003c31181ff1246214c2b5860b00ca112447d890707be1e8c6d685950162246211dc0a1000102b632e80ac83ff065c43a822f073223320fcc2d3094a02bc1f541b991f6248c0cb88750c460a343fc8ccb0fdd004e0cb8875014215ac45c87d30352225c13482550f2e148c29386670b2a1a142d086f9090634b414481b9194e116c0af8012837311340578494833308fc0d0844a832f30f448c8199050e223c0dc892505e218bc091819705d906e632881b8833307e40cc80010372182442984ea83330a1c0ff88a7052e1fe414a883b0372159445c87d3111e2a6c11d88fb00ca115405187710efa1dcc62489570cea250c4ea8a771842306424486a30b2606642d4423b83f20afc01d41ff83f20afc22b81b9050e2a6c44782970ff20a5441d82bf0aca019422a80a30ee21df43b98c4912ae19d44a18c1904760ae40ff8657039e1d64696423b860218946648630844305ec000420187021ea20fcc7b50371073e233835483730a6449141978c5e0bcc6918919052a20ec2e3836c82fb1fdc4828dcd114905d637a8823052a2172059c6f5035205f2004c29d135d000600488170002295a01fc12b06650006000880d007e1ffc004881705e202ca01fc009102e035440984410ee6275411e8009102e00fc40c8657029a000420f403f81aa00fc3c087fb0012205c409844110aa1dca0b1c23b039d00fe06a803f1006002440b864b0ca2206c0fd881882c30ff425483a906f9032e18b87490c860c3c23f812a80030004126408d87d21302000c009102e295c20080cb100602343ff82530012205c0008313058611043be897f07a629c414e87fa811b0004004881705e2023431840cb8012205c00082e316f6023669181230f7e202a000c8130012205c04687fb007e11043b989d50196000414a81af0ffd032e004881702ce28da000c7fb10060a2c4008009102e11043b889590bee032c68081c90e1e0924004881710060a2c400829d0fae11043be867512fe115431188050f2a0c3c14a81570ffe02a469481b301d20b6c06280008197170c2e483a5103502364098009102e152c2fb88050f2a032c40081c7005e171c22085c50ee21df43b9895712b21b044a189d5188e054c0d481990ffe0d5c4d3859505ce0bcc249854d0a42202c19c8347090612bc32f844d011a10320a9c02f1c4a28da065c0cb051a1f5a065c1d50012205c409854b0bee1154305877313aa37f40a6870f0012205c409854b0bee0c8414388030ffe094c3c0850e810b071c042400985420022063c23302d9010e4a484e880130a3c14c829f0ff61f5c0218153101a15dc4038035018e204c2b08801001220143ca80630f02058c065873703720324247835f032d032e0ba88971012116401a81bf0cce1c04065869b1872065c32d8367019a0582065c1751012225c0df86670e0211641f1800f006a1584337868f12922b4c537838317da090c1b3833f0cb617fc065417588b20f8c01a85610dae1b5434e86a70cde30e41c18d8f15a60d1412183e482c70a7c3c08251001e1fec2bb8807006a204c2b0880507ea0edc40c859f02c61b3c36a89570cde25246c78ad319d6090c1a284770bba11c425683010d1a202a0b1c25113f6295459f89cf0b9e11fc3a4812b061d054e14f87fb018e204c2b080431002002431b87d7100a0a6403180a90f02332c55a88070d9e1b5c36a857112ae1cac34e87271292203c0c7876d17da0fdc21f8c0b027617ba063cc4d00870024021880100120a7c3fd81530922031c40c8631024616044058d230686171c40940c7818e2004128829f0ff62cfc0b18dcf1025058e4008251053e1fec0e382010fae1e540fc8221100e0f1c07a8c7f006a05d4406823b048602a4229865518d22b340648162892300244008153018e094416083270922204c110864289230b0414f87fb02d6362c2cf88188443200414f87fb03f2201c1e3817508e6195411f8313103107e63eb87951baa2ecc4068421101d05d64008251053e1fec0e387d706e21e7c0d880f50d72088449a83d282a70a7c3fd8555062e1ec4171833100d220640ba8b0e80130a7c3fd828f03f200241e380f5112a0f440a9448f900e1f5c14f87fb1026339c665880c8013206c147880103f20a6403180090c922062004c29f0ff6071c2e487d70c9e00244098dd517660c4c40681b903422e9a004c37104a20a7c3fd800902d6107e280880c83f30a3c400829900c609443eb829f0ff6123c40680a90922201c24e88190ae2231c4078c0b09e6107c4098269034207e224ec6491035124614f87fb1996293a247c81b0532018c3eb829f0ff615dc4038035189a192440c864f07eb204c403829f0ff60edc1ef8d3116f6031c1fa82f905e60b9c4054477806a201419d83450ab6105c2b9880f0122111c368446d8a460764235c55f104d1186268845d9bbe34a222bc03b11f5110e05080cd006a1b4221dc2d90c1d10ae2d683410152) (ReplayFast.packedGroup 6 0x23cc12d800104ce09cc0ea860903d2140c239823301b6136423482a484b721b42fd88bd126a1dcc305825b070d099e436856b0c1210c41ef8467095e000447983a3117a099c36788ff12ae21940f487c506cd098e17889a70862098c0004387918a10f41e488fe84c71404479856b016218c4317812309260bb42c483870006140c47f826317ce1fc414b886c870f02c4317812305da086c1b641db8bda17c41648127055a011c0f781ed0a61062e0d281ef04be30240c581db04110e0e09a800086fb15843f8435d96c22bd430c42dd80020b740984357827e074210fc2cb1145046608c800082ff0b4457d40e781ce192c00140e788b610dc10f847306ae1c540bf80f506ce0d7404384d901ce1d2428c864486cf145c281435788b60f2410fc35708b618dc224843701c60c4c3dc889b06ce0014129837d0c6a19444828501043e173c1608d8711fe307c2c583ce86fb1124189845b06f90d9e224831308b60d9c1bec3df17190d9e22489a717190d7625683bc86af116c224831703d20c4c18b81e901d62e3219ec1450e920cf20f9c56b0ead05ee16c88c7151e21f444341558fb231343f587f10ac207e206ec1e90e7a03740aa82a4820b0ab415781f3020a05ea142c4bf05090d1607c84c0867f128c2d58628862b1c540cb860b0efa1dcc4bf89d5062a219c02f882c862b0c541678afd14b50c566ae886c8627115438b424590ce22041908946832f028c05088668293091452d40178d42148c00b83ff032d03c6257862c81bf052407887c101bd0c3e2a5855910650bae42d888110f62084703845110610ac642d88811106381c649843d14bd08f62ce85228477028c244422f87be19da113c2ad19b207b415841ff85820bdc11d894683bb06bc2fc84491bea1eac2878320803302a421f83f700322b5a0e8c06310e1046608b8118839f21cc6578838835b06b4446417982f21ada0dbc8391a0e20ca0d8c00f182906b65688838817302e4000419d877e0bb20cbc19d0cc106364bf835a82f70e6c36340f3835206dc3a8897f04ca089c16080bf9052000205dc58716fd02d617383a281630534030c343039e1414318403b838e0c840e84013816a0002001c0bb000620ec2b08555158d000e00188fb002602c43fc80611246065c43a8655124a08bc14f8a17119a20ec00083990075004e03089230fa2018449182a103aa0184491800311f60edc307817b031a004c1b88dd501e62462009c7f900c2248c1db801304e602fa0c6c19710ea06340308923076e004c2a08a2c832306a46bb417b80c2248c4928501142e0a8414f814d00021fe40ff883a82a30b7400040f380c2248c2cf819710ea0634466801304a229d46c583928007000c3fc80b180c20a84491400380c2248c0cb88750026094405480b10002000c32a8925061e0bdc31788cd0c6216543e382f31a4624641a081af0e7209a2001c0b10002000c0ee892480070184491829f0026065c43a818d1a521b544a4866f0d9e02c4000817b00c2248c054883b000624642cf8d3d03522ebc1f588cd092615c416c890708c21362001c83b12ae05ec0308923002609cc0cb8875189a35f40e383b30602064406080cd0006241c2428bb307a203ca058c19710ea02a40308923002602c448c80bb107605440c684a51a521b5c36a866d189a1c9c3378787038e31644838bb3119a114c0d885e1004505460308923124a07fc18940bb80c20a7c49140b1832e21d40548061124602c436b86d50cda25243c387270176114c466830f124a167c0fc81a90fa102ee0cb8875015201844918151124a0c3c05d8bb1119905460cb8875031a167c1ae40bb80c21f4449140b180c2248c0cb887500262ad43e8406180c2065c43a801304a205443fc855d001e02c428781af0f6a05340d68343017618c2058c0b1067e23ea058c86b00c2168c0cb8875035e23ec2ae81ad002609441ef832112da1b544a480b080c306b40a887f90026065c43a8609001e24644378313047a23ec19080610f4600042d885b7014234b44a3858b126a23344c183f2847b05443fc860910de24640cb8875047a2dec31888a705ee0004175825c847b182443789190f4e06b6304885282a305443288925047a24641a181ac847b05443288313124906b618a88fb032e21d411e8001015e05443288925053a20ec0098e39086e113421e8907029a06040d681cf1a5906b625781ac847b0544328892505d21f220a8c19710ea054416188a7059e19444928657047905461ab8151068a24621abc29d159105460cb8875053a20ec0d0801304a2099436a866f02a10d560e38190868b065c43a829d10760684009825104ca1b544a48682862b1944492829d1076038c009819710ea1f4c20080d5123206a42b2833f064227ec36786d5126a255c33789490ee60d145358753062a0db41c381c713ce00346c74345832e21d4009829d1076035448c85650ca22494200833f064227ec36a894903521e2219fc651124a00ee0a6803a8673288c0004321859e0184000430f8c4608ba11ec0010a7e28820dcc4350001004e009883b0516223a009c88f047a06e41478923061e229c14680130ff2112410f87b2861f065c43a828f124606e411e82530f6a065c43a800f029a0a3418985010ff2246447d81a90aca143a009c19710ea0a3c49181b9047a)))) (q (q (q (ReplayFast.packedGroup 6 0x7c17982e7074625146c188f3002a245431880b10342124c245844f13b61a5c0148ca7018223140b988870c9e11820b9c26310da102c2b8838b1705032e131814d003e0bcc17383a3128a0054419828d110e021432b80da810b0a8448a40159066098c436800f11621f0c042830f04ba0c8457e80cb01521154032850f0efa1dcc2f8825504ae1b044a182690cc608fc5d089c5140a0052065c26310da0974161889f059e0c8441980850fe205cc14688870326195c131886d07fa11a406584d9043604d20c9c263010a21b40078833061e097419088ff087a182c3be86c10586227c57e82c104ea193418b8333046e064c67b427584c621b41aa80ca84bb021432b80b083b712bc0c08284833710bc1994117885e0faa042c915058220cc00f826310da021415087f1022e115c190838915fa0b3c11f8b7b0152124c1fe83f3089e0e8c497858d0d722db45d08887118a15c42ea8354822f0b0400f826310da0d0c17383a30c6202c40d0848b058a228c3278476810b2454160801f04c621b43e188ff010a115c1908389059e2dec200849307e60e8c2c68b6d110e0a843f88d830017002c62c4085922a0b0400f826310da0d0c17383a3128a18c405881a111e6123405782c50872228c3948a5912fe19d444389e91c560a845a2401f803e1e8c32b808481e30ff4225401f91e6021400f83a1073e098c4368d93068618bc316889f05860bdc249811704a602bc07887f104ba11541b78ad70c960fdc1e989a281e3098c146888701b60a744194085922a0a84131886d122a364c44f8253003e18b4249862f05ee0d0c16183a1073e1fc40cd88f3022e021407888c4810b0bdc131886d0fe20284463828f110e22f436b872718b223fc3a18c810a8e0214419419b8fe2245400f862f05ee0d0c0cd803b918a11d414788870aee1004131886d0c1e33342a3803b1065066e131886d068603c61cc829f1065007e07883a3003e15e4479409388ce098c4368401001e22f406d89350ee6024c12e860b0fe210dc2288181011a2312049c26310da179c2b483e909fe1fc413888ff026a1d8a00fc01f110e03c41d1862d08ce195c1478914803f03c41d1844d1b26227c091862d029a124c233849504c621b41628253015e22c43e188bd0d9e1b5c36a82a10dce1a7433887270fe2113c0af8029003e2f0c5e38049008e076c13a80930552066c34340f181e2193c317862d09160c9c1f5441d84561182131c263052a20ca131c287110e107448b84b30532098c48a44b38532125632b8914883b0a6420cc65112290c961e983a282ef02e420c81b9083a0e0424a410b85de07ec085812b00d605dc19942bb8caa245a085c325040a042c15d421987aa0faa02bc0570431024e18185eb0126146a258c3d5047112ae09a83ea81b312b406c44a98bce24542af88c8893f0c641f2449d892a107a187c30f0499106605c8418892b369c1c141b58b8606d20a5cb0102951246247847b1209020e18380830692089a247c5f907ee26cc3054489835e2bfa23fc135115d11ee09a800288ef0c5c1f5447384b20eaa237c9211072245c03388ca885f0c7418d806a86d710bc1b5446186320faa10fc21f1241115e45182c303a1113617b83f30c65112e17b86328887117c09a842e888312bc5bd443580a20002134c9351286290c1344431835228f467544198372106220fc0130372105a206c44715c10fd61fa86308273114c01a8139151904ee298877f027608a216fc4d107d509e6001827907d505a626c808702d201aa08bc117099904ce08b82de80af045c02b400182660002098c13100010ba6174800082d305a400043fd886200021fdc46f00010146028800082ef05dc000417382e600021fac4c900010b86170800085f70bec00042f785ee0002177c2ef00010fce2658000821f043c000410b821600021f8c63709d9000e31f800287d7190c00143e58c82000a1f1c64500050f5623f800287a7145c00143cf8ba2000a192c32500050c7618e800286370c6c00143c989c6000a1e3c51900050c5e18b800286330c64001407d801e01f2113c2c9044d0ebe2a483ae834f181c0d34271887e09c2041c2c901050f0660185ee84532f8411443bd859222ea1d5c44907f50ea62238442874f0b1c39a415b85a2056a033c5fb00cd0e9621f8d16801710fc005401f8942007a0ccc2cf03310cd619a87028043332c01040a78bfa029a1c9c2d31b6102de2d180b684bf097c27b43878c0e20421b3c45316e10b961128ad8810302041e042d797960d8417242a3876e0f5213bc00f06de0504224896884cf21b4050860b126e2342119c555111623dc0e880af0465096e1518000845711ec00140d781ae121421741e783520e5a0d0c0010c5e0bcc1738276821b02bc45081a111460d6c36b87270006096c115810d12061ad40f389150926261c316425b863202bc45081a111460d6c36b8727124212940f38df2846709440d0823f1b01007e051815f024d007600e801f0faa1e920fdc1fb0005081616b800083f7051450f41e9874e0eac292413588e6000a06ec36f0499017e050805e8197194448b82610802036c16081d50c1209cc43183170b9e07ec39d80cb0e92081406e843100fe022426080f90269036e43188f310da09442b5825b0002036c47f843d03e60ba441440db8ad6) (ReplayFast.packedGroup 6 0xf8424980108447240c0a8822104460c0401d410b862e042a10cc1e302a2088400a81d1001e021445182191072248447c802115f202a44658ab50ae21b3c36b890512ae1a74066843f184229dc11442198442054404288a303a200542cf8219026a092c04bc465012d092e16380150126092c0c8882c84970b1c0548c17074e1b54249894909b20f4429083411191086600a859f03a208840a8808511460b1c10c882d043715840c842198b3e0b1c128800f0152305c10b83a70d9e1b5c36a882f115a1eec24b84a312ae1a744a481a90ac210c453b8c21050230245f684070452031432f4217801e02a41bf842083c708440f182170fea0a3c3ef421785421202108c299040b0a5c3fa41e382a2088400a81d1001e094410287d9168a1fdc3fa87910fd615842cf80851146104c30b8b650e9a2bfc2188d8b0d9e0cfc2498497080e0d041a584030e561f9430f85b905b215c426c81e30fd908160e8815104420a8441b88f71476248445a8251001e00546b38561010a228c1638b6515fe362c21886cf0daa124c24b84070682100c3958949119216a423e86fb09b20d9426881350846240a0f1c4d1070d016e1f583e507aa016a00bc2590e56033421284290bda005c29085eb06ea0dcc023824102ba01ea0b6c2f317f9026e149882080ef12bc4f1405b88fa0f1c1e9816d00d6065441a400d8b4606942b285f9087a182c33984d30efa1dcc3bc86c11286275434981e318da1494604800d00b616a432e8499013637aa02dc67b0eba00e402d807709ad031e09a847b09b2031c1f541e1806e1fda0a4c091070504e62498490817b06a42b2834111aa02f208bc561002903f617d863081c30a4c44640cb89b203f409a8b5a812700546b0846a802b0524065801480470f54230401581c20a7c00a891708320a3c00a89170832024c01188f28127221c419809304c621b400a891705421af43f880270d9e255c102826310da00544438093122e009c36b869d014220cc4628583006a103447f847f088604d423c80c107c60c041c9402384c6221c00a891710da024c3e184a500460b6415087f1001623fc09a809786a2045a011c26310da221c0498015122e0b4c45e866d0f0e1b5433786d70e4e1a7405784a5106622c44628d6105421fc401a845302720d9c04b8c190046196c2f081e0840b15dc1d980c1019a110c47f41f3826a11da06dc0690052036c0424173843208e2049c015122e106414780928197005444e4093910e05cc0a487f10126032c0f9829f01c107ce00a89170832098c4368015122e20cc0bf86d50cde2bf435e823f0a8e2e8458785771189032e00a891708320a7c00a89170126098c43682d110662bf411f80ca83270c5c17082b881c3038448a4173802a245c15084188293005415d4093802a245c32a80e10125043e0dc840900261272070c0151ad1024e48a80e1113e005448b81510442024c1db81b909b2043c199812b0c920f52087c89f01260edc11081b90982005448b80f70c9210ba07bc1b907da0fbc639409391e60544110828f110e005448b826310da0b1c3e180f706660a8414f824b02561fc441984211a5223fc3678093090a255c2b88c5307d503de4798015122e1924180828f110e005448b826310da0b1c3e182a1053e1fc44198c170842327c36788ff0182255c1e88135164e10cc1b5842c81c3005448b820504421924042409384420f44242862109b20fec1ec4085862e00ee1f5833307aa04aa00fc3c5077e03dc20b4001821e10d400080e104220af200ac03b0cae00ec325801f010a0b8c17b814d058200ec00a81490fe2024c4798173113e0e24131886d03260dc40f988ff08f6162415b41f3801e0504367895718421cac0508253089209dc0668aaf1bc60c04181815d071e0faa0c9c26310da003c2f380e704cd024e00a809302e70a2c44340938076021417b82e3113e007c0a683890582024c7024149853a0052042c0850162098c436803b002a0a7414588870fe2003c28088f31a5224d43b9806506de091a06dc3c70e910216058826310da0b3c05f403b802a0a7c48a4029862e0f92005c0a900150056131886d001e20cc00a802915fa02143f8803b061e052447980db08b638a452f877d04a625fc44f805f0671036e131803b106621b404287f10052005406d888702e60b8c44f825303e6192c2248461026a23fa0b9c26310da00540148afd010a1fc401d830f042e0526007814881b700ec187826310da02143f8802915fa00540738c56807724546d1803b106600a448a823f010a1fc4131886d15fa005410d80db032623cc0b982f6843720cc131886d0baa35842bb8571081623ca0c9c833047e098c43687f115fa036c47983f502e7098c436805f08361b54462866f06aa15da06dc26310da094441987f1081602a42838b11118a071c2b8403b922a368c4198029122a08fc04287f104c621b457e80150196140417b83990075032e131886d04a220cc3f888f31b06141c46288c70baa3602042c0850cae00a4042826310da032c171889f061e2bf400a825314be10dc00f862b030213041c483bf1c09032e4198085002a032c14688868197195c131850101b500a600a801f04c621b4007814d05e60b9c1d1894511e6032c3f88d8300520c3c22a8065175a1b62014c83304c621b406587f1029a)) (q (ReplayFast.packedGroup 6 0xb4c1cb89fa80330044003801505420a3c14c81d1003220e40f0888d01422ad436a894900b2168c1ed83990aee232a02cc015003220e4008829903a2001c15081e101420a3c4468ab50daa19bc36789590352016404288a3058a025c2bb8e250569025e008828f0032223414c81d1001e005441c8007054207840508ab50d9e255c4ac80851146308402c85a10d7a151c0d486d512922fb433788b70f9e0edc2c188cb07522e8448286790136120c1e1408581b638440144059853207440d482a103c20284147869f1119006600a80110532074435e8547051e001c1698019014201644108785004e1b5c33880970912021204bc01500220a640e8800700320a3c02c8821004e1b544a486d70d3a1b3c4ab897f04a21e143cc882505a6003c35e8547076e0a8420084930936129c04d882f019a1f5404b868b036e070429081b3066a196430983ff0be5025e4ab80cd0faa063c0508447012e01ca04dc1350886037c26c4097801e255c6108251031e103418180330b761a241ff861e810b074416983a711460c5c034808501b600a40ab8231024a03fc15e40598532074400c80a105a600540d4826d0daa25245824019853207441698015051e0a843ef87d9168a09444fd859f1b161b542bb894908d900460038015002220dc49088f70032081404b81e30b5a069447b805911460c5c1f5856109a204d433589030e5a1db204bc0070022248447b8019040a005401888a31ace0162047c7490665016630b82cd11ee12941d286290f0e1d2c481813516a2025c4644031857e0c5c0fd87490075006641b8015005a0742008c299000e0744008883911f20a840f085df15f210ec4654011802207440038015003200c404d4019802a16b40d782cf00b2009c36a866f0d962524047882d036e12940fc8019012615c4417408f802a06bc04783990ac227140cc8d5f02b608f424d8334811f00b400a405980b20a843ec405984a200542d681af059e362c150815480230744003801111f2178c00380af0f9e20e400a8ab500b2008466580db1196228c2b8890507ee10fc2bf405985421fda008c0150022026c0e880319b4a00b60d485610b3e07e2008c1d105a600444168785094a02bc15087d900320e9c41781f3114500460e8801505a627ec36a894903522c12003c2210022001c0dc802d05de02e41c18dc5070213041f783e900b100b60038401002200540e8808f106e22d43e5892101c2222c14687f50b5a0b440d78561047e122467f8cd30d9200c401a802d041a0ed402786810dee1e5c1a6843081c300542d681d1106e09cc0bf86d51292038407182a481c31fd4204841f06762e74675408f802a00440d78007051e1af42a3808f1042223416885ad01c208fc67f8e070d9232340c9408f8442001c0dc83b709b204d435e854700220a8400a81af011e042c41c878519ad042e12886bd0a8e06bc07085a3047e171c2bb88cb159e2e82070c1b9076e1af42a382d10b5a325c218408f84a206bc00784010fb21fdc3f187ed0b4608fc2e382d102fe056c669857708621b3c36b86d50fca0dec1ba872b0d4e252411e8160800f023c10c800680df0a644454007811e004400a81d1035e001c41b892111ee222c16885ad051a01bc3fa4007811e001c04dc28f1041001e0478da503a2001c04780110bc600540d782d10b5a01be0f38a5a800f07440478011002a01bc070809b0ac2001a04dc09b0fb103863f580cb85262202037c0e103c1001e11f85ad05a206bc3a68cd319fe2ee419f86c9041a0824037800703d6013c340867d0072074c0c988a2811f004400a808f009a0a6441b82970fea032c1b88025009a240c21f83f7019a24842d681a50f9622d42b085c70216228c10f86171bf60c0c182810f047a14946048347025e28e411484970d3616ec3378290825f10fc09781a6821f096421f83f70c0e1d1c3a7872b04be187c39381a707821db2085c1930052144417f40cb802a24842d681a51192358401a839d06b1023e008801503a2023c41b892105a216b410d4023802a23246b08022811f074400a80110196023c41c88f901522fc455a408f83a2032c1288015002206bc2d6896f0daa2524085808f03b220b2047c2d9002a00442d681af04a225bc36a89490a52023c0db879a811f02a4128896f0daa252433786d70d3a1b3c4ab85ad05a206bc2b08de7138a12240478c090522070c203813a821700542d681af12de1b544a485290cde024c085882d18d622fa085c1af12de1b544a485ad05a212241d6823d011e19bc054842b092e0d2c41385a7052219fc08840cb8022032c07bc2a103c1032e0e8801505a216b415087d906fa0642011c3410861004611081510022008c009c22102a205dc07b82a5037208842048013021e107c2608131071a032a07bc22102a206e41db84d909820f5409580f70335004600881150216086614c81e3850e222a08ac5e31241042e00a801102a20884085888b00470c6419980230255042e0e8815104420a3c41080850b3e06a445181e716c900460f1821905320134490810b1146096430b82230022009609a80968023086414c8837002a24840f1804d0216228c12c8617044604d43e588b50442232400883eb02160544110831d085e04ac0288025070610d413781150ed60872012c0e3097a354a008c02509b2) (ReplayFast.packedGroup 6 0x14426d808b07f6079410e82130b1a16fa006c651002600341f54013800e0054006829f06020c5c2178013004a009c481402b855a0abc0f682e5020214b2013c1d5013e033418b88a304b2185c217818306020a54193809b03a21b741638e4310562c9435788f701220abc0dc80ff02610096451829f03aa027c12c8617116a0a540e8800f058e00940508393004e02e4367866d11ee255c3738787094a09ec15689bf067e25840c482250b360412012c06d004a2324015845f0372021a015c2c7001e038c12c86170f9622d447b850d08a60d0460b8c9f0e46027436786d70cda032436e86e70e4e1e1c13d82ad0da60cfc1128108801b001c145800d00260f5409a80070472134400a81d5053e027c48180cd012e16b405b8617059602f416a88f701b20a541c082a707aa08e411581d1026606bc71683330daa055c25d894915ba00ac682808e81b300540038013001a0a7c268813507aa08e404b80b7120602f415381d5013e2324223829503a204cc58e840e817b005400384d1026a0f5411c8013016e0b2c0ea809f0b5a240c110833305de074410b81af1c5a23dc36a8949017a341403c40bd802a06bc2d684a90a4502de48181d5013e181c06687cb11460a540e882d108ba094447b896d0d9e1b544ab8949155e09fc0568073088e232468d8078815b08841708332812f04d400a80070026003414f890303aa027c30380cd0f9622d407183d50472134414a801103a20b4c050845d1c86094401388f70d9e1b5c36a89570e561a744a4827f0032228c04688c900f2072410383ff1ace152468283a70a4206cc2538658811f02141e5830c811b181c0668447081a0e1c214803306f20dd42f58cef0a4d0066034833d0571003618b88a3001a0054009800703aa006414f809f01361b7449a8e2d052a074200cc135003100362178183062e228c1808013026a001c0ea801500320a7c04f809b04b21b7400688b303a100362cf800c8027004c0034019853e240a009c29f053a1fd2006c2c70c2e24d4357878312be0abc314809101fe047424982dc800f0054003800d0032004c2308839011a2232009c019002a004c003800d107204d4482802f8bf21594224860b173e1dca009c02f08c20064017828710e6003c18c800d000e20e400a856507aa04d4095890500221124305877d12fe2b140a0812d002500be0068007003220e400a8565111a00bc046c3eb0bf6159445b8301062e10bc452806d01ce096430583ab0ee21dcc482895713aa177413e81ab181a00f6060844311f100be44685fb107222dc071860909a20f5409a812b120a1124066860b0ee21df44ab872b0cea24b41c38301002200bc01e89c102ae2294637866880b311941a8403d805e1d2403481fa805f0ccc15f82a480270bd4047400d801a00640f0828d1119004611081510665003601e8011003207840098181000e005441c85650b8e02140068409011a224c14d400d807a001c00c8839002a00442e380850b4608fc0f08013030222dc3e7860911f211bc006847d005e24143b28b1b026a137a01ec019062e229412c842f00da00440f0801313a20c0400380151072159445b87cf0536168c0d28cff17721bac36482ad033207c41134013802a001c41c8297002606042b285fb0c12171c2d18085023200bc23788cb11f203bc3b48409011900be0c0847d09fe13641f4822b11d1004e4398317085e229453983850daa2c644a48437002623e420f833b016d00460038015003220e40f08181052e21cc008803d00b223e42048097066604ac1ea83e309b2170c23884ad005e0214474409783520b0458c89fb0daa19bc4a4808d02a60212046c08d01b21362046c1350456241422288cb11d211c4046408587a60f9202cc0af1c7210f4029c4ab120900f60f0829710e606a40c08565116e1f3c2fd8301062e0c74217831b114a02cc095806d058a1b3c36b86d51632255c338866f14ee1ddc3bf81bf0182004c47c8443120a111406980d1119602b40b283ef0aea02ac27f8d730115004e21b80bd087a232c482813506a1004600a8839052e21cc0d48181000e1594139801302a223e401d8181063a10bc008812b00a2046401e81bd11960d0422889f107a604e201ec493026a121c482808b087a00f46b7848e80630fbc27f40198ca2001a008c15104420c5c217831b00a20e0c21a80f9029e05a2003c01100322484018805900a6222c1438019000e0044490803100b2014c00a85ad106e10040e883570daa25240424053802a20dc2e3801500a6038c13980971206158406d807987020f941f583c707a60f54115874900d632b41f7807881b7026c66886dc81370c0418b81fd155d014e00a88c91ac200d402983948063006449080110802001c02c80311ace20dc44582871476074416980a104da1b544a48015010b2f6c41b80150ac222d40e88a3b05a6028457f826d0936129c36a866f129233ac6048bed0b4a1ac404283350fce058c6124085806a2e840b181de8063016400c89210022001c04281d1017200c44518259106e00546958605038e026c13f8381075e1b7205cc0c1019a110c481409b919203d4697847f1205025e22f809b08e212b465683d308f5021600c80591242001c6b38837002a079c013405980321fd42408007003224846b388370422074451d8837002a))) (q (q (ReplayFast.packedGroup 6 0x46c1594013930218c2008c3c90ba50026173816c800f0ba431784c70c6100160e582990651000e00380150006075414a829d053e0a2c01b801100120b0417b82e3064e0cc40ba84ab00261e8c1ef8389003203740d8801f10b60014434860b08e61dc43b9877513aa005c26883e309b616240ce40178f42217c2d180170402218200fc1d709de021421b83a3077e130200cc4ab116a1f2c48181d1111602e40508e2d03ae2c9436786d70daa01e4395869d12920fac46484d10119004e0038009064e12ac17180150006075417b81750582004414e803705160a7c14a81970026007c06e81b10626182c27787710ee6216c43480750e56250c12c8305019a0fdc0118a48801300440038003053a00dc145829f052a075400a8501001212ac00c80bf02ea065c164801f01ba06c4189860b09de1dc43b9885b10d201d4395894304b203341fb8a49027a008e30f83c0803f1f2c48181d1111623dc08982708033001c00484ab00060a542808011053a00dc145829f002a0a9c00c8197003e03740d883130c161dc43be872b12fe05c4122885b10d20b7c3b6401f832e1f2c48181d1111623dc066843f035e0b3c5928073174d00661f584b1015900260018295000e1404008829d006e0a2c14f801506020c5c19680090c66004c09a847b09b6162401140138026240c0e8888b11ee115c41540138b4615740d883130c161df44bf80190026217200cce2d03ba226a004c3170602000c14a80070a02004414e803705160a7c0ea801509260ff40ba82c90012003423d40098012157418984ef0027216c2398868802302c400340098f96240c0e8888b001623da001c007002a000c18c828f051a127c14384ab006e002400982f705c60cc4012801100321e8c2c482ed077e130421b8381012600bc720801e805f20dc0e883991191006600a801901ba3904189801f8c161df44bf8e2d103e00bc4344019906e22d43e5890303a223dc1ab823f0b4610fc36786d701861c9c11d4011800e0f7c0084013800e127c00680088023001c18c8011010a04a2008c461090e109c0048319095600542ea82030e8208540a580110b460c52008c1d111ee0434464400d801a18ba004c0070632127c20e8461029a004400987490c660f3c05a4003800600241f5400d82460032004c22b0032001c00184ab001200dc00a83e5003e0bc417b82e3054a009403180a1006220840bd839910f500c600382f100c6003c1718e07002a0bdc0128e2d0d9e255c61886d512921b5c34e872b035e028416083e504560f5426884ab0062231c04283c7074601ac23383ed0c5a0a8c2ca8d890a522abc22e808d117d00c6050887c803f18c423385908033001c001814d0c620fac009c3d5097200fa004c00307d60a5c0018013000e03740c0801107ca0064004803d05c600ea00cc4090f460f7c00f800d8b120bb2004c015000e000c1f2800d05c60cbc11583d5030200440048085078e04a4035862d07460f341f6808b01f61302006c2970006004c00380dd0302004400a8501066608b4127808900fe006401d8025001209640428129006218cc260800d0b2a10dc678889300ce207a01dcc8b1b26048c176401987fa0d141c140138302001c1508011002a20dc44581d1047e168c1288ad100b602141f583e5119206541ea822b078e32b403583ed0982102407988f68023001c0a6803a8007001c00a83270a02000c30480dd002200dc152893b134e0134091816709260ff40518a9f00260bb42c4847b164636444174013868604a2008c003000e0c9c280832d085e0c5c00a8297002200640de801303b611a423d80c70c220ff401282c905d60024192401380220a5c003800301ba0c9c2808317002600f615888770586216a009c00700220c9c18b80130029008e38c82ec803300440018297000e03741938501062e005409a863107fa009416482b10027091c004c0130b8e075c00440138b8e208a008c013000d0036416807511de22fc0d482c5088a297a001c007064e140418b83011146004401b800d053224ec4d3804d1116065412c858908f6000c5de8902801b0054003800d062e228c00982c9064e0744703862f02460bb46c3836c80270c9c0304011802a001c006831711460c9c280842f00da0c041508297106e222c47b81d1022e02cc12c80af001e0b1436786d5164a35544ab894904f6004400181bd07a6008c0ca8a308023140447b88b5026a240c06980d1188e196a006c327017d001e003828b001a223400a8007004e0a5414e88730fee09440098011003206bc1678e1d119600f422a844911f2241423f8d8706d100f616784ee80330054003800d111a0a5414e87f70026004443980270bf6182400c81410d9e24d44ac87731682232c2ae860b00ca112447c890508fe04d41af8369036a0f8a008c02700221124029401190e6009c0b9801104420ccc16084ee802309240084013801a001c14e87f7052a21cc00a80270bf60c0418b842f065a229401e801302820b1449a8e430ee624145a0813500b2232a01ec8a50fee38b402086cf1196255c1f7817d026a068a009c32b064e0cb42178301001a001c14a887304a20a743fb8015004e17ec45b87cf0aba0eac48281350026039c1f7860b11961dc43be877312ae25fc4a1827d00fa00f2013c29f1241009637a885c8027) (ReplayFast.packedGroup 6 0x140e8802f064207840c084090a02136417184d11146120400a81a50b46000c01889fa806f008c4908401000a12a400a85a3013e22cc0e881af064209444a74031860e187430086cf0daa1b9c3c586cb077a18f42ed820c8053100417b8028805719240014023849a005400288c911ee12a400185a30b9215343a387510e962564360876109ca008c11f85e506ee2d8a011c8b3002a23dc2d180051192153441b875112fe07440d7829d006d00160018649000a00ac00182a100460dc400a803103aa010400f81e1008e142c090404783a2346c4a5813e808300ac2bb80048063001401580150aee007c14f8839006203ac0e881d7114500ae0018649000a007c4638005003e000c00a802b0ac208fc0d2802306e2168c2e485fd07b6256c3a387510e9625644bf86cd0ec214e419b85e5008e017c02080cb03c1011e01a8004808308fc16780af03322e5c106826b07ce01243cb871c805700140118015003e0a7c018882d118e074414781af059e346c05788210ea20944515400580061924490800505e200ac143888b048e000c5ba8014800b00ac49087cb116a008c1b881d1000a100400f838101d60f7c4518cbb04a60b3c00a8561047e06942d18003181e0d6c08886eb0ec21b54024804700e2252467586390646179201cc2cf002a158411f81a50b462bec128801319fe10c436a80ab01321b24337819918561962002c02303a20b3c015823f002a069449087cb116a0dc42d188f7015e303c364820903d60014009888b00820dc401188b50f9602bc00980150b460694167823f181e1b24106804904122e5c375800304a60d6c0f681ef00e21b54184866f07ba331a009c0150b460694167823f181e1b24106804904122e5c0cc86eb0ac2000c57d825116222ee421886cf0daa070c0df89570cde25245698c6d002607d436286c70d8619f4330805d07360c2c01c80cf020e05640a18146800b08fc00a81a50b4607441678c0f0d9208240f587cb116a08cc002804191460b8c5b6402b9166027c011801503a20b3c1288d870499005e00a80030b92096430e86010dce25643c58017055e32fc31e83f902020d8c37f84d48047000c324801f00460104015892080830bdc2804023803e008c008802b805600d614c81d080570a7c4638015107208fc2d1828f0359008e00f892107fa008c07e80f107120ff411081d100560bdc123402b802a158411f81a50f9622d400185a30b922f6c2e387470ea21d2c445895912fe1b043b0828d014e340c2f287f5038a0f8444b8291184a130426d865d08ca0fc409b85928047248417b8015106e22cc0e881af053a00dc36a89491a36091a006c00d1b6d007e3278002802f187460340138006020c00a401185ee02fa002c015035e2f6c002818d0ea1001604c80ab04a6000c30e82cf002a06bc5ed87470ea21b9c62e86cd002e19845cb81ed00e20c2429a4003800a1954001400d851e2282002c0030046001414c86571241001600f802b001a0afc09189a706860a1c49d8299000600540028cad0422004c445834f091615845ea88c904f20fac180842f00da004434a869712ae250c62482aa8023028c227815f1c5603a448180c1002100ae00186570031008e00f8015004600ac439800312420a843fb803b035200d4050803d0aee232c6538697126a266201ec015007a178a01ac023005621cc49082a10fee0054001800d007615840d488b70f9e04541478251007e15dc4658459006a010404a80a5009a24140668737037e1984376811f0d2a1a5c34d8957126a19bc0c7896517420b6c12185ea809b000c011802b10e6248415080150076045414787f7007e15dc02080911b5501063fb88cb006a116400a8ab50da21b5c06686a7120a374c5be403f84a215840d481c7007a00fc1d980e5030e363c2318178807f1b7437089d50cde1a4471381d8807b071c128856103522ad458886cf0daa25644a48a470bb20762015c00d06a5008e001802b007a21cc011801f11f2000c3fb84a1002a2484013883915f2232c147800b90721fdc3e7888d0042002c01f40238cae008a01ec00d049a053431782f30c62275c24582788057000c32b8003002a0744015803d124223e408a82a10fee332c0108c0b170d00fe2b88904807b00340a881a0802705441a1801280570034015803b804e20e2015c1510686001c318829f1301006e2b0823f0b460b0c0ea81af001e1fdc7168cff0d9e1b5436489570cde25240c5820d04120ec40e78de7138a0a440f6801b009e30844b340298c462374318402584a60b3c0d78265177233fc36786eb12ae00ac3bb400d849a000c32b800d050e005401285c700dd00960068019852a00c2006c01f00060054012800d13ba171c14783d6801b00940e88019002a003468d85c70ea225fc02f81cc801b00940e8801505ee18bc0068595093e00a470384571b150096001803b14d2074400a803b1a361d444bf80190fb206bc01e800d05ee0b8c012403d83a2127c014845713f100ee00a803b03a206bc68d875112fe0a7c0e8809f1572248201dc01900760052012c0a110fa009201dc1d1053e027c128853703a2346c3a8897f035e00dc0eb825a806f074404f850d13d100c614c883680470a84490401f8cae000a00cc29d0006005432b828d00320a8444540198542171c41b40178416)) (q (ReplayFast.packedGroup 5 0x640a686330512045c24984af188e31640118025005216842cb802680530a3c1a18bca804f000c30e8011000a1f2c46489031116119406b812b06660c0414182af0a8a029c0814025800a055c0b787490306049c0958057008a07dc0dd4023801e094c001861d18021b9c4ab82c5000a0d74533840514ee03b40df80ba8033001400880171242008c2f1401783a20a6415f892106860654318400d802a004400684a5002e0744057859f074d005e0088018801b000c30e8015002207840518025001e0b141298c170d9e1b5c36a89570dce30043938949007600a42498c59001a0d740768a67044a06240118017004d008e00a85a10b2e008a006c00d013d008e12982c500061874002830706ba03b41128022805300140cf4027830a06cc6ba401780060c1c00a854d002d009600c81d08037054405f4007800e20e2009c01305420014008802b0035008e0c48104802700ac008800500361044002801100360a3c01381e100460054009803f118d004e002801100360a3c1db802503c202840118d61002a003c00880050006009c55a82510d9e1b544bf89570dce252400e801311461bbc0144027911a05341ef8026805300540d48bed058a000c30e800f000a0c1c2e68b6101da29dc06281bf16fe04142d08349075a07a402583b8804f223417c894506c1004e0f080a1004600540d48011000a01a42808921119622341db803d07522ad448286d50d7a339c33784790a862e8411b8013077612b402a870880271d241968012804b06e411083ba8047008c0018005072205341ef8945001218ca00dc01b1241008e002802b0022009c00dc14d0a01004e0a28234800b0014008c64b000500160018649004600d40088023000a0a3c43d80291119004601182990046007c012823f002a069400281d10b8e004c15083b703c200440148399174208840dc801b0d721304451893501020b840a48ab48023004c200801f004a001446587af115200e400840138046007c012801300522be407b4029803e00940118011073203da009c01f004a001446587af115222fc00880af00250096012829900450096001864903a2008c0028029005e0a8400f81e1051e00c414f8025104100c65bb8022804b09440018023080200540d7800f000a168c28083df00220c84171816b03fe33fc5dc88a3053e1b3c3758c01060e0a8c4138799004a0ef41f0815d048200cc03d402f805e0034011402f83a2008c00f8b77002a001401181af005e094400882cf04ca0a7c36a8043105900be14f882680530a7c0494023800619240118921003e0f7c4d380231242007c01483df006e075420087cb116a) (ReplayFast.packedGroup 4 0x35400f80050026000401588f9033e0d0c1174001800e0a840088003000a001c0c08009000200ac490400180d20ff40788001063d00260088007052e00240e88015005a004400280031242002c1a181948017001403486308007000c0088c95000a006c0088007052e228c00481d1002a02cc3678957090200240088007052e074400183070829002600889ad000f00ac00280110012054400380bf0229001e0f080050022005c054800904420054139800d053e001c6658ab500421b3c395801b1196002c16c8571092613646ed8904801b0014008800902a202fc490400980560044002800d0012003c147888d16f60d0c25782d6801f01a4490888b05ea0c445b6874906660bf410781950c65002600a81e1000a004400b800d0012332c0ea82730042003c08b801916f6364c4638076803309cc00a80a3156a1b3c4ab801d0daa252436b869d004206a466581d5000622dc465800b0ae2126448285a9087e063c60c830a801f005c13082a4801300140078019053e20e4220800880330014008892108820c7a007c00f053e364c41c400f8022364c490400d80560044451800d002a00140f08017035202cc36786d70daa19c43938949001e045c291400f800a00440018017001e094c30e8015180225643738ccb058a098405181d50b2a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2305422 : (runProg 6 (evenMask 217) (s2305422,get4 s2305422 0) p2305422).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.H4 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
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
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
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
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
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
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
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
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h56 h58 h64 h66 h73 h92 h96 h113 h120
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u28 := (R u92 Z1394 92)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u49 := (R u113 Z2488 113)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u113 Z2932 113) 121)
  have u123 := (R u121 (R u113 Z2936 113) 121)
  have u125 := (R u121 (R u113 Z2939 113) 121)
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have good : Claims4 f s2305422 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3963,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1072 u69 69),Z2117,(R u57 Z3012 57)⟩,⟨⟨(R u71 Z364 71),Z4041,(R u71 Z364 71),(R u71 Z364 71)⟩,(R Z1366 u28 28),Z2273,Z3375⟩,⟨⟨Z602,Z4142,Z602,Z602⟩,Z1553,Z2470,Z3651⟩,⟨(R u96 Z803 96),Z1843,(R Z2695 u120 120),Z3868⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3982,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u7 Z1137 7),Z2179,(R u57 Z3124 57)⟩,⟨⟨Z452,Z4060,Z452,Z452⟩,(R u96 (R u92 Z1439 92) 96),Z2342,Z3445⟩,⟨⟨Z664,Z4165,Z664,Z664⟩,Z1592,(R (R Z2562 u49 49) u58 58),Z3708⟩,⟨Z875,(R u101 Z1901 101),(R u56 Z2765 56),Z3903⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4001,(R Z188 u66 66),(R Z188 u66 66)⟩,(R u56 Z1198 56),Z2229,(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨Z493,Z4106,Z493,Z493⟩,Z1500,Z2370,Z3515⟩,⟨(R u7 Z722 7),Z1726,Z2626,Z3762⟩,⟨Z921,(R u101 Z1935 101),(R Z2802 u120 120),Z3926⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4022,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1288,Z2251,Z3322⟩,⟨⟨(R Z545 u73 73),Z4123,(R Z545 u73 73),(R Z545 u73 73)⟩,(R u96 Z1529 96),Z2418,Z3577⟩,⟨Z776,Z1773,(R u56 Z2660 56),Z3828⟩,⟨(R Z995 u28 28),Z2011,(R u64 (R u56 Z2874 56) 64),Z3944⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3969,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1098,Z2132,Z3052⟩,⟨⟨(R u71 Z370 71),Z4045,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u92 Z1424 92),Z2299,Z3386⟩,⟨⟨(R Z621 u5 5),Z4147,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1569,(R Z2484 u128 128),Z3656⟩,⟨(R u1 Z823 1),Z1850,(R u101 Z2729 101),Z3877⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3988,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u7 Z1146 7),Z2195,(R Z3183 u58 58)⟩,⟨⟨Z456,Z4079,Z456,Z456⟩,Z1461,Z2351,Z3469⟩,⟨Z679,(R u96 Z1635 96),(R (R Z2566 u49 49) u58 58),Z3715⟩,⟨Z879,(R u37 Z1907 37),(R u56 Z2769 56),Z3907⟩⟩,⟨⟨⟨Z264,Z4007,Z264,Z264⟩,(R u96 Z1219 96),Z2233,(R u64 (R u56 Z3266 56) 64)⟩,⟨⟨Z499,Z4111,Z499,Z499⟩,Z1508,Z2374,Z3530⟩,⟨(R u71 Z736 71),Z1731,(R u56 Z2648 56),Z3776⟩,⟨Z932,(R u101 Z1939 101),(R u56 Z2811 56),Z3930⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4026,(R u71 Z330 71),(R u71 Z330 71)⟩,(R (R Z1312 u28 28) u58 58),Z2256,Z3328⟩,⟨⟨(R Z569 u28 28),Z4129,(R Z569 u28 28),(R Z569 u28 28)⟩,Z1535,Z2430,Z3591⟩,⟨Z788,Z1799,(R u56 Z2664 56),Z3833⟩,⟨Z1019,Z2048,(R u57 Z2921 57),Z3950⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3973,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1112,(R Z2143 u58 58),(R u57 Z3106 57)⟩,⟨⟨Z440,Z4051,Z440,Z440⟩,(R u92 Z1429 92),(R (R Z2325 u105 105) u125 125),Z3401⟩,⟨⟨(R (R Z646 u69 69) u73 73),Z4152,(R (R Z646 u69 69) u73 73),(R (R Z646 u69 69) u73 73)⟩,(R u96 Z1580 96),(R u121 (R u113 Z2516 113) 121),Z3663⟩,⟨(R u65 Z849 65),Z1866,(R u101 Z2742 101),Z3895⟩⟩,⟨⟨⟨Z158,Z3992,Z158,Z158⟩,(R u71 Z1171 71),(R (R Z2220 u105 105) u123 123),(R (R (R Z3207 u122 122) u125 125) u128 128)⟩,⟨⟨Z460,Z4091,Z460,Z460⟩,Z1471,Z2359,Z3500⟩,⟨Z701,(R u96 (R u92 Z1644 92) 96),(R Z2593 u122 122),Z3722⟩,⟨Z883,(R u37 Z1912 37),Z2784,Z3916⟩⟩,⟨⟨⟨Z287,Z4011,Z287,Z287⟩,(R u57 Z1239 57),Z2237,(R u64 (R u56 Z3275 56) 64)⟩,⟨⟨Z509,Z4115,Z509,Z509⟩,Z1518,Z2382,Z3564⟩,⟨(R u71 Z748 71),Z1749,(R u56 Z2652 56),Z3783⟩,⟨Z947,(R u37 (R u7 Z1962 7) 37),Z2847,Z3936⟩⟩,⟨⟨⟨(R u7 Z336 7),Z4031,(R u7 Z336 7),(R u7 Z336 7)⟩,(R (R Z1339 u89 89) u122 122),Z2261,Z3337⟩,⟨⟨Z573,Z4133,Z573,Z573⟩,(R u96 Z1539 96),(R u64 Z2438 64),Z3610⟩,⟨Z795,Z1818,Z2675,Z3858⟩,⟨Z1032,(R Z2058 u120 120),(R u57 Z2928 57),Z3954⟩⟩⟩,⟨⟨⟨⟨Z88,Z3978,Z88,Z88⟩,Z1126,(R (R Z2166 u105 105) u122 122),(R u57 Z3116 57)⟩,⟨⟨Z446,Z4056,Z446,Z446⟩,(R u96 (R u92 Z1433 92) 96),Z2336,Z3434⟩,⟨⟨Z653,Z4157,Z653,Z653⟩,(R u96 Z1586 96),(R u121 (R u113 Z2529 113) 121),Z3670⟩,⟨Z868,Z1870,(R u56 Z2755 56),Z3899⟩⟩,⟨⟨⟨Z163,Z3997,Z163,Z163⟩,Z1183,Z2224,(R u64 Z3220 64)⟩,⟨⟨Z485,Z4101,Z485,Z485⟩,(R (R Z1495 u89 89) u125 125),Z2366,Z3509⟩,⟨(R u7 Z710 7),(R u37 (R u1 Z1677 1) 37),(R Z2618 u49 49),Z3752⟩,⟨Z897,Z1931,Z2797,Z3922⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4016,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,(R u57 Z1248 57),Z2241,Z3317⟩,⟨⟨(R Z540 u73 73),Z4119,(R Z540 u73 73),(R Z540 u73 73)⟩,(R Z1523 u32 32),Z2409,Z3570⟩,⟨Z759,(R (R Z1760 u66 66) u97 97),Z2656,Z3791⟩,⟨Z976,(R u101 (R u71 Z1988 71) 101),(R u56 Z2863 56),Z3940⟩⟩,⟨⟨⟨(R u7 Z342 7),Z4036,(R u7 Z342 7),(R u7 Z342 7)⟩,(R Z1362 u28 28),Z2265,Z3351⟩,⟨⟨(R u92 Z588 92),Z4138,(R u92 Z588 92),(R u92 Z588 92)⟩,Z1544,Z2457,Z3641⟩,⟨Z799,Z1828,Z2687,Z3862⟩,⟨Z1051,(R u57 Z2070 57),(R u57 Z3002 57),Z3959⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3964,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1075 u69 69),Z2122,(R u57 Z3013 57)⟩,⟨⟨(R u71 Z365 71),Z4042,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u92 Z1373 92),Z2276,Z3382⟩,⟨⟨Z605,Z4144,Z605,Z605⟩,Z1564,Z2472,Z3652⟩,⟨(R u96 Z804 96),Z1844,(R Z2696 u120 120),Z3874⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3983,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u7 Z1139 7),Z2191,Z3158⟩,⟨⟨Z453,Z4062,Z453,Z453⟩,(R u92 Z1440 92),Z2346,Z3446⟩,⟨⟨Z667,Z4166,Z667,Z667⟩,Z1594,(R (R Z2563 u49 49) u58 58),Z3710⟩,⟨Z876,(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u56 Z2766 56),Z3904⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4003,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u56 Z1201 56),Z2230,(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨⟨Z494,Z4107,Z494,Z494⟩,Z1505,Z2371,Z3519⟩,⟨(R u7 Z723 7),Z1727,Z2630,Z3763⟩,⟨Z922,(R u101 Z1936 101),Z2806,Z3927⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4023,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1305,Z2252,Z3324⟩,⟨⟨Z546,Z4126,Z546,Z546⟩,(R u96 Z1530 96),Z2420,Z3578⟩,⟨(R Z782 u32 32),Z1787,Z2661,Z3829⟩,⟨(R Z996 u28 28),(R u56 Z2028 56),(R u64 (R u56 Z2879 56) 64),Z3946⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3970,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1101,(R Z2138 u58 58),(R (R Z3076 u28 28) u58 58)⟩,⟨⟨Z386,Z4047,Z386,Z386⟩,(R u96 (R u92 Z1425 92) 96),(R u101 Z2304 101),Z3388⟩,⟨⟨Z628,Z4148,Z628,Z628⟩,Z1571,(R Z2485 u128 128),Z3658⟩,⟨(R Z833 u49 49),Z1852,(R u113 (R u101 Z2732 101) 113),Z3880⟩⟩,⟨⟨⟨Z141,Z3989,Z141,Z141⟩,(R u7 Z1149 7),(R (R Z2217 u105 105) u123 123),Z3204⟩,⟨⟨Z457,Z4085,Z457,Z457⟩,Z1468,Z2353,Z3472⟩,⟨Z690,(R u96 (R u92 Z1637 92) 96),(R Z2567 u58 58),Z3716⟩,⟨Z880,(R u37 Z1908 37),Z2770,Z3908⟩⟩,⟨⟨⟨Z265,Z4008,Z265,Z265⟩,(R u96 Z1222 96),Z2234,(R u64 (R u56 Z3269 56) 64)⟩,⟨⟨Z500,Z4112,Z500,Z500⟩,Z1509,Z2375,Z3531⟩,⟨(R u71 Z742 71),Z1732,Z2649,Z3778⟩,⟨Z935,(R u101 Z1940 101),(R u56 Z2813 56),Z3933⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z4027,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R Z1313 u58 58),Z2257,Z3331⟩,⟨⟨(R Z570 u28 28),Z4130,(R Z570 u28 28),(R Z570 u28 28)⟩,Z1536,Z2432,Z3593⟩,⟨(R u96 Z790 96),(R Z1813 u97 97),(R u56 Z2665 56),Z3835⟩,⟨Z1023,Z2050,(R u57 Z2922 57),Z3951⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3974,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1123,Z2161,(R u57 Z3110 57)⟩,⟨⟨Z441,Z4053,Z441,Z441⟩,(R u92 Z1430 92),Z2329,Z3408⟩,⟨⟨(R (R Z647 u69 69) u73 73),Z4153,(R (R Z647 u69 69) u73 73),(R (R Z647 u69 69) u73 73)⟩,(R u96 Z1581 96),(R u121 (R u113 Z2519 113) 121),Z3665⟩,⟨Z864,Z1867,(R u113 (R u101 Z2745 101) 113),Z3896⟩⟩,⟨⟨⟨Z159,Z3993,Z159,Z159⟩,(R u71 Z1175 71),(R Z2221 u123 123),(R (R Z3208 u125 125) u128 128)⟩,⟨⟨Z478,Z4093,Z478,Z478⟩,Z1472,Z2361,Z3501⟩,⟨Z702,(R (R u96 Z1656 96) u128 128),Z2594,Z3724⟩,⟨Z884,(R u37 Z1913 37),Z2786,Z3919⟩⟩,⟨⟨⟨Z288,Z4012,Z288,Z288⟩,(R u57 Z1242 57),Z2238,(R u64 Z3276 64)⟩,⟨⟨Z512,Z4116,Z512,Z512⟩,Z1519,Z2389,Z3566⟩,⟨(R u71 Z749 71),Z1750,(R u56 Z2653 56),Z3784⟩,⟨Z964,(R u37 (R u7 Z1971 7) 37),Z2850,Z3937⟩⟩,⟨⟨⟨(R u7 Z339 7),Z4032,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1341,Z2262,Z3338⟩,⟨⟨(R u92 Z575 92),Z4134,(R u92 Z575 92),(R u92 Z575 92)⟩,(R u96 Z1540 96),Z2439,Z3620⟩,⟨(R u96 Z796 96),Z1819,Z2681,Z3859⟩,⟨(R Z1046 u5 5),(R Z2060 u120 120),(R (R u57 (R Z2929 u49 49) 57) u58 58),Z3955⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3979,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1127,(R (R Z2167 u105 105) u122 122),(R u57 Z3117 57)⟩,⟨⟨Z447,Z4057,Z447,Z447⟩,(R u92 Z1435 92),Z2339,Z3436⟩,⟨⟨Z657,Z4159,Z657,Z657⟩,(R u96 Z1588 96),(R u121 (R u113 Z2532 113) 121),Z3679⟩,⟨Z869,(R u37 (R Z1888 u5 5) 37),Z2758,Z3900⟩⟩,⟨⟨⟨Z164,Z3998,Z164,Z164⟩,(R u56 Z1189 56),Z2225,Z3231⟩,⟨⟨(R (R Z487 u66 66) u73 73),Z4103,(R (R Z487 u66 66) u73 73),(R (R Z487 u66 66) u73 73)⟩,(R (R Z1496 u89 89) u125 125),Z2367,Z3510⟩,⟨(R u7 Z713 7),Z1712,Z2619,Z3754⟩,⟨(R Z914 u66 66),(R u101 Z1932 101),Z2798,Z3923⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4017,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u57 Z1250 57),Z2242,Z3318⟩,⟨⟨(R Z541 u73 73),Z4120,(R Z541 u73 73),(R Z541 u73 73)⟩,(R Z1524 u32 32),Z2411,Z3572⟩,⟨Z765,(R (R Z1761 u66 66) u97 97),Z2657,Z3792⟩,⟨Z977,(R u101 (R u71 Z1997 71) 101),(R u64 (R u56 Z2868 56) 64),Z3941⟩⟩,⟨⟨⟨Z360,Z4038,Z360,Z360⟩,(R Z1363 u28 28),Z2266,Z3352⟩,⟨⟨(R u92 Z592 92),Z4139,(R u92 Z592 92),(R u92 Z592 92)⟩,Z1545,Z2462,Z3644⟩,⟨(R u96 Z800 96),Z1833,Z2688,Z3863⟩,⟨Z1054,(R u57 Z2074 57),(R u57 Z3003 57),Z3960⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),Z3966,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97)⟩,Z1076,Z2126,(R u57 Z3014 57)⟩,⟨⟨(R u71 Z367 71),Z4043,(R u71 Z367 71),(R u71 Z367 71)⟩,(R (R Z1393 u89 89) u123 123),(R u37 Z2278 37),Z3384⟩,⟨⟨Z609,Z4145,Z609,Z609⟩,Z1565,Z2476,Z3653⟩,⟨Z806,Z1845,Z2700,Z3875⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3985,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u7 Z1141 7),Z2193,(R u64 Z3162 64)⟩,⟨⟨Z454,Z4063,Z454,Z454⟩,(R u92 Z1444 92),Z2348,Z3456⟩,⟨⟨Z675,Z4167,Z675,Z675⟩,Z1595,(R Z2564 u49 49),Z3712⟩,⟨Z877,Z1905,(R u56 Z2767 56),Z3905⟩⟩,⟨⟨⟨Z247,Z4005,Z247,Z247⟩,(R u96 Z1210 96),Z2231,(R (R Z3262 u123 123) u128 128)⟩,⟨⟨Z496,Z4108,Z496,Z496⟩,Z1506,Z2372,Z3521⟩,⟨(R u7 Z725 7),Z1728,(R Z2645 u123 123),Z3764⟩,⟨Z924,(R u101 Z1937 101),(R u56 Z2807 56),Z3928⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4024,(R u71 Z327 71),(R u71 Z327 71)⟩,(R (R Z1310 u28 28) u58 58),Z2254,Z3325⟩,⟨⟨Z548,Z4127,Z548,Z548⟩,Z1533,Z2424,Z3579⟩,⟨(R Z783 u32 32),Z1788,Z2662,Z3830⟩,⟨(R u92 Z1010 92),(R u56 Z2030 56),(R u56 Z2882 56),Z3948⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3971,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1102,(R Z2140 u58 58),(R u92 Z3098 92)⟩,⟨⟨(R u1 Z389 1),Z4048,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u96 (R u92 Z1426 92) 96),(R u101 Z2311 101),Z3390⟩,⟨⟨Z629,Z4150,Z629,Z629⟩,Z1572,(R Z2486 u128 128),Z3660⟩,⟨(R u65 Z843 65),Z1857,(R u101 Z2736 101),Z3881⟩⟩,⟨⟨⟨Z155,Z3990,Z155,Z155⟩,(R u71 Z1165 71),(R Z2218 u105 105),(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨⟨Z458,Z4087,Z458,Z458⟩,Z1469,Z2356,Z3477⟩,⟨Z696,(R u96 (R u92 Z1638 92) 96),(R u113 Z2573 113),Z3718⟩,⟨Z881,(R u37 Z1910 37),Z2771,Z3913⟩⟩,⟨⟨⟨Z267,Z4009,Z267,Z267⟩,(R u96 Z1225 96),Z2235,(R u64 Z3270 64)⟩,⟨⟨Z503,Z4113,Z503,Z503⟩,Z1510,Z2377,Z3534⟩,⟨(R u71 Z745 71),Z1734,Z2650,Z3780⟩,⟨Z940,(R u101 Z1941 101),Z2832,Z3934⟩⟩,⟨⟨⟨Z334,Z4028,Z334,Z334⟩,(R (R Z1314 u28 28) u58 58),Z2258,Z3333⟩,⟨⟨(R Z571 u28 28),Z4131,(R Z571 u28 28),(R Z571 u28 28)⟩,(R u96 Z1537 96),Z2434,Z3601⟩,⟨Z791,(R Z1814 u97 97),(R u56 Z2666 56),Z3841⟩,⟨Z1025,Z2052,(R u57 Z2924 57),Z3952⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3975,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1124,(R (R Z2164 u105 105) u122 122),(R u57 Z3111 57)⟩,⟨⟨Z443,Z4054,Z443,Z443⟩,(R u96 (R u92 Z1431 92) 96),Z2330,Z3432⟩,⟨⟨(R (R Z651 u69 69) u73 73),Z4155,(R (R Z651 u69 69) u73 73),(R (R Z651 u69 69) u73 73)⟩,(R u96 Z1582 96),(R u121 (R u113 Z2523 113) 121),Z3666⟩,⟨Z865,Z1868,Z2753,Z3897⟩⟩,⟨⟨⟨Z161,Z3994,Z161,Z161⟩,Z1177,(R (R Z2222 u105 105) u123 123),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z479,Z4097,Z479,Z479⟩,Z1476,Z2362,Z3505⟩,⟨Z704,(R u37 (R u1 Z1666 1) 37),(R Z2615 u49 49),Z3733⟩,⟨Z891,(R u37 Z1914 37),Z2788,Z3920⟩⟩,⟨⟨⟨Z293,Z4014,Z293,Z293⟩,(R u57 Z1244 57),Z2239,(R u64 (R u56 Z3278 56) 64)⟩,⟨⟨Z529,Z4117,Z529,Z529⟩,Z1520,Z2404,Z3568⟩,⟨Z754,Z1752,(R u56 Z2654 56),Z3786⟩,⟨Z970,(R u37 (R u7 Z1973 7) 37),(R Z2855 u120 120),Z3938⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4033,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1358,Z2263,Z3339⟩,⟨⟨Z583,Z4135,Z583,Z583⟩,(R u96 Z1541 96),Z2444,Z3632⟩,⟨Z797,Z1822,Z2682,Z3860⟩,⟨(R Z1049 u5 5),(R Z2061 u120 120),(R u57 Z3000 57),Z3957⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3980,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1128,(R (R Z2168 u105 105) u122 122),(R u57 Z3118 57)⟩,⟨⟨Z450,Z4058,Z450,Z450⟩,(R u96 (R u92 Z1437 92) 96),Z2340,Z3437⟩,⟨⟨Z659,Z4160,Z659,Z659⟩,(R u96 Z1589 96),Z2541,Z3691⟩,⟨Z871,(R u101 Z1891 101),Z2760,Z3901⟩⟩,⟨⟨⟨Z185,Z3999,Z185,Z185⟩,Z1194,Z2226,Z3237⟩,⟨⟨(R (R Z488 u66 66) u73 73),Z4104,(R (R Z488 u66 66) u73 73),(R (R Z488 u66 66) u73 73)⟩,(R Z1497 u125 125),Z2368,Z3512⟩,⟨(R u7 Z714 7),Z1723,(R Z2620 u49 49),Z3756⟩,⟨Z917,(R u101 Z1933 101),Z2799,Z3924⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4018,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u57 Z1251 57),Z2243,Z3319⟩,⟨⟨(R Z543 u73 73),Z4121,(R Z543 u73 73),(R Z543 u73 73)⟩,(R u96 Z1527 96),Z2414,Z3574⟩,⟨Z769,(R (R Z1763 u66 66) u97 97),(R u56 Z2658 56),Z3820⟩,⟨(R Z992 u28 28),(R u101 (R u71 Z1999 71) 101),(R u64 (R u56 Z2870 56) 64),Z3942⟩⟩,⟨⟨⟨(R u71 Z362 71),Z4039,(R u71 Z362 71),(R u71 Z362 71)⟩,(R Z1364 u28 28),Z2267,Z3353⟩,⟨⟨Z594,Z4140,Z594,Z594⟩,Z1546,Z2463,Z3645⟩,⟨(R u96 Z801 96),Z1839,Z2689,Z3864⟩,⟨Z1056,(R u57 Z2076 57),(R u57 Z3010 57),Z3961⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),Z3968,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1097,Z2128,(R u57 Z3015 57)⟩,⟨⟨(R u71 Z369 71),Z4044,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u96 (R u92 Z1421 92) 96),(R u37 Z2287 37),Z3385⟩,⟨⟨Z612,Z4146,Z612,Z612⟩,Z1566,(R Z2482 u128 128),Z3654⟩,⟨(R u1 Z814 1),Z1847,(R u37 Z2710 37),Z3876⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3987,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u7 Z1143 7),Z2194,(R u64 Z3174 64)⟩,⟨⟨Z455,Z4064,Z455,Z455⟩,Z1447,Z2349,Z3463⟩,⟨Z678,(R u96 (R u92 Z1633 92) 96),(R (R Z2565 u49 49) u58 58),Z3713⟩,⟨Z878,(R u37 Z1906 37),(R u56 Z2768 56),Z3906⟩⟩,⟨⟨⟨Z261,Z4006,Z261,Z261⟩,(R u96 Z1213 96),Z2232,(R u64 Z3265 64)⟩,⟨⟨Z497,Z4109,Z497,Z497⟩,Z1507,Z2373,Z3524⟩,⟨Z728,Z1729,Z2647,Z3775⟩,⟨Z926,(R u101 Z1938 101),(R u56 Z2810 56),Z3929⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4025,(R u71 Z328 71),(R u71 Z328 71)⟩,(R (R Z1311 u28 28) u58 58),Z2255,Z3327⟩,⟨⟨(R Z567 u28 28),Z4128,(R Z567 u28 28),(R Z567 u28 28)⟩,Z1534,Z2427,Z3589⟩,⟨(R u96 Z787 96),Z1791,Z2663,Z3832⟩,⟨(R u92 Z1016 92),Z2033,(R u57 Z2919 57),Z3949⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3972,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1106,(R Z2141 u58 58),(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨⟨Z410,Z4049,Z410,Z410⟩,(R u96 (R u92 Z1427 92) 96),(R u101 Z2317 101),Z3394⟩,⟨⟨Z635,Z4151,Z635,Z635⟩,(R Z1577 u32 32),(R Z2487 u128 128),Z3661⟩,⟨(R u113 (R u65 Z847 65) 113),Z1865,(R u113 (R u101 Z2738 101) 113),Z3883⟩⟩,⟨⟨⟨Z156,Z3991,Z156,Z156⟩,(R u71 Z1167 71),(R (R Z2219 u105 105) u123 123),(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨⟨Z459,Z4089,Z459,Z459⟩,Z1470,Z2358,Z3483⟩,⟨Z699,(R u96 (R u92 Z1643 92) 96),Z2579,Z3721⟩,⟨Z882,(R u37 Z1911 37),Z2772,Z3915⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4010,(R Z269 u5 5),(R Z269 u5 5)⟩,(R Z1231 u120 120),Z2236,(R u64 (R u56 Z3272 56) 64)⟩,⟨⟨Z505,Z4114,Z505,Z505⟩,Z1517,Z2380,Z3563⟩,⟨(R u71 Z746 71),Z1735,Z2651,Z3782⟩,⟨Z943,Z1957,Z2843,Z3935⟩⟩,⟨⟨⟨(R u7 Z335 7),Z4029,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u92 Z1328 92),Z2260,Z3335⟩,⟨⟨(R Z572 u28 28),Z4132,(R Z572 u28 28),(R Z572 u28 28)⟩,(R u96 Z1538 96),Z2435,Z3603⟩,⟨(R u96 Z794 96),(R Z1817 u97 97),Z2667,Z3854⟩,⟨Z1028,Z2055,(R u57 Z2925 57),Z3953⟩⟩⟩,⟨⟨⟨⟨Z61,Z3977,Z61,Z61⟩,Z1125,(R Z2165 u105 105),(R u57 Z3112 57)⟩,⟨⟨Z444,Z4055,Z444,Z444⟩,(R u96 (R u92 Z1432 92) 96),Z2335,Z3433⟩,⟨⟨Z652,Z4156,Z652,Z652⟩,(R u96 Z1583 96),(R u121 (R u113 Z2525 113) 121),Z3668⟩,⟨Z866,Z1869,(R u56 Z2754 56),Z3898⟩⟩,⟨⟨⟨Z162,Z3996,Z162,Z162⟩,Z1182,Z2223,Z3211⟩,⟨⟨Z482,Z4099,Z482,Z482⟩,(R Z1494 u89 89),Z2365,Z3508⟩,⟨Z705,(R u37 (R u1 Z1672 1) 37),(R Z2616 u49 49),Z3746⟩,⟨Z895,(R u37 Z1915 37),Z2796,Z3921⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z4015,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,(R u57 Z1245 57),Z2240,(R u64 (R u56 Z3281 56) 64)⟩,⟨⟨Z538,Z4118,Z538,Z538⟩,(R Z1521 u32 32),Z2406,Z3569⟩,⟨Z758,Z1755,Z2655,Z3789⟩,⟨Z973,(R u37 (R u7 Z1974 7) 37),(R Z2856 u120 120),Z3939⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4034,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1361,Z2264,Z3341⟩,⟨⟨(R u92 Z584 92),Z4137,(R u92 Z584 92),(R u92 Z584 92)⟩,(R u96 Z1542 96),(R u64 Z2454 64),Z3635⟩,⟨(R u96 Z798 96),Z1825,Z2683,Z3861⟩,⟨Z1050,(R u57 Z2067 57),(R u57 Z3001 57),Z3958⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3981,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u7 Z1135 7),Z2170,(R u57 Z3123 57)⟩,⟨⟨Z451,Z4059,Z451,Z451⟩,(R u96 (R u92 Z1438 92) 96),Z2341,Z3439⟩,⟨⟨Z662,Z4161,Z662,Z662⟩,Z1590,Z2560,Z3707⟩,⟨Z873,(R u101 Z1892 101),(R u56 Z2764 56),Z3902⟩⟩,⟨⟨⟨Z186,Z4000,Z186,Z186⟩,(R u56 Z1195 56),Z2227,(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨⟨(R (R Z490 u66 66) u73 73),Z4105,(R (R Z490 u66 66) u73 73),(R (R Z490 u66 66) u73 73)⟩,(R (R Z1498 u89 89) u125 125),Z2369,Z3514⟩,⟨(R u7 Z719 7),Z1724,(R u113 Z2623 113),Z3760⟩,⟨Z919,(R u101 Z1934 101),(R Z2800 u120 120),Z3925⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4020,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u57 Z1253 57),Z2250,Z3321⟩,⟨⟨Z544,Z4122,Z544,Z544⟩,(R u96 Z1528 96),Z2415,Z3575⟩,⟨Z771,Z1765,(R u56 Z2659 56),Z3823⟩,⟨(R Z994 u28 28),(R u101 (R u71 Z2000 71) 101),(R u64 (R u56 Z2873 56) 64),Z3943⟩⟩,⟨⟨⟨(R u71 Z363 71),Z4040,(R u71 Z363 71),(R u71 Z363 71)⟩,(R Z1365 u28 28),Z2268,Z3372⟩,⟨⟨Z599,Z4141,Z599,Z599⟩,Z1551,Z2465,Z3647⟩,⟨Z802,Z1842,Z2693,Z3866⟩,⟨Z1058,(R u57 Z2080 57),(R u57 Z3011 57),Z3962⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2305422 ok2305422)
