import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s2472822 : Store4 := (node (node (node (node (node (lf 1204357) (lf 1008925627905638552) (lf 13087752250) (lf 1204357)) (node (lf 972865490711134356) (lf 15638241481) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 132504104607919) (lf 139105067180253) (lf 132504104607919) (lf 132504104607919)) (node (lf 1477224663142154308) (lf 1105999) (lf 1477224663142154308) (lf 1477224663142154308))) (node (node (lf 1368199) (lf 139103053717709) (lf 15033983072) (lf 1368199)) (node (lf 1318945) (lf 8855504637150434525356) (lf 1318945) (lf 1318945)) (node (lf 12148048020) (lf 141304358772929) (lf 12148048020) (lf 12148048020)) (node (lf 15906513101) (lf 13087473688) (lf 15906513101) (lf 15906513101))) (node (node (lf 1433735) (lf 1585320401457348688) (lf 1433735) (lf 1433735)) (node (lf 125906229436579) (lf 1657386792662171728) (lf 125906229436579) (lf 125906229436579)) (node (lf 106115691405487) (lf 3359063) (lf 106115691405487) (lf 106115691405487)) (node (lf 8855446076609906966728) (lf 11543167020) (lf 8855446076609906966728) (lf 8855446076609906966728))) (node (node (lf 117110136316053) (lf 196819964190790) (lf 117110136316053) (lf 117110136316053)) (node (lf 58827831877675) (lf 1859795) (lf 58827831877675) (lf 58827831877675)) (node (lf 1613893) (lf 3187075) (lf 1613893) (lf 1613893)) (node (lf 188022797295638) (lf 2064564) (lf 188022797295638) (lf 188022797295638)))) (node (node (node (lf 1335443) (lf 16846135515) (lf 13087801408) (lf 1335443)) (node (lf 102814874558611) (lf 1941613) (lf 102814874558611) (lf 102814874558611)) (node (lf 16174686353) (lf 140754468946140) (lf 16174686353) (lf 16174686353)) (node (lf 8560262142083443769540) (lf 15033491552) (lf 8560262142083443769540) (lf 8560262142083443769540))) (node (node (lf 10268778629) (lf 1826911) (lf 2064579) (lf 10268778629)) (node (lf 123708011454623) (lf 62129856897071) (lf 123708011454623) (lf 123708011454623)) (node (lf 532535) (lf 141303419248833) (lf 532535) (lf 532535)) (node (lf 778319) (lf 14228324376) (lf 778319) (lf 778319))) (node (node (lf 14026940553) (lf 9445746397716005191840) (lf 14026940553) (lf 14026940553)) (node (lf 15369412773) (lf 132507057660081) (lf 15369412773) (lf 15369412773)) (node (lf 1144019321196232862) (lf 3490145) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 14295916691) (lf 12886376512) (lf 14295916691) (lf 14295916691))) (node (node (lf 117110136283269) (lf 9076870068535266394310) (lf 117110136283269) (lf 117110136283269)) (node (lf 1062946280693858444) (lf 17114783975) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 125908377215173) (lf 3473791) (lf 125908377215173) (lf 125908377215173)) (node (lf 8191327264458147414166) (lf 1597494) (lf 8191327264458147414166) (lf 8191327264458147414166)))) (node (node (node (lf 4630585349) (lf 53332555702301) (lf 15302393920) (lf 4630585349)) (node (lf 86441664369572614550798358) (lf 139104127639781) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12148170899) (lf 210015244632158) (lf 12148170899) (lf 12148170899)) (node (lf 8560262142083443753096) (lf 2064519) (lf 8560262142083443753096) (lf 8560262142083443753096))) (node (node (lf 13490135177) (lf 69825498701855) (lf 1736911) (lf 13490135177)) (node (lf 123708011454609) (lf 132507192058031) (lf 123708011454609) (lf 123708011454609)) (node (lf 1126004372998078618) (lf 3211535) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1958095) (lf 126454038577176) (lf 1958095) (lf 1958095))) (node (node (lf 117108257235091) (lf 15504007331) (lf 117108257235091) (lf 117108257235091)) (node (lf 15503581351) (lf 9445818464106941382832) (lf 15503581351) (lf 15503581351)) (node (lf 1153027620231053472) (lf 3457383) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 119311307415701) (lf 1474639) (lf 119311307415701) (lf 119311307415701))) (node (node (lf 47832447049751) (lf 9076870068535266164902) (lf 47832447049751) (lf 47832447049751)) (node (lf 12819226791) (lf 17114833147) (lf 12819226791) (lf 12819226791)) (node (lf 7822338331541218279556) (lf 11543830572) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 9076798001593970114710) (lf 1736758) (lf 9076798001593970114710) (lf 9076798001593970114710)))) (node (node (node (lf 13221666949) (lf 139103053766813) (lf 1597519) (lf 13221666949)) (node (lf 12819095707) (lf 139104396091565) (lf 12819095707) (lf 12819095707)) (node (lf 12148162724) (lf 9445881521099734106302) (lf 12148162724) (lf 12148162724)) (node (lf 1794243) (lf 12080840728) (lf 1794243) (lf 1794243))) (node (node (lf 1187975) (lf 140202699612319) (lf 16107864176) (lf 1187975)) (node (lf 15235080355) (lf 8855513644349823500462) (lf 15235080355) (lf 15235080355)) (node (lf 69823350956087) (lf 3375433) (lf 69823350956087) (lf 69823350956087)) (node (lf 132505178579145) (lf 12080873500) (lf 132505178579145) (lf 132505178579145))) (node (node (lf 99516339658901) (lf 1062977070778040484) (lf 99516339658901) (lf 99516339658901)) (node (lf 127555161342116) (lf 2023603) (lf 127555161342116) (lf 127555161342116)) (node (lf 1614019) (lf 3457393) (lf 1614019) (lf 1614019)) (node (lf 972894631594852500) (lf 15033860192) (lf 972894631594852500) (lf 972894631594852500))) (node (node (lf 963857191810515078) (lf 16175145191) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 62125695688749) (lf 17114816747) (lf 62125695688749) (lf 62125695688749)) (node (lf 127008023060679) (lf 12483354682) (lf 127008023060679) (lf 127008023060679)) (node (lf 119311441666201) (lf 15435874358) (lf 119311441666201) (lf 119311441666201))))) (node (node (node (node (lf 1335429) (lf 6376104027) (lf 14228602938) (lf 1335429)) (node (lf 972861642219094152) (lf 16175145161) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12953460909) (lf 141304224653533) (lf 12953460909) (lf 12953460909)) (node (lf 1477224663142154248) (lf 1695879) (lf 1477224663142154248) (lf 1477224663142154248))) (node (node (lf 1630343) (lf 139103053717661) (lf 1867971) (lf 1630343)) (node (lf 53328528793629) (lf 1957999) (lf 53328528793629) (lf 53328528793629)) (node (lf 4228309031) (lf 141304224686305) (lf 4228309031) (lf 4228309031)) (node (lf 14832738501) (lf 109961363914776) (lf 14832738501) (lf 14832738501))) (node (node (lf 1433759) (lf 1585320401457348640) (lf 1433759) (lf 1433759)) (node (lf 12148121765) (lf 1657386792661942320) (lf 12148121765) (lf 12148121765)) (node (lf 106115691405471) (lf 3424599) (lf 106115691405471) (lf 106115691405471)) (node (lf 8265082710607389065360) (lf 13087637548) (lf 8265082710607389065360) (lf 8265082710607389065360))) (node (node (lf 99516339626117) (lf 196819964190758) (lf 99516339626117) (lf 99516339626117)) (node (lf 129205167022243) (lf 1859763) (lf 129205167022243) (lf 129205167022243)) (node (lf 1459208065340948484) (lf 3219847) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 188022327394326) (lf 17047126142) (lf 188022327394326) (lf 188022327394326)))) (node (node (node (lf 1597587) (lf 14832853147) (lf 13893107776) (lf 1597587)) (node (lf 120409073868947) (lf 62129722712109) (lf 120409073868947) (lf 120409073868947)) (node (lf 132504104607889) (lf 139105000063196) (lf 132504104607889) (lf 132504104607889)) (node (lf 8560226109437932765320) (lf 1867911) (lf 8560226109437932765320) (lf 8560226109437932765320))) (node (node (lf 110511187370117) (lf 69825498701915) (lf 17047249022) (lf 110511187370117)) (node (lf 106113677893785) (lf 132507192090855) (lf 106113677893785) (lf 106113677893785)) (node (lf 450585) (lf 3178761) (lf 450585) (lf 450585)) (node (lf 1712335) (lf 117657945423896) (lf 1712335) (lf 1712335))) (node (node (lf 14027202705) (lf 15504023779) (lf 14027202705) (lf 14027202705)) (node (lf 15369281669) (lf 9445818464107210014928) (lf 15369281669) (lf 15369281669)) (node (lf 1581121) (lf 3514795) (lf 1581121) (lf 1581121)) (node (lf 14698602707) (lf 1474627) (lf 14698602707) (lf 14698602707))) (node (node (lf 6641530511650192507012) (lf 9076870068535266394278) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11879702695) (lf 17114783959) (lf 11879702695) (lf 11879702695)) (node (lf 117111478853765) (lf 3506559) (lf 117111478853765) (lf 117111478853765)) (node (lf 9076798002144061571222) (lf 13422362678) (lf 9076798002144061571222) (lf 9076798002144061571222)))) (node (node (node (lf 10000343173) (lf 123709890978005) (lf 131954281152576) (lf 10000343173)) (node (lf 10805829783) (lf 139104396091621) (lf 10805829783) (lf 10805829783)) (node (lf 12550824099) (lf 210015244632126) (lf 12550824099) (lf 12550824099)) (node (lf 12175328519692063703106) (lf 17046757502) (lf 12175328519692063703106) (lf 12175328519692063703106))) (node (node (lf 918820095555379332) (lf 123710025195735) (lf 1867983) (lf 918820095555379332)) (node (lf 11208532131) (lf 140203907735727) (lf 11208532131) (lf 11208532131)) (node (lf 1126002723126591642) (lf 3244303) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1712209) (lf 131951596797976) (lf 1712209) (lf 1712209))) (node (node (lf 99516339626131) (lf 130307497681061) (lf 99516339626131) (lf 99516339626131)) (node (lf 1035923583015338118) (lf 9445818463007429755056) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1153027620231053472) (lf 3506535) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 121510330671253) (lf 1695924) (lf 121510330671253) (lf 121510330671253))) (node (node (lf 118207768879251) (lf 132506789404901) (lf 118207768879251) (lf 118207768879251)) (node (lf 16040452263) (lf 16980599019) (lf 16040452263) (lf 16040452263)) (node (lf 8412670172895966150788) (lf 1474567) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 119311441764553) (lf 14362001462) (lf 119311441764553) (lf 119311441764553)))) (node (node (node (lf 13221798021) (lf 139103322218709) (lf 1695939) (lf 13221798021)) (node (lf 12819095703) (lf 139104127590605) (lf 12819095703) (lf 12819095703)) (node (lf 12148162708) (lf 9445881521099733975230) (lf 12148162708) (lf 12148162708)) (node (lf 1925315) (lf 10200989720) (lf 1925315) (lf 1925315))) (node (node (lf 1302673) (lf 140202699579551) (lf 2064596) (lf 1302673)) (node (lf 11611185315) (lf 9372026984762365821102) (lf 11611185315) (lf 11611185315)) (node (lf 34638576148527) (lf 3490121) (lf 34638576148527) (lf 34638576148527)) (node (lf 132506252353741) (lf 10469425180) (lf 132506252353741) (lf 132506252353741))) (node (node (lf 117108525703317) (lf 1044961022799544484) (lf 117108525703317) (lf 117108525703317)) (node (lf 127554490237064) (lf 2056419) (lf 127554490237064) (lf 127554490237064)) (node (lf 1630403) (lf 3482023) (lf 1630403) (lf 1630403)) (node (lf 990909030104334484) (lf 1867956) (lf 990909030104334484) (lf 990909030104334484))) (node (node (lf 1253401) (lf 15638257865) (lf 1253401) (lf 1253401)) (node (lf 62125695672337) (lf 17114816731) (lf 62125695672337) (lf 62125695672337)) (node (lf 7896134315035445444742) (lf 12886007872) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 123709622493385) (lf 16107044918) (lf 123709622493385) (lf 123709622493385))))) (node (node (node (node (lf 1597573) (lf 14967087323) (lf 15302344762) (lf 1597573)) (node (lf 972865490711117960) (lf 1630363545496281130) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 12953460881) (lf 1153060609606910172) (lf 12953460881) (lf 12953460881)) (node (lf 1477224663142137864) (lf 1736839) (lf 1477224663142137864) (lf 1477224663142137864))) (node (node (lf 1122313) (lf 8265136760400524181660) (lf 15436636262) (lf 1122313)) (node (lf 53330676293661) (lf 62129856929895) (lf 53330676293661) (lf 53330676293661)) (node (lf 4228309015) (lf 141304224686273) (lf 4228309015) (lf 4228309015)) (node (lf 15906480325) (lf 10201194520) (lf 15906480325) (lf 15906480325))) (node (node (lf 927837191354318982) (lf 1585320401457250336) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 15369347237) (lf 1657386792527724592) (lf 15369347237) (lf 15369347237)) (node (lf 140200686117039) (lf 3490135) (lf 140200686117039) (lf 140200686117039)) (node (lf 14430150867) (lf 1474614) (lf 14430150867) (lf 14430150867))) (node (node (lf 117108525670533) (lf 196819494158374) (lf 117108525670533) (lf 117108525670533)) (node (lf 1053937981860438178) (lf 1728691) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 117111747322053) (lf 3359103) (lf 117111747322053) (lf 117111747322053)) (node (lf 1540282755446259734) (lf 12482723894) (lf 1540282755446259734) (lf 1540282755446259734)))) (node (node (node (lf 1597603) (lf 1810525) (lf 14228652096) (lf 1597603)) (node (lf 981871590655615122) (lf 62129722466349) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12550840499) (lf 140754468831452) (lf 12550840499) (lf 12550840499)) (node (lf 8560262138234951729288) (lf 15436144742) (lf 8560262138234951729288) (lf 8560262138234951729288))) (node (node (lf 10268844169) (lf 69825498701911) (lf 15302459464) (lf 10268844169)) (node (lf 106113677861009) (lf 140203907735787) (lf 106113677861009) (lf 106113677861009)) (node (lf 532505) (lf 3227913) (lf 532505) (lf 532505)) (node (lf 1695943) (lf 123155503644696) (lf 1695943) (lf 1695943))) (node (node (lf 7674638256168252833928) (lf 15772459235) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 125906229436549) (lf 9445818464107210014896) (lf 125906229436549) (lf 125906229436549)) (node (lf 140750441922736) (lf 3359079) (lf 140750441922736) (lf 140750441922736)) (node (lf 14430134419) (lf 1597620) (lf 14430134419) (lf 14430134419))) (node (node (lf 7822122132367603810436) (lf 8781695141208057757862) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 16040468655) (lf 16577781975) (lf 16040468655) (lf 16040468655)) (node (lf 125908377247941) (lf 10201653272) (lf 125908377247941) (lf 125908377247941)) (node (lf 9076770979996205891734) (lf 647222) (lf 9076770979996205891734) (lf 9076770979996205891734)))) (node (node (node (lf 13221568645) (lf 139103322218715) (lf 139650862661696) (lf 13221568645)) (node (lf 12819112095) (lf 132507057823949) (lf 12819112095) (lf 12819112095)) (node (lf 12550824083) (lf 210015244501054) (lf 12550824083) (lf 12550824083)) (node (lf 1679555) (lf 85772107743256) (lf 1679555) (lf 1679555))) (node (node (lf 918828892453707908) (lf 140202833862875) (lf 16107823216) (lf 918828892453707908)) (node (lf 12013838499) (lf 140203773485287) (lf 12013838499) (lf 12013838499)) (node (lf 1564735) (lf 3440927) (lf 1564735) (lf 1564735)) (node (lf 62128917192781) (lf 16912678936) (lf 62128917192781) (lf 62128917192781))) (node (node (lf 117108525670547) (lf 130307497435301) (lf 117108525670547) (lf 117108525670547)) (node (lf 15637815461) (lf 2023651) (lf 15637815461) (lf 15637815461)) (node (lf 140750441808032) (lf 3441003) (lf 140750441808032) (lf 140750441808032)) (node (lf 990910679573217476) (lf 1736884) (lf 990910679573217476) (lf 990910679573217476))) (node (node (lf 118208171548823) (lf 15638257893) (lf 118208171548823) (lf 118208171548823)) (node (lf 16040583343) (lf 16980599003) (lf 16040583343) (lf 16040583343)) (node (lf 1630279) (lf 1474695) (lf 1630279) (lf 1630279)) (node (lf 119311441764505) (lf 15033172022) (lf 119311441764505) (lf 119311441764505)))) (node (node (node (lf 73735) (lf 139103322218701) (lf 1736899) (lf 73735)) (node (lf 14966579351) (lf 139104127590573) (lf 14966579351) (lf 14966579351)) (node (lf 99517749035156) (lf 141304359002305) (lf 99517749035156) (lf 99517749035156)) (node (lf 1925339) (lf 102264782405656) (lf 1925339) (lf 1925339))) (node (node (lf 1433745) (lf 9371954918371161129118) (lf 16107995248) (lf 1433745)) (node (lf 12148056227) (lf 9372022478413690945710) (lf 12148056227) (lf 12148056227)) (node (lf 34638576148511) (lf 3195211) (lf 34638576148511) (lf 34638576148511)) (node (lf 132505178579089) (lf 13087506460) (lf 132505178579089) (lf 132505178579089))) (node (node (lf 99516071190661) (lf 1062975421309026468) (lf 99516071190661) (lf 99516071190661)) (node (lf 127555161342088) (lf 2056403) (lf 127555161342088) (lf 127555161342088)) (node (lf 1728707) (lf 3252619) (lf 1728707) (lf 1728707)) (node (lf 1761367) (lf 15436513382) (lf 1761367) (lf 1761367))) (node (node (lf 88520954929289) (lf 132506789388489) (lf 88520954929289) (lf 88520954929289)) (node (lf 12953460911) (lf 16846250171) (lf 12953460911) (lf 12953460911)) (node (lf 8486430125394151096454) (lf 1597575) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 123709622493337) (lf 2064438) (lf 123709622493337) (lf 123709622493337))))) (node (node (node (node (lf 1204359) (lf 14832853203) (lf 131953878499386) (lf 1204359)) (node (lf 32437673631771) (lf 15906726059) (lf 32437673631771) (lf 32437673631771)) (node (lf 16174817457) (lf 140754468946156) (lf 16174817457) (lf 16174817457)) (node (lf 114912455614601) (lf 14362402902) (lf 114912455614601) (lf 114912455614601))) (node (node (lf 9739988966106397196292) (lf 9298167940976811278492) (lf 16107724912) (lf 9739988966106397196292)) (node (lf 106113677910169) (lf 69826572574823) (lf 106113677910169) (lf 106113677910169)) (node (lf 3691307031) (lf 141304224555201) (lf 3691307031) (lf 3691307031)) (node (lf 15906611405) (lf 13892780056) (lf 15906611405) (lf 15906611405))) (node (node (lf 1187857) (lf 1585320401323032608) (lf 1187857) (lf 1187857)) (node (lf 12148056197) (lf 132507192107185) (lf 12148056197) (lf 12148056197)) (node (lf 140200686117023) (lf 3375457) (lf 140200686117023) (lf 140200686117023)) (node (lf 14698586323) (lf 12483723322) (lf 14698586323) (lf 14698586323))) (node (node (lf 117110136348821) (lf 131407143297191) (lf 117110136348821) (lf 117110136348821)) (node (lf 1417261) (lf 1126035161941164210) (lf 1417261) (lf 1417261)) (node (lf 112713432342661) (lf 3383707) (lf 112713432342661) (lf 112713432342661)) (node (lf 9076798002144061571270) (lf 12885426230) (lf 9076798002144061571270) (lf 9076798002144061571270)))) (node (node (node (lf 873787397950718084) (lf 53332555816989) (lf 123158187999296) (lf 873787397950718084)) (node (lf 1286173) (lf 139104396091627) (lf 1286173) (lf 1286173)) (node (lf 12148170915) (lf 2089087) (lf 12148170915) (lf 12148170915)) (node (lf 8560262142083443769480) (lf 16107233392) (lf 8560262142083443769480) (lf 8560262142083443769480))) (node (node (lf 13490069641) (lf 53332690001951) (lf 16913072200) (lf 13490069641)) (node (lf 123708011454617) (lf 140203907735783) (lf 123708011454617) (lf 123708011454617)) (node (lf 1126004372998078634) (lf 3162383) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1827023) (lf 15302066200) (lf 1827023) (lf 1827023))) (node (node (lf 99516071190675) (lf 15369789603) (lf 99516071190675) (lf 99516071190675)) (node (lf 15503515811) (lf 9445818464107209818288) (lf 15503515811) (lf 15503515811)) (node (lf 140750441922720) (lf 3424615) (lf 140750441922720) (lf 140750441922720)) (node (lf 14698569875) (lf 13423247432) (lf 14698569875) (lf 14698569875))) (node (node (lf 1237015) (lf 9076843046387410583718) (lf 1237015) (lf 1237015)) (node (lf 12819226795) (lf 139654554501334) (lf 12819226795) (lf 12819226795)) (node (lf 125908377182341) (lf 10470088732) (lf 125908377182341) (lf 125908377182341)) (node (lf 9076798002144061472918) (lf 1695798) (lf 9076798002144061472918) (lf 9076798002144061472918)))) (node (node (node (lf 11074183301) (lf 139103053766869) (lf 13423370312) (lf 11074183301)) (node (lf 14966595743) (lf 139104396091597) (lf 14966595743) (lf 14966595743)) (node (lf 837768498751226002) (lf 9445881521099734106334) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 1794253) (lf 94568200896536) (lf 1794253) (lf 1794253))) (node (node (lf 9961593105864873607174) (lf 140202699612375) (lf 1867988) (lf 9961593105864873607174)) (node (lf 12013854883) (lf 140203773485231) (lf 12013854883) (lf 12013854883)) (node (lf 69823350956091) (lf 3227973) (lf 69823350956091) (lf 69823350956091)) (node (lf 62128917192777) (lf 139648178307096) (lf 62128917192777) (lf 62128917192777))) (node (node (lf 117110136283283) (lf 1062977070778040516) (lf 117110136283283) (lf 117110136283283)) (node (lf 96768164659336) (lf 2023635) (lf 96768164659336) (lf 96768164659336)) (node (lf 565315) (lf 3375473) (lf 565315) (lf 565315)) (node (lf 990910679573217428) (lf 14362771542) (lf 990910679573217428) (lf 990910679573217428))) (node (node (lf 711652314142883974) (lf 132506789404873) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1450033) (lf 16980598971) (lf 1450033) (lf 1450033)) (node (lf 56630687899719) (lf 1105974) (lf 56630687899719) (lf 56630687899719)) (node (lf 123709622509721) (lf 1867830) (lf 123709622509721) (lf 123709622509721)))) (node (node (node (lf 1237127) (lf 139103322218653) (lf 14362894422) (lf 1237127)) (node (lf 14966841503) (lf 139104127393965) (lf 14966841503) (lf 14966841503)) (node (lf 99517749035156) (lf 141304358904001) (lf 99517749035156) (lf 99517749035156)) (node (lf 1053962173398220994) (lf 105563317338136) (lf 1053962173398220994) (lf 1053962173398220994))) (node (node (lf 1302663) (lf 1843297) (lf 2064612) (lf 1302663)) (node (lf 15369281699) (lf 1974385) (lf 15369281699) (lf 15369281699)) (node (lf 69823216705591) (lf 3244363) (lf 69823216705591) (lf 69823216705591)) (node (lf 132505178546321) (lf 12081004588) (lf 132505178546321) (lf 132505178546321))) (node (node (lf 117108257235077) (lf 1892455) (lf 117108257235077) (lf 117108257235077)) (node (lf 127555161325704) (lf 2056371) (lf 127555161325704) (lf 127555161325704)) (node (lf 1859779) (lf 3449251) (lf 1859779) (lf 1859779)) (node (lf 188022797295686) (lf 16107602032) (lf 188022797295686) (lf 188022797295686))) (node (node (lf 720660063086346376) (lf 16175145189) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 16174686383) (lf 16846119099) (lf 16174686383) (lf 16174686383)) (node (lf 8486466157489704943750) (lf 13422878792) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 119311307448473) (lf 17046683702) (lf 119311307448473) (lf 119311307448473))))))
set_option maxRecDepth 524288 in
private def p2472822 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xa1e063812081730a1c05c4315851e0e4a17fc10f023508c60e684aa801300b403f4007800e00220d4c1a90461002617f800885cb092c19f418185260c52029c05900a505fe14884168047008c0bf417d804605f2077c05d018e0472045c1b7030100260458115001200040ce82e501de04ca074c29d01d10d4e0b7825d079a093410b8221000909ae13a842482f70a4418340eb804605ea06fc12b0789005e15383528027000c00980170032037c12d80eb0496008211ec251019e09aa070c2a501c208f2251c1c9094602f4063815c8917032c06f4485817a031c1a2445d821e1172098c2f7021a04c223fc3bb06fe046408d80bd00c511d60648474834b06940b940ef81de0392233c28701c9112e01780de802b00540b9435382ee08b41a94117801a002c002819f022e100219ec1b7048108ae0fa844a841f083c1158240862b09cc23c4243862a0cf412140178026005c06d4435836e121a0c1c177030510ce0db8244832305a40c84431838a0752215c21703ad10a60b58488880b0bd410b830886a709841a98403865e077a1bcc2f5061102d605a840508060f1c02b806906f2109e0878498816b02d420141c185260c1c0e082db04ad107e08e84a10222043c20f4425849609ba05ac3c7080a046c090835f016a03341bc442383b60954185442183fe076220fc16f02b1022608a808902611076084848a862305a412d82e103b104f618884490581018e1dd806306dd04ee09e813b0385073e0e7811105cd106e088836e84b310c412c441985260c121c4c389082f0a4c14d8435001a0014005800e871310f42198297001a00141c4440b87be0a4c1ed440985e60bd41c3405380a6018c1b8440182ba057c17343e9853a0c2a1e6c48504b90f0e1798291061509660028258870b102c1c243bd85360a441c343a1826e120a1c3c3d3070d0e4e1f7800d000a002c1b7439189060fca1c7c26904de03cc15d438d854e0c4a118c22b04620cc21c4c00b06950e1e006800b000a0d721c2c00d001600141b04383821e0dea1bfc11108cd0966006837e83d7096c12c81a502e107a60f481eb05da05f21c0c1a7034a076a172c2ff070204c200fc08500fe07d400f427185ca076a136c26d05aa09c21c0c08b03310dfe005835a801f0e3c007437d87120f321bdc39107850dc61b683a086df0ddc1de436186f60d821aec37506b90d6e1c2841c86b30e1c1ad4355871a0d621a8c36f06a90d2e1c58350868b0e4c1a5433b86e20d12199c37f0675067e1c1819e835b0e04199415b8046056a0bfc1ad02fd05ee0d6817a82fb06b40be433587060cd20cfc37d033d0036006819e800b00140cf400b8016067a007c427001d0f36210800e878710a400743a18742003a1dec3e9001d0d86204800e86bb0f34007435b883e003a1acc425001d0d561de800e86a3108c007434b8856003a1a2c3c3001d0cee20b800e866b106c00743338832003a0ccc199001d056e0ad800e82bb05740074195832a003a0acc159001d057e0af800e806f0d8401b432f86960d1217ec34b06750ae61ad8358850b0d6c1a8423d86aa0a12048c335012100de197803683870ccc01b41c182b211fa0d8c15f0801058e141835c805707fc015402782ae058a00ec01d004d05c60ac8170835706ac0e140798356070200fc01f00f101de00f807681a706c415c40218042034a0d7c1af04790aee0d882ba82ff056c0bf417b82b605ea15ec1b1057905f60ad817c85af0bb40bc826883df0b5412e40b985fa04ba05bc0b9016e0b9a0f4c1e905ae07ba104c209041604c20b9c15902e512ae03981ea840f081c10281e688bf041422f44a9820a0552026c02d0099129e083815486bb042401780dc866f0d7419b432d86ba0cb2252c2970609128e172811e8943047417281d8893f018408d449d85be12660648118867f09cc12c4193867e064a220c2f109320e4c21582df08820ffe1db812b07fd126e16f8118882b105409483fe89330bc41f1449784ea096224ac10705a5123614182d28903092c13a848c88ff11fc18381a309010d9e10b849486830d9c1a04495838e076a249c0cb02de096a248c28f0595123e0e381d4891b02fc12c448b81fe0112244c05f03b100ae015816b0319042e0858101008911fe1868309051e0a5c23f4487854e0b02242c2db0615113618e844c8287043408c41418282050a241c22d0629119e029811a881f119c207448185e611fe17a819e88fb05140a380448167037405980de88f703fc06e44798496095a23bc29d04b111d6149825888e704a41cd4471834a068c182446f82f20bb40f6446d83920762235c129078911a609483f088cf04a41fa446582aa02540a6446382d2096a230c00f02b2056c0c641438286011222fc0fd0089117605e811888030b84127840103b1116e088804f0235116614e8306883b10740074457870a10c4022440180a2003a1bcc40106f2003a22ac06108a70324090436380c207fc041433d86ca0d1a198c03703260cc41b1833c88a30b6408e444f84460c22226c2f1060d0d261a58348889707140f6444986ca0d5a1afc11100ae046a1a7c35f069d0d961b38364888f0bdc173434386be0d0a222c0510392075a1a6c067023d08461b3834c8337066c00741b5836a0844123444382d20752220c1190236013c02e80bd001d) (ReplayFast.packedGroup 6 0x4da0fbc1f7026d08d611a8136837706ec09b421d843a04da10fc21f026d0ca6194813683fb07f409b421b843604da191c323026d0c861908136864f0c9c09b41fb83f604da1b6c2ab09210a0e1928282859b0bb40bc826e836305a40ff81b0810b02b40424283820e05aa127c24f02bd090e12582e683a3074408e419f84e6103a039c17900e505060f9836c826f0f6422e8141033e0f6402e8136833f0fd409583ac82830f6408d8121022212f208ac279064a041c14782ab0599026e0ff824281270c94252407780ee026c0498150801f116c007404d820a0132089c4070282044c0cf83b3093e0f7a089c113022a003a0a0c283079a0f7a01cc0390281107e01c843c82cb00e40b2441d80721072121c039048505ae01c816a818f00e406344018072128a1fcc039096901d601c807487d700e420042a180720a821f3c039083d056601c815882bf00e40af4199807206621eec03908c1066e01c819a82bb00e40ae4195807206521aac03908f9042e01c810a836300e40d8404580720112141c06907bd052e067826c825b07cc0f34063807204b41b8814b032a06640cd830f00c611a411f81fd07d60242017c283037e00ba12fc25f07b907360e68354869b0d341aa423d847a0d521f2c3e506a90296052835482e305c41aa438f88ea0d521c5c25f08fd09ae135835485af0b5c1aa4377871e0d520c0c18106a90dd6240835486db11bc1aa40d181a20d52133c26706a9033e067835482f305e41aa42b185620d5215ac2b506a90aae155835484a309441aa42e985d20d52176c2ed06a909e613c835484eb09d41aa427b84f60d5213bc27706a9034e12f80d28043097c010426d84da0d52137c26f06a909a61348354855f0abc1aa424b84960d52011c25f00450af612f82bc82fb097c0be427384e60d52177c25f05dd0106083827f05a500fe18e8308807300e4020803f08ae0e2c1ba8377025611541b6414182d6053c082814087bb03d415e418d83fe06321aac35507b90ec6014848a83af07140fa81d686ab0fe409583b108b611741f783548787043424c436780d204821a1c3c302de0d9c002427d864a0c1a0e6c24b092d01ce0e6807303d908a60b780cd045209720b5c155029a02b40a0416582d6059422f424384860a040c68493017e056a117c0df0731079622583e7073d067e09583fa8123067c0068005001605640ae81d4810f08bc04381e5068602420e0c27d03810f9e09583e680ab01540ed4477842e12da152c2a504c111ce14d808088e3105408d446385ee0c22225c12d08e510f606680c102b909960bb82648713124c1bd429582da0a520c5c1bf091905fe0bf8389051e10f2017c02f03150d36238829b08f10c5616e82f305ea0c52188c10d06990a5614a8256848705a4140846304860c42215c2f7061510a617b83e8883b006c0ac431582da0752032c2970629015602a806506e11056034805706e10f9613a83e481c30a2c070440f864a0702009c0cb0025029612580a487e707fc2144009815a00221f5c21b09550f96125847686770ef4185404f80ba013c1bd417388e205ca063c283083a112c0224085805a0212061c0c706a102f606180bd018e0cea1d0c111067505c620c817103010a7e14f830a872301741bec0cd0241018e0318414868b117422d8485074e0d12121c05f036108a6171811c83d30444027811c826f116c1be4063881e018c0f48063079103be0e3842a814b09d412d406380c61322041c0c706f5018e26383e508d604a4077813700c60fcc1c8822d07420dac0188363065e01bc0f0406380c207140eb820d01de018c052813706ee090c1148083067e04821f2c4c703ea07fc09483a1878a0fcc1f580ef045a018c1f280a507420dac172834907f210cc1fd83f708eb09e423a44c7898e0fc2264c12907f911d61258474898f04a420644bb88ba116c1ad84bb074d07a622e845b07de0d82041c04f039a01cc041803103d103be086845d023603bc027836e80c7018c1dd433f817a0cfa262c22d0679026609780990265130e10b816c8133026404644ab842e12aa223c10d088d130614e84b8826f04e409b83e4831b00c40b48281031912fe00b800e897b02f4063837c897702f4063835a880702f4063835885cb05dc201836a82e3068c0c0829302e2006c17244b985ee0c1a200c05700d2100225bc221010300140068080891305bc24444b5815a029c02244b380e6020a23bc0c508ed0206005837080eb02040428075005a0112258c005001600341a5404b80960b32255c221095512be0e682e6895b0014005800d06b112ae0058005001a0df20b6c16f02da067c22fc00b001a05620c2c16103090cd60e2833485430a8422f435385420d4a08bc2a1022d070615081c0883b0a8420e400585420012005c2a100150036150800c88fb0a8423e410b8542042a0a0c2a10281011615080448033075400c81d687a7012402580dc866b07cc221408b82ee022a150c2a107a6117422d833507df031c1d3c05d02410a861d3812b07dd02ee05f80bb05410b060db82c088ff0f7c1c683dc87230e441fa4425860e069c184437f842e08841c9406388fe023c1bf8063018e105a031c1210232043c031427182de09c20d0c2d103420b3208fc0c1023d106e147830c882f043c20d43cd821a046a19fc0c706dd)) (q (ReplayFast.packedGroup 6 0x40e08180b881cb039c072411f853202e2069c29d017102ce06483e6814f07dc09b400f87f604ac1d9800f07bd021e07a80d2801f0fbc22e800e80d704ec043806a80eb02cc05c40438086029c03a401983ea0714218844500320562015c2ed00e605e4018827b004a00ac1ee40c78662116c213808102de0562060c2e107e606c2040c0610942107c0ec407f82ce05ca029c10f023d00fe09880b5073601fc1d7803f0536068c22680c700a60b8c24c405384ba0cdc06080cd06e100fe01f83af073604c405a80810522093422680c7066e014c0e282e7021e0dc4066835280a70e6c01f807f075e0204148844d0262093405a80c7066e089409a810f06e2014c1be413589320eba03fc03f02620c2c1d7829108e500fe1cd8131016a04d401f830906160c941d780c7039601fc1ce844704a6050a03fc0b50736031c1d983b700fe0cd41d4407f873604fc0e5830b0512065c05a83a3036e0c541258243039e043c1b8807f075104d610b83a882530c84094406788ba019a098c2df07520e6422e847082530c0405440b5825202d41d74129864e04a205ac0b502f604c2094c39b02520e7a098c215043a0202097c27705ad04961f480b8821b04341e240fd830206b426180fc82270034002800b02b50316128815e8167015422c4049818a02e201ec2d1034200860d583d3007a01240598020821b04a41e440fd80aa05c2049c2210125032e0ac825a801300241dd402782ae032c01340e3848e080c122404b809606aa063c3b7000e0eaa061c2db07a902f61eb8039800e0f1200bc16b002e00e205cc3bf078204ac1cb845b017a048408c805d017102660fd80988173043c1d040b580aa0c22046c3270491009613d80248113085c247406f864e055200dc02f0036031a014c1c902b9009612880cf05990026004812b072900261dc845b08ba0d4406183a6800f001c004813f004a02d41e1843e804b001c1f0401781fa0fe2003c12b00520f541ed8009027e02d409a8139002e009417b822d03ba0e64037820d06160cec2148289038e001c04480eb079e06dc09e82a3049609d4249814b033102260ff844280df00a41cc83d507b6002409f80b5026a04e400b8025045a09d409281e106820d1c120833d03660f3c01881ff032100a6004813f016a04d417b810d025e0a5424f8029085604ac23b80e300cf105422983ae8053002409f80b5026a00a4086849f00ce04ac1d74067821a02e417b8131053a0a6c03f806f01120c44033841f084501be086806f000e109c0cc407f80d20d0a037c00b001a0232014c10d017204c417b82090606069c0058259001a12c422784c101190096012841308220e3c1e4402585ee00a4086806f064a0092037c463097208240bf402987be102c13e4025822610e2011c3250551005e0958009027204fc18781dd05de02d40ee802300520e641e480250506005c1ef4029821a0bdc0a183cd08ba03241f58436801308b40ee812902560024011848306d60da4172832f050a00940f0806f024e098c1538029038601fc1cf83af07460ecc140840e80ff1154216803106c500a621f843b076a0634217402587aa0e641e7818d07b500260958129045a120c1b5836905fa0cbc1a482b903c2077c037817500120ed421d843f07c209ac125827503d2033c1c44009861e00a41ed83d507320f241258275031a124c1e7819f06ba072402883cf07b609d41258009004a0f7c2058115047e0c9408381ab05a500961168433098a06dc050820d00fe076c0128184833f0f6c13a837502960a2420582a3058100a60cf8411073e1034125827503d20324030849300520d820cfc19f050f11741d7843708b60184143834a84d70ed421d843f07c209ac03080c908a10ca619480af02a5015e02b806903290cde08884ae81ff0d141ff40db81a211ea014c10f0239000e064800300520ec406d80ff00410cce10d830482f701540bd4331884e116c1c8835a81bb02cc01080dc862b121c224838c8603051c1aa82a101620552054c14d029e02a415042db87e20a5609581c389760ea20d6c0550831064e10a821d00c502660e382130885023604680990086119a096c2ed038a04b2065c337019500fe178803e827706b409d416d835a0cc201bc1ad006d032e0d6819280d706b40e1405580aa01ac1ea40bb864e0a52035c0c909360f5402ac2df019601541408499079d018e1c2800b001a0014031405581960bcc17a816d05ba0b6c12b825b09260a6c149830101760324005815b066601ac0c680df00a9032e17982f502da0b6c065825704b603241de40cb85e60bd40b682db0196097424e83bc819709fc13a80cb017e032411783150442102218ac2f305ea05b422082dd062a076c0fe81f500a212fc1ac406b85e60bd40b682dd05360c04005800d000a0c540ed833303fe01aa1bbc12b07690aa6083814c81f30aa407c82c283d303240f4412d82f204b214ac21d061906b614a83d108ba116c1f781ac852b0e9409583ec833f067c125849908a609d422e82d90222004c0cd83768493086c18440878146021a11fc197052901ce0fc8072809b02b40264201847e0802113c23f044d089611f8224835708fc0d54079847e01e20d7c23f035d04de1248136816302c409b40a9815204da119c233026d085610a81368427084c09b40af815e) (ReplayFast.packedGroup 6 0x292002c00507a900260b8805a800b03d400280810219001600580f50032046c00281fd015e037c03740058032010c005811b02120014073805501ea0374040809b01ca02d400b800901d60334137803504d201e4079804d0296006c0228117028e059a021c01901ea07d40e280c900160774029811b0212001407380550136039400b8009019a01e401a804d0036019403181168033002c046800b01ca03d40408005017a07d417680430162031410b80890032027411e80cf02d203b406c404385da03d40fa80e50102037407080d1013210740288231008603ba073c0e70015037e06f8213026d01d608d8074811b015404640f581ea025411740f5845e029407280dd016a11741af8158812f025c007404b849e012a048c091009501be037804a80830104025409b8136012a01dc03b009501ce039804a816702cc02540498092012a069c0d30095039e073804a80eb01d402540f1824a012a05cc0b9009503a60bd804a80ab015402540038006012a072c275009503860e6804a81bb092c02540d186ea012a066c34d00950296052804a80d301a402540cb83d6012a064c4890095004e009804a818f114c02540c5877a012a060c1ef009502fe24c804a816b124c02540b18522012a053c25b0095027e05f804a813b0954025409984ae012a04bc27f00950256064804a810f0a04025400b80160f8404083b480a7012c030845b018e014c09081f5019a0d62040c04b00c2092c13a8493019207a417f80ca804b012c138802480ef07d402884b306b9019e103817303cd001e03d80070975017e22e83f106be0cfc1b3836e80530b64095803e800f117403383ef06be03a4014805f02b2048400381d903ea100a006c2210019019606d8101027a059a02fc06507e10146028805f06b9007e10280868003000402f801e80db03841a782a480bb116c090811900ba043c0cc403181b6110408d81050542006c03640098012046c0a7803102e901b609d816680cb105c24f40398072006a031c10901e2052c0af4059842a02bc032404b87b602d41434039816212a2018c105003500be1f0803900c6003c153831306d20a141ed846b07aa01541e48261010205dc1de8099079d00ae02c8120804b04441c1402381ea05ac06e802d0037050c0a08044802b0ed4005c12b07f9001619280150262042422080ff000a08141844005864a005409881090882057c0a1810b0282011400d8115000a044c00580c504f209a200dc297037a0b3a00ac02505ea0c94183801500960c940838155029a025413b801b05a2061c060802280370ac413381630089005601282f50056012c19281c104ee018c00d82ed060e029c011801504020fe42534023837e0b24018401b80da0c94015804b03820344011801b0089008e0838325005e008a036c02505ea012c1928277060e09b4184820b04de0b8c08f819d04a20ac40728133058e03f2018c465008900be04a8154804b00bc012804b064a01b4018800a805f0c94017806d084a0032017c04b064a0bcc018800c804b012c1928025005e06e40368004805f09dc192836d005e0012018c1b9005f0a5c0b7402580960c940ae819b018a056c0ac819500620bb409782b1005e041c012804500ee07c404f809702a100c60a480628057012c0318325080a0594110802b060e0a3c01884ad000e0dfa018c031013a04b2015c32500960594110840500c60bcc0058005001a0dfc003810706b200c4015807682cb1014031841b061a0c240b2829705ba07540f98149895a001c1c9404b864a030c20282bf02fe012a07ec15502920532025c3250186012c183830d05e60884258404b80c6015407e829304e60d34155804a82eb00240aa4149812a05220b7c2790929016e02d81d681df03bc0b7417383da027604e816e810f03fc0438166811f023c11240ab811e089a01ac08f006900ce0478032801302ac00441718446002202cc05900110526187814882df0c3c0d7416b861e0af20b4c30f057503fe18b80fe82cf0c6c07f415f863203fa0abc32101fd052e15a80fe828f08e407f4145856e03fa0a1c14701fd05060a280fe827b08dc07f413b847603fa09cc2b301fd04d615680fe82630abc07f4129863e03fa08dc31d01fd042617480fe82030bec07f40f185f203fa06dc2eb01fd006e084801a80df0154037400384fe000a060c27901b501a6034822880af015c1c0409b8182026a06fc23501fd02ee1108130805707fc01540b582560fda025c04b0595029e080814d056203c4136409180c207f41f3407f84320022037c33305360a4404840658466029a031c32300c608541bc406380fe03fc032832300de018c0c9829706190196032806f864601b614782f3060d01960328323016a0c1c18680bb05be087c10d80050016041c037811b015e01b205ac06500fe0c8c1c381bb020e0b4c167827904be0ca406f80b480cb04a405a812b00c904a60578323094d024610d81fd012101fe09482f10646092426340158312063c03f801480b7016c00440ff81fe0f8a092c0550249026e0b4809b00a20724210402583f20bb40124081864e0cca039c16903fe01842368080806307140a0402584f600c4012807307b900ee0e8825a803700ec0c5802f00360692074c061082902e607480b882630a7c05c40e787ca02e201ac0e70069))) (q (q (ReplayFast.packedGroup 4 0x1c4035402780aa036c0e28077013e02dc06b400d800a046c00b83c700260f3c0db801900ea00341eb817700da008c19c834706ae022c0c18161002200c40a980a1036a038c013403180aa03dc16182c505460a240af82d50182035404c4023800a05dc1a0821103c6049c132400d800a046c02a801302fa036c018806503ea07140af822b02a60314064807d07f20c1403b8145001900861ef8009045e00140948013012e041c010803d02720fe2010c0050252004c04b810702a600f409a802280130f84117800500260f2c1b983d5078a0f3c05e800900420a9c0db8033006a0d1c1ab820f086a0b0c07c828d051603ec0d4816d014610ca01ac005054e0afc10883650716048c1314033800a07140fa80c900120154009817d01a603c405d81030092019c05c80c10066074c0424021800a0154009840b001e025c1928107012600840204013806a004c1ea401f800a067400f40138136004a00ac0550612010c1834013845e0054009803f05b202fa009c12b010e02fc0638013082d005600a83e100e610ea01ac087012a00d405f82e3014d011619384b908c6010e10a80c48017116c22e804f01060482002c00b000900d605f80c708ba0444009815880330154212805501d20c2403f83868017039405f845d018e0254088801302b2) (ReplayFast.packedGroup 3 0xac22d8003057e018417f8451080204741bd82df004a01a400f80570155002e0028001000e046c005400982ae00e40544007800a000404a8007012212ea003c00700010016002805f000100160008377017e00a40004003800a000422d80950026003c04b80030096029c065815900c202cc087803a8003000400483e102ae0052004c001001200141f083c5008a0f1c09f802e801300041eb822f07c20c9c02c806f01850006002800907c201d408d802100260dcc1e783c5003206dc117807b002e0f1c1ea800d0286006c1508047005a02b4000802707ae05dc011833906ae022c0c180f900220074195832d006e)) (q (ReplayFast.packedGroup 1 0xc0008061018d000623580010791000e0f28001800e00240028001012a00ac003800b00060154184842502420174030808e8007000425d8001012a) (ReplayFast.packedGroup 0 0x186))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2472822 : (runProg 5 (evenMask 217) (s2472822,get4 s2472822 0) p2472822).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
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
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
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
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  intro h28 h58 h59 h60 h64 h84 h91 h94 h122
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u62 := (R u60 (R u58 (R u57 Z2947 57) 58) 60)
  have u50 := (R u60 (R u58 (R u57 Z2948 57) 58) 60)
  have u42 := (R u60 (R u58 (R u57 Z2949 57) 58) 60)
  have u26 := (R u60 (R u58 (R u57 Z2950 57) 58) 60)
  have u124 := (R u60 Z3052 60)
  have u52 := (R u60 (R u58 (R u28 Z3067 28) 58) 60)
  have u44 := (R u60 (R u58 (R u28 Z3068 28) 58) 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2472822 := ⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z2272 u124 124),Z4052,(R u65 Z21 65)⟩,⟨(R Z595 u92 92),(R u84 Z2689 84),(R Z595 u92 92),(R Z595 u92 92)⟩,⟨Z1217,Z3192,Z1217,Z1217⟩,⟨(R (R Z1839 u44 44) u52 52),Z3919,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z2372,Z4090,(R u71 (R u65 Z126 65) 71)⟩,⟨Z758,Z2802,Z758,Z758⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),Z3300,(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨(R u101 Z1934 101),Z3947,(R u101 Z1934 101),(R u101 Z1934 101)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z2456 u44 44) u64 64),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z899,(R (R Z2880 u52 52) u64 64),Z899,Z899⟩,⟨Z1581,Z3716,Z1581,Z1581⟩,⟨Z2058,(R Z4000 u91 91),Z2058,Z2058⟩⟩,⟨⟨Z482,(R (R (R Z2615 u49 49) u52 52) u59 59),Z482,Z482⟩,⟨Z1032,(R u121 Z2942 121),Z1032,Z1032⟩,⟨Z1712,Z3866,Z1712,Z1712⟩,⟨(R (R (R Z2193 u41 41) u44 44) u59 59),(R (R Z4032 u26 26) u62 62),(R (R (R Z2193 u41 41) u44 44) u59 59),(R (R (R Z2193 u41 41) u44 44) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u101 Z2310 101),Z4066,(R u65 Z31 65)⟩,⟨Z631,Z2753,Z631,Z631⟩,⟨(R u84 Z1227 84),(R (R Z3207 u94 94) u122 122),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z1865,Z3926,Z1865,Z1865⟩⟩,⟨⟨(R u84 Z181 84),Z2382,(R Z4100 u62 62),(R u84 Z181 84)⟩,⟨Z794,Z2813,Z794,Z794⟩,⟨(R u60 (R u28 Z1401 28) 60),Z3310,(R u60 (R u28 Z1401 28) 60),(R u60 (R u28 Z1401 28) 60)⟩,⟨(R u37 (R u7 Z1973 7) 37),(R Z3951 u42 42),(R u37 (R u7 Z1973 7) 37),(R u37 (R u7 Z1973 7) 37)⟩⟩,⟨⟨(R u71 Z367 71),Z2484,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u84 Z905 84),Z2901,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R Z1605 u91 91),Z3762,(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨(R u121 Z2100 121),(R Z4019 u26 26),(R u121 Z2100 121),(R u121 Z2100 121)⟩⟩,⟨⟨Z486,Z2641,Z486,Z486⟩,⟨(R Z1128 u94 94),(R u121 Z3036 121),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1752,Z3884,Z1752,Z1752⟩,⟨Z2218,(R Z4037 u91 91),Z2218,Z2218⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z2344,(R Z4073 u50 50),(R u1 Z39 1)⟩,⟨Z728,Z2784,Z728,Z728⟩,⟨(R u121 Z1271 121),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z1870,(R Z3936 u62 62),Z1870,Z1870⟩⟩,⟨⟨(R u84 Z187 84),Z2392,(R Z4115 u42 42),(R u84 Z187 84)⟩,⟨Z804,Z2839,Z804,Z804⟩,⟨(R Z1496 u94 94),Z3384,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u101 (R u71 Z2000 71) 101),Z3955,(R u101 (R u71 Z2000 71) 101),(R u101 (R u71 Z2000 71) 101)⟩⟩,⟨⟨Z470,(R u121 Z2529 121),Z470,Z470⟩,⟨(R u84 Z950 84),Z2910,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R Z1656 u94 94),Z3789,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2158,(R Z4023 u26 26),Z2158,Z2158⟩⟩,⟨⟨Z512,Z2645,Z512,Z512⟩,⟨(R u71 Z1172 71),(R u121 Z3132 121),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1760,Z3902,Z1760,Z1760⟩,⟨Z2222,(R (R Z4041 u42 42) u91 91),Z2222,Z2222⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z2365,Z4083,(R u65 Z70 65)⟩,⟨(R u71 Z745 71),Z2794,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),Z3259,(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨(R u101 Z1898 101),(R Z3942 u26 26),(R u101 Z1898 101),(R u101 Z1898 101)⟩⟩,⟨⟨(R u71 Z319 71),Z2424,(R Z4136 u42 42),(R u71 Z319 71)⟩,⟨(R u65 Z853 65),Z2855,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1560,Z3652,Z1560,Z1560⟩,⟨Z2049,(R Z3962 u26 26),Z2049,Z2049⟩⟩,⟨⟨Z478,(R Z2589 u122 122),Z478,Z478⟩,⟨(R (R u84 Z1018 84) u92 92),(R u121 Z2938 121),(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z3829,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R Z2167 u122 122),(R Z4027 u26 26),(R Z2167 u122 122),(R Z2167 u122 122)⟩⟩,⟨⟨(R Z545 u91 91),(R u84 Z2680 84),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1186,(R u121 Z3142 121),Z1186,Z1186⟩,⟨Z1799,Z3908,Z1799,Z1799⟩,⟨Z2258,(R Z4045 u91 91),Z2258,Z2258⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u37 Z2278 37),(R Z4056 u42 42),(R u65 Z22 65)⟩,⟨(R Z596 u92 92),(R u84 Z2692 84),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u84 Z1219 84),Z3198,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R (R Z1843 u44 44) u52 52),Z3920,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z2374,(R Z4092 u50 50),(R u71 (R u65 Z127 65) 71)⟩,⟨Z762,Z2806,Z762,Z762⟩,⟨(R u28 Z1346 28),Z3304,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R u101 Z1936 101),Z3948,(R u101 Z1936 101),(R u101 Z1936 101)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z2458 u44 44) u64 64),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u84 Z901 84),(R (R Z2884 u52 52) u64 64),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1582,Z3719,Z1582,Z1582⟩,⟨Z2059,Z4004,Z2059,Z2059⟩⟩,⟨⟨Z483,(R (R (R Z2616 u49 49) u52 52) u59 59),Z483,Z483⟩,⟨Z1067,(R u121 Z2943 121),Z1067,Z1067⟩,⟨(R (R Z1737 u42 42) u50 50),Z3868,(R (R Z1737 u42 42) u50 50),(R (R Z1737 u42 42) u50 50)⟩,⟨(R (R (R Z2194 u41 41) u44 44) u59 59),(R Z4033 u26 26),(R (R (R Z2194 u41 41) u44 44) u59 59),(R (R (R Z2194 u41 41) u44 44) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u101 Z2311 101),Z4069,(R u65 Z32 65)⟩,⟨Z644,Z2757,Z644,Z644⟩,⟨Z1228,(R (R Z3209 u94 94) u122 122),Z1228,Z1228⟩,⟨Z1867,(R Z3928 u50 50),Z1867,Z1867⟩⟩,⟨⟨Z182,Z2385,Z4102,Z182⟩,⟨Z796,Z2833,Z796,Z796⟩,⟨(R u60 (R u28 Z1404 28) 60),Z3351,(R u60 (R u28 Z1404 28) 60),(R u60 (R u28 Z1404 28) 60)⟩,⟨(R u101 (R u71 Z1988 71) 101),Z3952,(R u101 (R u71 Z1988 71) 101),(R u101 (R u71 Z1988 71) 101)⟩⟩,⟨⟨(R u71 Z370 71),(R u121 Z2516 121),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u84 Z906 84),Z2906,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1606,Z3763,Z1606,Z1606⟩,⟨(R u121 Z2102 121),(R Z4020 u26 26),(R u121 Z2102 121),(R u121 Z2102 121)⟩⟩,⟨⟨Z487,Z2642,Z487,Z487⟩,⟨(R u71 Z1161 71),(R u121 Z3037 121),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1753,Z3885,Z1753,Z1753⟩,⟨Z2219,(R Z4038 u91 91),Z2219,Z2219⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z2356,Z4075,(R u65 Z63 65)⟩,⟨(R u71 Z736 71),Z2790,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u121 Z1279 121),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u37 (R Z1888 u5 5) 37),Z3938,(R u37 (R Z1888 u5 5) 37),(R u37 (R Z1888 u5 5) 37)⟩⟩,⟨⟨(R Z295 u69 69),Z2409,(R Z4121 u50 50),(R Z295 u69 69)⟩,⟨(R u65 Z840 65),Z2841,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1498 u94 94),Z3385,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2011,Z3956,Z2011,Z2011⟩⟩,⟨⟨Z472,Z2574,Z472,Z472⟩,⟨(R Z969 u91 91),Z2911,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R Z1657 u92 92),Z3791,(R Z1657 u92 92),(R Z1657 u92 92)⟩,⟨Z2161,(R Z4024 u26 26),Z2161,Z2161⟩⟩,⟨⟨Z523,Z2674,Z523,Z523⟩,⟨(R u71 Z1174 71),(R u121 Z3136 121),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1763,(R Z3903 u26 26),Z1763,Z1763⟩,⟨Z2251,(R Z4042 u91 91),Z2251,Z2251⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z2367,Z4084,(R u65 Z71 65)⟩,⟨(R u71 Z748 71),Z2796,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),Z3260,(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨(R u101 Z1899 101),(R Z3943 u91 91),(R u101 Z1899 101),(R u101 Z1899 101)⟩⟩,⟨⟨(R u71 Z320 71),Z2427,(R (R Z4138 u42 42) u62 62),(R u71 Z320 71)⟩,⟨(R u84 Z891 84),Z2856,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1564,Z3658,Z1564,Z1564⟩,⟨Z2051,(R Z3963 u91 91),Z2051,Z2051⟩⟩,⟨⟨Z479,(R Z2591 u122 122),Z479,Z479⟩,⟨(R (R u84 Z1020 84) u92 92),(R u121 Z2939 121),(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z3830,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R Z2168 u122 122),(R (R Z4028 u26 26) u50 50),(R Z2168 u122 122),(R Z2168 u122 122)⟩⟩,⟨⟨Z546,(R u84 Z2683 84),Z546,Z546⟩,⟨Z1198,(R u121 Z3143 121),Z1198,Z1198⟩,⟨Z1813,Z3910,Z1813,Z1813⟩,⟨Z2260,(R Z4046 u91 91),Z2260,Z2260⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u101 Z2304 101),(R Z4059 u50 50),(R u65 Z23 65)⟩,⟨(R Z598 u92 92),(R (R Z2722 u49 49) u61 61),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R u84 Z1225 84),(R Z3205 u122 122),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R (R Z1844 u44 44) u52 52),(R Z3922 u42 42),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩⟩,⟨⟨Z141,Z2377,Z4094,Z141⟩,⟨Z774,Z2807,Z774,Z774⟩,⟨(R u28 Z1347 28),Z3305,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R u101 Z1937 101),Z3949,(R u101 Z1937 101),(R u101 Z1937 101)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R (R Z2460 u44 44) u64 64),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u84 Z903 84),(R (R Z2885 u52 52) u64 64),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1588,Z3722,Z1588,Z1588⟩,⟨(R u121 Z2093 121),(R (R Z4017 u26 26) u91 91),(R u121 Z2093 121),(R u121 Z2093 121)⟩⟩,⟨⟨Z484,(R (R (R Z2618 u49 49) u52 52) u59 59),Z484,Z484⟩,⟨(R Z1072 u69 69),(R u121 Z2944 121),(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨Z1749,Z3880,Z1749,Z1749⟩,⟨(R (R Z2195 u44 44) u59 59),(R Z4034 u91 91),(R (R Z2195 u44 44) u59 59),(R (R Z2195 u44 44) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z2329,(R Z4070 u42 42),(R u65 Z33 65)⟩,⟨(R Z647 u69 69),Z2769,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R u121 Z1268 121),(R (R Z3210 u94 94) u122 122),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z1868,Z3930,Z1868,Z1868⟩⟩,⟨⟨(R u84 Z184 84),Z2388,(R Z4108 u50 50),(R u84 Z184 84)⟩,⟨Z801,Z2834,Z801,Z801⟩,⟨(R u60 (R u28 Z1413 28) 60),Z3353,(R u60 (R u28 Z1413 28) 60),(R u60 (R u28 Z1413 28) 60)⟩,⟨(R u101 (R u71 Z1997 71) 101),Z3953,(R u101 (R u71 Z1997 71) 101),(R u101 (R u71 Z1997 71) 101)⟩⟩,⟨⟨Z386,(R u121 Z2519 121),Z386,Z386⟩,⟨Z910,Z2907,Z910,Z910⟩,⟨(R (R Z1654 u92 92) u94 94),Z3784,(R (R Z1654 u92 92) u94 94),(R (R Z1654 u92 92) u94 94)⟩,⟨(R u121 Z2106 121),(R Z4021 u26 26),(R u121 Z2106 121),(R u121 Z2106 121)⟩⟩,⟨⟨Z488,Z2643,Z488,Z488⟩,⟨(R u71 Z1165 71),(R u121 Z3039 121),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1755,Z3896,Z1755,Z1755⟩,⟨Z2220,(R Z4039 u91 91),Z2220,Z2220⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z2358,Z4078,(R u65 Z65 65)⟩,⟨(R u71 Z739 71),Z2791,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u121 Z1280 121),(R (R (R Z3234 u59 59) u61 61) u64 64),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u101 Z1890 101),Z3939,(R u101 Z1890 101),(R u101 Z1890 101)⟩⟩,⟨⟨(R Z298 u69 69),Z2411,Z4125,(R Z298 u69 69)⟩,⟨(R u65 Z845 65),Z2843,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1553,Z3463,Z1553,Z1553⟩,⟨Z2025,(R Z3958 u62 62),Z2025,Z2025⟩⟩,⟨⟨Z473,Z2586,Z473,Z473⟩,⟨(R u84 Z1009 84),(R u121 Z2936 121),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R (R Z1658 u92 92) u94 94),Z3805,(R (R Z1658 u92 92) u94 94),(R (R Z1658 u92 92) u94 94)⟩,⟨(R Z2164 u122 122),(R (R Z4025 u26 26) u42 42),(R Z2164 u122 122),(R Z2164 u122 122)⟩⟩,⟨⟨Z526,(R u84 Z2677 84),Z526,Z526⟩,⟨(R u71 Z1175 71),(R u121 Z3137 121),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1765,(R Z3904 u26 26),Z1765,Z1765⟩,⟨Z2253,(R Z4043 u91 91),Z2253,Z2253⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2369,(R Z4086 u42 42),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z749 71),Z2797,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1338 u92 92) u122 122),Z3294,(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,⟨(R u101 Z1901 101),Z3944,(R u101 Z1901 101),(R u101 Z1901 101)⟩⟩,⟨⟨(R u71 Z321 71),Z2432,(R Z4154 u50 50),(R u71 Z321 71)⟩,⟨(R u84 Z892 84),Z2858,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1565,Z3663,Z1565,Z1565⟩,⟨Z2053,Z3967,Z2053,Z2053⟩⟩,⟨⟨Z480,(R Z2592 u122 122),Z480,Z480⟩,⟨(R (R u84 Z1021 84) u92 92),(R u121 Z2940 121),(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z3854,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2170,(R Z4029 u26 26),Z2170,Z2170⟩⟩,⟨⟨Z577,Z2685,Z577,Z577⟩,⟨(R u84 Z1213 84),(R u121 Z3149 121),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z1814,Z3914,Z1814,Z1814⟩,⟨Z2262,(R (R Z4048 u62 62) u91 91),Z2262,Z2262⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u101 Z2307 101),Z4061,(R u65 Z25 65)⟩,⟨Z602,(R u101 Z2736 101),Z602,Z602⟩,⟨(R u84 Z1226 84),(R (R Z3206 u94 94) u122 122),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z1851,Z3924,Z1851,Z1851⟩⟩,⟨⟨(R Z162 u20 20),Z2379,Z4096,(R Z162 u20 20)⟩,⟨Z790,Z2811,Z790,Z790⟩,⟨(R u28 Z1349 28),Z3306,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u101 Z1939 101),Z3950,(R u101 Z1939 101),(R u101 Z1939 101)⟩⟩,⟨⟨Z334,(R (R Z2461 u44 44) u64 64),Z334,Z334⟩,⟨(R u84 Z904 84),Z2889,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1589,Z3758,Z1589,Z1589⟩,⟨(R u121 Z2096 121),(R Z4018 u26 26),(R u121 Z2096 121),(R u121 Z2096 121)⟩⟩,⟨⟨Z485,Z2639,Z485,Z485⟩,⟨Z1076,(R (R u121 Z2945 121) u122 122),Z1076,Z1076⟩,⟨Z1751,Z3881,Z1751,Z1751⟩,⟨Z2217,(R Z4035 u91 91),Z2217,Z2217⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2333,Z4072,(R (R u65 Z34 65) u69 69)⟩,⟨Z652,Z2781,Z652,Z652⟩,⟨(R u121 Z1270 121),Z3211,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z1869,Z3932,Z1869,Z1869⟩⟩,⟨⟨(R u84 Z186 84),Z2389,(R Z4112 u62 62),(R u84 Z186 84)⟩,⟨Z803,Z2837,Z803,Z803⟩,⟨(R Z1495 u94 94),Z3382,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u101 (R u71 Z1999 71) 101),(R Z3954 u50 50),(R u101 (R u71 Z1999 71) 101),(R u101 (R u71 Z1999 71) 101)⟩⟩,⟨⟨Z469,(R u121 Z2523 121),Z469,Z469⟩,⟨(R u84 Z947 84),Z2909,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R (R Z1655 u92 92) u94 94),Z3787,(R (R Z1655 u92 92) u94 94),(R (R Z1655 u92 92) u94 94)⟩,⟨(R u121 Z2109 121),(R Z4022 u26 26),(R u121 Z2109 121),(R u121 Z2109 121)⟩⟩,⟨⟨Z493,Z2644,Z493,Z493⟩,⟨(R u71 Z1169 71),(R (R Z3050 u91 91) u124 124),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1758,Z3898,Z1758,Z1758⟩,⟨Z2221,(R Z4040 u91 91),Z2221,Z2221⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z2361,Z4080,(R u65 Z69 65)⟩,⟨(R u71 Z740 71),Z2793,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1282 u91 91),Z3258,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u101 Z1891 101),Z3941,(R u101 Z1891 101),(R u101 Z1891 101)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z2420,(R (R Z4134 u42 42) u50 50),(R u7 (R Z317 u5 5) 7)⟩,⟨(R u65 Z851 65),Z2847,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1557,Z3635,Z1557,Z1557⟩,⟨Z2028,Z3959,Z2028,Z2028⟩⟩,⟨⟨Z476,(R Z2588 u122 122),Z476,Z476⟩,⟨(R (R u84 Z1017 84) u92 92),(R u121 Z2937 121),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z3826,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R Z2166 u122 122),(R Z4026 u26 26),(R Z2166 u122 122),(R Z2166 u122 122)⟩⟩,⟨⟨(R Z540 u91 91),Z2679,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1182,(R u121 Z3138 121),Z1182,Z1182⟩,⟨Z1773,(R Z3906 u91 91),Z1773,Z1773⟩,⟨Z2256,(R (R Z4044 u50 50) u91 91),Z2256,Z2256⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2371,Z4088,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z751 71),Z2799,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1339 u94 94) u122 122),Z3299,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨(R u101 (R Z1904 u69 69) 101),Z3945,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩⟩,⟨⟨(R u71 Z327 71),Z2435,(R (R Z4156 u50 50) u62 62),(R u71 Z327 71)⟩,⟨(R u84 Z894 84),Z2859,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1566,Z3665,Z1566,Z1566⟩,⟨Z2056,(R Z3999 u26 26),Z2056,Z2056⟩⟩,⟨⟨Z481,Z2594,Z481,Z481⟩,⟨(R (R u84 Z1022 84) u92 92),(R u121 Z2941 121),(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z3861,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R (R (R Z2191 u41 41) u44 44) u59 59),(R Z4030 u26 26),(R (R (R Z2191 u41 41) u44 44) u59 59),(R (R (R Z2191 u41 41) u44 44) u59 59)⟩⟩,⟨⟨(R Z593 u92 92),(R u84 Z2686 84),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R u84 Z1215 84),(R u121 Z3150 121),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z1817,Z3916,Z1817,Z1817⟩,⟨Z2264,(R Z4049 u91 91),Z2264,Z2264⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2472822 ok2472822)
