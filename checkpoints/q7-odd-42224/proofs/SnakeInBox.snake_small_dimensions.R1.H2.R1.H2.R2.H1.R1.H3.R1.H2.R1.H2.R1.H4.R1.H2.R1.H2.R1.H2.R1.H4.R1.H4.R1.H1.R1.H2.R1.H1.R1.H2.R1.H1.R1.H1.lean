import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s2434953 : Store4 := (node (node (node (node (node (lf 141839281831940) (lf 68723570745373) (lf 68727060930637) (lf 3375485)) (node (lf 116558702747794) (lf 14832771277) (lf 2023603) (lf 116558702747794)) (node (lf 15100813457) (lf 1794139) (lf 115457138711704186634747966) (lf 15100813457)) (node (lf 8707709976289488486540) (lf 123710025212065) (lf 3359031) (lf 8707709976289488486540))) (node (node (lf 1122313) (lf 69823216705567) (lf 139104396091597) (lf 117658213859356)) (node (lf 50031738724379) (lf 131956429430988) (lf 8523800663) (lf 50031738724379)) (node (lf 3020202019) (lf 53332555767885) (lf 3195139) (lf 3020202019)) (node (lf 16040452263) (lf 15369789603) (lf 3195211) (lf 16040452263))) (node (node (lf 11678236816) (lf 104466222547104) (lf 132507192090855) (lf 1966192)) (node (lf 86322065875085) (lf 102762974708232082422267924) (lf 8389615675) (lf 86322065875085)) (node (lf 1368103) (lf 139103322218701) (lf 3244303) (lf 1368103)) (node (lf 12550824083) (lf 108203214782563847118569510) (lf 3359067) (lf 12550824083))) (node (node (lf 1220629) (lf 1884359) (lf 1085498367650955440) (lf 139653010145376)) (node (lf 14966579355) (lf 122610110881991) (lf 68726792364093) (lf 14966579355)) (node (lf 32438613270563) (lf 123710025162911) (lf 3522847) (lf 32438613270563)) (node (lf 105015911211163) (lf 131957033582820) (lf 3408231) (lf 105015911211163)))) (node (node (node (lf 10872832132) (lf 103916399599773) (lf 68726792429613) (lf 3473789)) (node (lf 188435) (lf 15906480325) (lf 1859795) (lf 188435)) (node (lf 10699552938607316860963) (lf 14967087323) (lf 1148555360443678942) (lf 10699552938607316860963)) (node (lf 3288719399) (lf 1013431976714764448) (lf 3506487) (lf 3288719399))) (node (node (lf 1155085) (lf 12819325103) (lf 139104127590573) (lf 139648446742556)) (node (lf 102815008792731) (lf 6107603027) (lf 2089207) (lf 102815008792731)) (node (lf 303109) (lf 68725987057693) (lf 3293443) (lf 303109)) (node (lf 7583703087) (lf 107598678076773038304280612) (lf 3342667) (lf 7583703087))) (node (node (lf 5435957257) (lf 55530505150469) (lf 140203773485287) (lf 126458065109076)) (node (lf 8117414157133615939724) (lf 119311307530437) (lf 8255266875) (lf 8117414157133615939724)) (node (lf 843815) (lf 121510330736797) (lf 3358995) (lf 843815)) (node (lf 169332575797268) (lf 9076843046387410583718) (lf 3375457) (lf 169332575797268))) (node (node (lf 5704425491) (lf 1794253) (lf 958563) (lf 139653278580836)) (node (lf 1318945) (lf 9076770979996205891734) (lf 114852675792889672121417788) (lf 1318945)) (node (lf 102816082665643) (lf 140202699579551) (lf 3408169) (lf 102816082665643)) (node (lf 9224227824150620029082) (lf 15906726059) (lf 3211631) (lf 9224227824150620029082)))) (node (node (node (lf 78582687194285503361908741) (lf 16980091053) (lf 139104396091627) (lf 3383707)) (node (lf 10604437650) (lf 15906480269) (lf 8389566565) (lf 10604437650)) (node (lf 11476983971) (lf 14967070875) (lf 1148553160883421374) (lf 11476983971)) (node (lf 7449468971) (lf 1859683) (lf 3277119) (lf 7449468971))) (node (node (lf 42334217805837) (lf 17114325151) (lf 8855504637150434525356) (lf 125355869110316)) (node (lf 981871590655615122) (lf 14295916691) (lf 17114783959) (lf 981871590655615122)) (node (lf 6778363941) (lf 105180088500219139439820828) (lf 3457285) (lf 6778363941)) (node (lf 11879702701) (lf 107598678076773038304034852) (lf 3391829) (lf 11879702701))) (node (node (lf 7674638256168252833928) (lf 125908377247941) (lf 1144046262788374702) (lf 125358687682646)) (node (lf 4228112407) (lf 972894631594852500) (lf 16980599003) (lf 4228112407)) (node (lf 7046750245) (lf 8265136760400524181660) (lf 3490073) (lf 7046750245)) (node (lf 4228177943) (lf 62129454243941) (lf 3195235) (lf 4228177943))) (node (node (lf 5704425477) (lf 1679437) (lf 974931) (lf 138554572243056)) (node (lf 6509830173) (lf 53332287348821) (lf 139105000063196) (lf 6509830173)) (node (lf 1053944579064422562) (lf 1144036915530088606) (lf 3309867) (lf 1053944579064422562)) (node (lf 4094124077) (lf 62129722712165) (lf 3482023) (lf 4094124077)))) (node (node (node (lf 11074183301) (lf 4228341807) (lf 139104127639725) (lf 3211649)) (node (lf 1261056276323008520) (lf 132506252353741) (lf 958565) (lf 1261056276323008520)) (node (lf 1351717) (lf 68725987057755) (lf 70926889525345) (lf 1351717)) (node (lf 11745452199) (lf 6913024035) (lf 3227973) (lf 11745452199))) (node (node (lf 95118293049477) (lf 1564849) (lf 69826572574827) (lf 1753174)) (node (lf 85837127663781805736230924) (lf 981902380739747986) (lf 2056315) (lf 85837127663781805736230924)) (node (lf 94569074278532) (lf 121510733455517) (lf 3178765) (lf 94569074278532)) (node (lf 16174686381) (lf 1062975421309026468) (lf 3359063) (lf 16174686381))) (node (node (lf 10134659219) (lf 1630279) (lf 111225898279995991999184944) (lf 139652339056726)) (node (lf 10805829783) (lf 103367511432038939215151126) (lf 17114816699) (lf 10805829783)) (node (lf 1333122666856742920) (lf 69825498701855) (lf 3277083) (lf 1333122666856742920)) (node (lf 1531963) (lf 1621357445551800420) (lf 3457381) (lf 1531963))) (node (node (lf 5704491029) (lf 7315497029) (lf 13651140118578578866258) (lf 5704491029)) (node (lf 10805829789) (lf 14564384981) (lf 139104060407996) (lf 10805829789)) (node (lf 97318390292645) (lf 106390194929471084095537232) (lf 3424565) (lf 97318390292645)) (node (lf 68723570860061) (lf 68726792478765) (lf 3252619) (lf 68723570860061))))) (node (node (node (node (lf 1204357) (lf 12685107373) (lf 68727060930605) (lf 3391869)) (node (lf 116558232961156) (lf 15906513101) (lf 2056419) (lf 116558232961156)) (node (lf 1335331) (lf 6376104027) (lf 115457138711704186634616894) (lf 1335331)) (node (lf 8707709974640019669132) (lf 123709890961617) (lf 3408183) (lf 8707709974640019669132))) (node (node (lf 73733) (lf 8523341871) (lf 139104396091565) (lf 125354795368476)) (node (lf 50029859659795) (lf 131955422757008) (lf 1040503) (lf 50029859659795)) (node (lf 368677) (lf 68725987057749) (lf 3227907) (lf 368677)) (node (lf 16040583343) (lf 15772475619) (lf 3244363) (lf 16040583343))) (node (node (lf 1187857) (lf 1613893) (lf 140203907735787) (lf 2064508)) (node (lf 121506572230805) (lf 102762974726246480931749908) (lf 8523833451) (lf 121506572230805)) (node (lf 319523) (lf 123709890863261) (lf 3260687) (lf 319523)) (node (lf 102266595197074) (lf 9076870068535266394310) (lf 3277149) (lf 102266595197074))) (node (node (lf 172051) (lf 15436792007) (lf 1085497268139327664) (lf 126459138850916)) (node (lf 12819095703) (lf 119311441649815) (lf 114852675792889672658419804) (lf 12819095703)) (node (lf 58827831877675) (lf 140202833862815) (lf 3178785) (lf 58827831877675)) (node (lf 138001528610971) (lf 7315742763) (lf 3457383) (lf 138001528610971)))) (node (node (node (lf 1089541) (lf 139100906021037) (lf 59930162339885) (lf 3506557)) (node (lf 253975) (lf 13758931085) (lf 1859763) (lf 253975)) (node (lf 11208532131) (lf 14832853203) (lf 1148555360443678910) (lf 11208532131)) (node (lf 4228259887) (lf 1013431976714698912) (lf 3522871) (lf 4228259887))) (node (node (lf 24740957921293) (lf 12819325087) (lf 130307497500845) (lf 102266124582956)) (node (lf 102814874558611) (lf 5704933395) (lf 2023655) (lf 102814874558611)) (node (lf 827429) (lf 68725718556749) (lf 3326211) (lf 827429)) (node (lf 3288702993) (lf 107598382910851810972958756) (lf 3539277) (lf 3288702993))) (node (node (lf 14026940557) (lf 55531042021381) (lf 140203773452463) (lf 131955623329876)) (node (lf 8117414157133615890572) (lf 121510599237829) (lf 8255135803) (lf 8117414157133615890572)) (node (lf 127005338427555) (lf 139103053717661) (lf 3375385) (lf 127005338427555)) (node (lf 169332575600660) (lf 9076870068535266164902) (lf 3408225) (lf 169332575600660))) (node (node (lf 237589) (lf 1925325) (lf 958547) (lf 131956831289446)) (node (lf 2214846493) (lf 9076798002144061472918) (lf 114852565098911132447113276) (lf 2214846493)) (node (lf 102815948431523) (lf 1008928926708973726) (lf 3457321) (lf 102815948431523)) (node (lf 9224227824150619963546) (lf 16040943787) (lf 3285391) (lf 9224227824150619963546)))) (node (node (node (lf 11074084997) (lf 16980091037) (lf 132507057873069) (lf 3408255)) (node (lf 1261056276323024916) (lf 62128917192781) (lf 8389566549) (lf 1261056276323024916)) (node (lf 12013854883) (lf 9224371956933029675162) (lf 70927023841393) (lf 12013854883)) (node (lf 7449468967) (lf 6913040483) (lf 3350935) (lf 7449468967))) (node (node (lf 9887797112474236461060) (lf 140200551866543) (lf 9298240007368015970476) (lf 131952938975276)) (node (lf 981886983952621714) (lf 14698602707) (lf 2023641) (lf 981886983952621714)) (node (lf 6778298373) (lf 139103322218715) (lf 3482023) (lf 6778298373)) (node (lf 132503030849709) (lf 1062977070778040516) (lf 3424597) (lf 132503030849709))) (node (node (lf 1543675923) (lf 125908377182341) (lf 1144045712696983726) (lf 126458199326806)) (node (lf 6375596055) (lf 990909030104334484) (lf 16980598971) (lf 6375596055)) (node (lf 7046750217) (lf 1826911) (lf 3522841) (lf 7046750217)) (node (lf 170432221659174) (lf 7047274597) (lf 3375461) (lf 170432221659174))) (node (node (lf 696341) (lf 5436448837) (lf 1007715) (lf 139654083887216)) (node (lf 53328528777233) (lf 5973401685) (lf 139105000063164) (lf 53328528777233)) (node (lf 1417261) (lf 1843297) (lf 3440941) (lf 1417261)) (node (lf 4094124061) (lf 68727060930667) (lf 3539313) (lf 4094124061)))) (node (node (node (lf 13221666949) (lf 4228341791) (lf 139104396091621) (lf 102265050841116)) (node (lf 1269787) (lf 123709085556881) (lf 958549) (lf 1269787)) (node (lf 3020202019) (lf 53332555816989) (lf 1729453183866896480) (lf 3020202019)) (node (lf 12819226795) (lf 13060772241828668530722) (lf 3227975) (lf 12819226795))) (node (node (lf 112711552966797) (lf 1564833) (lf 69826572574823) (lf 1835104)) (node (lf 88521223397525) (lf 1744981) (lf 8523849851) (lf 88521223397525)) (node (lf 125355869642914) (lf 139103053766813) (lf 3195149) (lf 125355869642914)) (node (lf 132503030833297) (lf 1892455) (lf 3424599) (lf 132503030833297))) (node (node (lf 10403094675) (lf 21878194247) (lf 111225898279994892218925104) (lf 126458870415456)) (node (lf 12819112095) (lf 103367511405016791359471638) (lf 16846250171) (lf 12819112095)) (node (lf 1333122667527847944) (lf 12913153249393756520478) (lf 3326235) (lf 1333122667527847944)) (node (lf 11585104751533025091626) (lf 15638257893) (lf 3506533) (lf 11585104751533025091626))) (node (node (lf 5704425477) (lf 7315628109) (lf 2056439) (lf 5704425477)) (node (lf 15100813471) (lf 15101272279) (lf 2089087) (lf 15100813471)) (node (lf 97318390292621) (lf 106390194929471084095537184) (lf 3473717) (lf 97318390292621)) (node (lf 4094009373) (lf 68727060930661) (lf 3449251) (lf 4094009373))))) (node (node (node (node (lf 1335429) (lf 12685107357) (lf 62129722466349) (lf 3416479)) (node (lf 116558702747780) (lf 14027432077) (lf 2056403) (lf 116558702747780)) (node (lf 2617548835) (lf 6107586587) (lf 140204578824415) (lf 2617548835)) (node (lf 8707709976289488437388) (lf 123709622460577) (lf 3424567) (lf 8707709976289488437388))) (node (node (lf 139273) (lf 8523341855) (lf 132507057627309) (lf 126454307012636)) (node (lf 10404368998033204142098) (lf 1728595) (lf 974951) (lf 10404368998033204142098)) (node (lf 3020201989) (lf 53332555767837) (lf 3252619) (lf 3020201989)) (node (lf 8781505959783715651750) (lf 15504007331) (lf 3260747) (lf 8781505959783715651750))) (node (node (lf 2214731785) (lf 55531042086981) (lf 140203907735783) (lf 2080894)) (node (lf 6936696433977169445004) (lf 102762974726248130400518164) (lf 8523833435) (lf 6936696433977169445004)) (node (lf 6912532515) (lf 139103322218653) (lf 3293455) (lf 6912532515)) (node (lf 169328817504276) (lf 9076870068535266394278) (lf 3277151) (lf 169328817504276))) (node (node (lf 5704425491) (lf 876635) (lf 974965) (lf 131956697071716)) (node (lf 14966579351) (lf 9076798002144061571270) (lf 114852675792889672658419772) (lf 14966579351)) (node (lf 10994736874783114616866) (lf 140202699612375) (lf 3359011) (lf 10994736874783114616866)) (node (lf 7010609527555859234970) (lf 7449960491) (lf 3539303) (lf 7010609527555859234970)))) (node (node (node (lf 2483200005) (lf 139100906021021) (lf 68726792233005) (lf 3539325)) (node (lf 712727) (lf 15906611405) (lf 1728691) (lf 712727)) (node (lf 11476967587) (lf 16846135515) (lf 1148555360443547838) (lf 11476967587)) (node (lf 7449485359) (lf 1013431976446263456) (lf 3359035) (lf 7449485359))) (node (node (lf 24740957888517) (lf 17114325179) (lf 139104127393965) (lf 1409068)) (node (lf 120409073885339) (lf 14430150867) (lf 2023639) (lf 120409073885339)) (node (lf 6778298373) (lf 68725718556701) (lf 3350935) (lf 6778298373)) (node (lf 7583703085) (lf 107598678058756990325784612) (lf 3342673) (lf 7583703085))) (node (node (lf 11879587985) (lf 1459212463857246212) (lf 1144046262788374758) (lf 138552693194836)) (node (lf 4228128799) (lf 990910679573217476) (lf 17114833147) (lf 4228128799)) (node (lf 11678310562) (lf 139103053652125) (lf 3408153) (lf 11678310562)) (node (lf 1387172460931350548) (lf 9076870067985174806694) (lf 3440993) (lf 1387172460931350548))) (node (node (lf 5704491029) (lf 1925339) (lf 1007735) (lf 138553901154406)) (node (lf 6509830175) (lf 9076798001593970114710) (lf 114852675792886373586534460) (lf 6509830175)) (node (lf 129205167038635) (lf 1144037465621479582) (lf 3195179) (lf 129205167038635)) (node (lf 9224218816401005428890) (lf 9224444023324234498218) (lf 3408241) (lf 9224218816401005428890)))) (node (node (node (lf 11074117765) (lf 139100905906333) (lf 139104127639781) (lf 3441023)) (node (lf 1261056275651919880) (lf 62128917192721) (lf 1024117) (lf 1261056275651919880)) (node (lf 15235080355) (lf 1810525) (lf 70927023841377) (lf 15235080355)) (node (lf 7449600047) (lf 7181475939) (lf 3547567) (lf 7449600047))) (node (node (lf 9887797121271134814221) (lf 140200551866527) (lf 9298240007367613317292) (lf 1523770)) (node (lf 1286173) (lf 14430134419) (lf 1908953) (lf 1286173)) (node (lf 125905692565667) (lf 123709890977949) (lf 3514795) (lf 125905692565667)) (node (lf 16174686383) (lf 1062977070778040484) (lf 3490133) (lf 16174686383))) (node (node (lf 1812127763) (lf 116561924366468) (lf 1974385) (lf 131955757547606)) (node (lf 6375858207) (lf 990910679573102740) (lf 17114816747) (lf 6375858207)) (node (lf 7046733833) (lf 69825498701915) (lf 3195163) (lf 7046733833)) (node (lf 170432221659158) (lf 7584161895) (lf 3391845) (lf 170432221659158))) (node (node (lf 1946329093) (lf 7315529805) (lf 1007699) (lf 139654889193596)) (node (lf 6509830161) (lf 6510288983) (lf 139104999932092) (lf 6509830161)) (node (lf 90673421238059478307651620) (lf 53332690051105) (lf 3375413) (lf 90673421238059478307651620)) (node (lf 8389107771) (lf 68726792478821) (lf 3359091) (lf 8389107771)))) (node (node (node (lf 13221798021) (lf 8523341883) (lf 132507057823949) (lf 1277980)) (node (lf 32437673631771) (lf 132505178579089) (lf 2023543) (lf 32437673631771)) (node (lf 303139) (lf 68725718605909) (lf 3162371) (lf 303139)) (node (lf 16040452267) (lf 15504023779) (lf 3342663) (lf 16040452267))) (node (node (lf 148437157003280) (lf 1548465) (lf 69826572574767) (lf 1867876)) (node (lf 88521223397517) (lf 102762089264516544363790356) (lf 8389615723) (lf 88521223397517)) (node (lf 125355399856260) (lf 139103322218709) (lf 3162383) (lf 125355399856260)) (node (lf 16174686353) (lf 108203214782563847118798886) (lf 3490135) (lf 16174686353))) (node (node (lf 10403111059) (lf 21878325319) (lf 1085498367919587504) (lf 131956428636256)) (node (lf 10671579287) (lf 103367511432038939215052822) (lf 16846119099) (lf 10671579287)) (node (lf 1333122667527831560) (lf 140202833862875) (lf 3490077) (lf 1333122667527831560)) (node (lf 11585104751533025091610) (lf 16175145191) (lf 3539301) (lf 11585104751533025091610))) (node (node (lf 117108525670547) (lf 100344827939109294114897932) (lf 2023651) (lf 117108525670547)) (node (lf 10805813393) (lf 15101272277) (lf 70927023595583) (lf 10805813393)) (node (lf 130304007577771) (lf 106390194929471083827036192) (lf 3506485) (lf 130304007577771)) (node (lf 8389107757) (lf 62129722662989) (lf 3187075) (lf 8389107757))))) (node (node (node (node (lf 1335443) (lf 16980091067) (lf 68726792429645) (lf 3441021)) (node (lf 1237015) (lf 14832738501) (lf 2056371) (lf 1237015)) (node (lf 2886000675) (lf 104576584825608357357961242) (lf 140204578824383) (lf 2886000675)) (node (lf 1433647) (lf 8302034753247350751392) (lf 3473719) (lf 1433647))) (node (node (lf 1122436) (lf 11732696719070832476190) (lf 139104127590605) (lf 138548935098396)) (node (lf 10404369013426501148690) (lf 5839167571) (lf 974935) (lf 10404369013426501148690)) (node (lf 6778363941) (lf 68725987057741) (lf 3285391) (lf 6778363941)) (node (lf 1450033) (lf 1876069) (lf 3293515) (lf 1450033))) (node (node (lf 3288473609) (lf 46734412128261) (lf 140203907735727) (lf 125358553464916)) (node (lf 8117414157133615939732) (lf 121510599237843) (lf 8523833403) (lf 8117414157133615939732)) (node (lf 385063) (lf 139103053717709) (lf 3326223) (lf 385063)) (node (lf 169332575797284) (lf 8781695141208057757862) (lf 3318163) (lf 169332575797284))) (node (node (lf 1946329107) (lf 181426532859980) (lf 1007733) (lf 138553766936676)) (node (lf 8191210140627843104918) (lf 8191327264458147414166) (lf 114852675792889672658288700) (lf 8191210140627843104918)) (node (lf 10994736881380318601250) (lf 140202699612319) (lf 3375401) (lf 10994736881380318601250)) (node (lf 9224227824150620029098) (lf 16040960235) (lf 3178857) (lf 9224227824150620029098)))) (node (node (node (lf 4630683653) (lf 12684992669) (lf 132507057873125) (lf 3359103)) (node (lf 2080563219) (lf 14832738445) (lf 1126035161941164210) (lf 2080563219)) (node (lf 12013838499) (lf 14832853147) (lf 1148555359906676926) (lf 12013838499)) (node (lf 3154468903) (lf 1013430876934635680) (lf 3440955) (lf 3154468903))) (node (node (lf 42333143932933) (lf 17114325167) (lf 9298240007368016167084) (lf 116559775957036)) (node (lf 120409073868947) (lf 14698586323) (lf 17114783975) (lf 120409073868947)) (node (lf 3020201989) (lf 68725718491165) (lf 3449251) (lf 3020201989)) (node (lf 7583703057) (lf 107598678076771388835266596) (lf 3375445) (lf 7583703057))) (node (node (lf 14027202705) (lf 1459221259950268420) (lf 1080995317913796782) (lf 139652204838996)) (node (lf 2080595991) (lf 990910679573217428) (lf 16980599019) (lf 2080595991)) (node (lf 2617548809) (lf 9298167940976811344076) (lf 3424537) (lf 2617548809)) (node (lf 1387172460931350548) (lf 1908841) (lf 3514795) (lf 1387172460931350548))) (node (node (lf 172037) (lf 15705260236) (lf 974947) (lf 139653412798566)) (node (lf 2214830097) (lf 1777753) (lf 139105067180221) (lf 2214830097)) (node (lf 1053937981860438178) (lf 1144037465621446814) (lf 3244331) (lf 1053937981860438178)) (node (lf 1548349) (lf 1941613) (lf 3457393) (lf 1548349)))) (node (node (node (lf 13221601413) (lf 1564735) (lf 130307900350637) (lf 3539327)) (node (lf 1261056276323024904) (lf 1513271052884082704) (lf 7852564565) (lf 1261056276323024904)) (node (lf 8338730055520019054755) (lf 53332555817045) (lf 70927023743073) (lf 8338730055520019054755)) (node (lf 12819243183) (lf 6778806307) (lf 3178821) (lf 12819243183))) (node (node (lf 95118293082253) (lf 1564861) (lf 1957999) (lf 1736788)) (node (lf 85837127663781805736280084) (lf 14698569875) (lf 16510681304) (lf 85837127663781805736280084)) (node (lf 125905692565637) (lf 139103053766869) (lf 3547567) (lf 125905692565637)) (node (lf 11879686289) (lf 1044961022799544484) (lf 3539285) (lf 11879686289))) (node (node (lf 10109185061857406386195) (lf 125358017388676) (lf 62129856946225) (lf 138552827412566)) (node (lf 86441664369572614550798358) (lf 1761367) (lf 17114816731) (lf 86441664369572614550798358)) (node (lf 1333122667527847972) (lf 69825498701911) (lf 3244315) (lf 1333122667527847972)) (node (lf 170432221462550) (lf 7584161893) (lf 3424613) (lf 170432221462550))) (node (node (lf 46731190509573) (lf 6241755205) (lf 811091) (lf 46731190509573)) (node (lf 10625756950164884652048) (lf 6510288981) (lf 1139548160517701820) (lf 10625756950164884652048)) (node (lf 90673421238059478307602444) (lf 70925010313249) (lf 3391797) (lf 90673421238059478307602444)) (node (lf 33539064438813) (lf 59930565189677) (lf 3539315) (lf 33539064438813)))) (node (node (node (lf 7231862348606289805445) (lf 69823216705583) (lf 132507057823917) (lf 116558702215196)) (node (lf 32437539397651) (lf 132506252353681) (lf 8523800679) (lf 32437539397651)) (node (lf 6778298403) (lf 68725718605853) (lf 3187075) (lf 6778298403)) (node (lf 12819226791) (lf 15772459235) (lf 3162443) (lf 12819226791))) (node (node (lf 1433759) (lf 1548449) (lf 13503521126143666995246) (lf 1884262)) (node (lf 121506840682651) (lf 102762974726248130400632852) (lf 8389615707) (lf 121506840682651)) (node (lf 125355869642884) (lf 123709890928797) (lf 3211535) (lf 125355869642884)) (node (lf 12550824099) (lf 108203214755541699262988326) (lf 3539287) (lf 12550824099))) (node (node (lf 12013723795) (lf 1753287) (lf 1085498367919390896) (lf 138553498501216)) (node (lf 12819095707) (lf 119311441748167) (lf 2072701) (lf 12819095707)) (node (lf 32438747504683) (lf 140202833862871) (lf 3440927) (lf 32438747504683)) (node (lf 11585104750433446215706) (lf 16175145189) (lf 3359079) (lf 11585104750433446215706))) (node (node (lf 117108525670533) (lf 14027432133) (lf 2023635) (lf 117108525670533)) (node (lf 15100813469) (lf 123159866687700) (lf 115457138711704186634747998) (lf 15100813469)) (node (lf 6936768500368374268044) (lf 106390194929469984315408416) (lf 3522869) (lf 6936768500368374268044)) (node (lf 8389107741) (lf 62129722662957) (lf 3219847) (lf 8389107741))))))
set_option maxRecDepth 524288 in
private def p2434953 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x186a1adc5c506b51d4e254850c8be308642f8475182be1a2a30dc1430e5518461ed839d0bff0edc1da85fd851209522fcc4ab07ba12da2fbc4a303a517c60a3815f03a611b40ed45ef841200dc0bf45e3890a0b3a2abc16b0aae09ba2e8c1c10c3609ba2e7c1d50392171e33c85828b83137418945bd873e123a2d5c5ab0e12060414582d28b570a3414482d28b1b13742c681e88b4f13640f341b1840606c40db859b8da6010405481e48b2b06fc0f64593891a0b4a1e3c3c708fa0f2a2c6c0af001115960c0841304dd1586253858c8a57164c295455b8b26156a133c5c704cd00f62e3803c8003171c000455f8bf2166a1cdc5ff073515762ff855c8a4317fc290453b8bfe14ea298c5fd0a61035e2ca80d68a93173c2de40118be200422a2c5f10bdd15062f885e2860f184418341098c22042202bc61100ad11e62fb8478873717441cd43078b820c1a13ec5ab04f9099e2d382668213159408440d78ac2035a29ec55f01ad015e2a48056807b151401e45318a7a00f2294c541007900462988010800314a4000452b8a5600020dac751036914be248852e8e231264388458d85e6163234ec4910d391d460dc874c8daf125436b4605892a181239ec19d0e7917d621d85e987260ef22c6c2a7011a0b62243c48700791486290800081b718442c6404d809a036a0ddc6110be906ce0dd81b3008116860b581e68aaf136c0f345238002148c2ab443f84ce10fc2d085ff0bd11d2e0f0817e861b0c34184850c8e130a3414781808c37136c0b681e68ac70a04146845e87d3136c1f383e90ac6142a0dac205036a1d2a2f5c113091d16460ff81f50c35158e24081e6836b13641168205036a167c05481e503d212040df873d0a150f0601e853d0bfa158a175c14908760f02173c2e708fe0baa2a1c4bb09cd089e0d481af044e164401e44878bd6150a0f5c4450e121cea0f2c1eb090e07923a7c4bb0a051d36101874b845a09023a4c6eb008206c41204747839615ae2b581568e8b0a9c15f4579897615e23a1c217086e14023a0c30b06120b92380c52f038d144603081c88a1f144423d850e8af315e438084e68e7f0e741cf84528e7b0fac0b7451d8bfa147400045998bf2166239dc4af088a0f0a399c49b0e651ce60e487378d4a0afa39ac4c10652139a2d4c5a904cd1cce17b80730e651aa609583d702b915de24a82f700e6026435485768e430e4c1e986f10e420ea2399c0990d5607222e1c49b0b851cc623f82cc8daf07d436b472f89260c8c15f472d88ea0afa395c08b01121a2a394c12b039518160fa81c88aef15dc0e5456b8c0a15aa304c08d094e07522fdc1b7036201022ecc6090bb1154e24883fb09c9153e2fd854e8a6f14dc2a9453f8a7e00f2393c6ab01311c9607080b28a6714cc2b5472385060a0427c45a38b46099a390c5d50ad10dd61ba80928e3f084c27c471d899a191238dc24305791c6610884f88b8701cc1604125824a05722d2c5c30a4f099c29385a48e2f051c10c81d28aa3173c2a8452f8af215ec29785330c0e1764275847307511c560f8869e8e2712940a481d28e230f3c387c12b07611bce1d4847309c91b6624886d88de30f4c0a481568b731bc427982870de5073e24d8073039d04fe30885b8827704ec002813e8e1b12540fe81c68b23150c2f585908e1711041d183c28d4f1a9c2c6440f881e0e7c1d947098906142a2cfc1bd036a010228fc51f0b3e099a383c39307511c1625d84e48e0716d427247018bf6181a37fc3e708a2068c0ce81e68de313e427a841108421bc237ec4c703b51bee34381c68b6717ec2d946f9894608740ea455d8b42099a29ac5350ab91bde0b581ec8da708a436946f586ae140a379c4cf0de3134413746ef86961bb610984f48dd708bc11880408dd31464191837e8dcf1a9416046e58936125432646e3838206fc00446e1873a0eca36fc289050e13c236ec4cd09e11b6e24c849b0c8d1b6625d840909c91b5e26084e684c712ac25682628dab11f41da46098be21822369c22b0081036e0cb80db00811816299857a8bab18142ea46d1884613ca367c4cf0d0115562ff85548d9b15e42fd85728d9710a4279456d8bfe15b22ebc5fb0bad1b2625583db096d1b1e21383b9050e13e2362c0e1016116062c086110a951b0e01e82670a7e17fc2d042c989120b241db46c1867e0b3a35fc3df096d1af61a584f48d77133427946b9855a0ba22c5c5370b15183e308860e81bb023431c405d81ba017404846b78c2a16162fd85848b7717ec2dd46b5855e123a359c46908ca1ac60a483bc830b107c0dd81850096118a2bfc5370afd1abe15682e48d5b0254355c5770d5318142a646a78c221802352c1710af917d62fa84788d4712940eb4547806e0612296c03d0a5a151a350c03700811a7e09181c68d3b07f434dc131038d1a5e1ef86968d33090c1604697883e0ed234ac12b038d1a4e2758691839216d633e860682e314d42da410d830a060408681708c07181430142b7856e123a347c5d30bbf18442ef468d8c221602345c001007a14842ff853e8a4b0004291c5250a451a261d486878af61a162f885d88d070acc1764681866e0d1c13745b18c0a16c233fc00104ce148c2fc85a28cfb14bc2bc467b8982139233cc6050aed0b1610780ff04810af615e846b058919de19d834d04dd) (q (ReplayFast.packedGroup 6 0xcec27a47cf8252047429246af855a1abc02c80e509da000c04843bf87a60efa3c1c58b0bb90efe1c984a5029210d43c183be8f2305043c8444182da104c22083ec8b8302b42e047bb8b1a12da383c4950e0d1e0624c87808a3b126428e472984c61eea21ac4990e51015e0328056885f10bc13584348d5312543544029892e00a234cc4690d31165e24d81ca8927124c2cb469189261a4239ac49b0f9d0afe23382be8e0f0f5438341eb895e07aa37ac0050de9166e102859a8aaf06fc2ab41f983f21cd23fec4990d291eb624887ac815f137405744bd892212f22a3c20f0a8d1d8e3b1861b8832186a3fdc4db033d1db624d80730eda075a3fcc16d03d91fde20c84f28f9314642744765811a0bd43e4458d895219120b7c3af07620e441e783c4815f02bc0e08007000609b42c6816f03d91056267841509e51a661c884770d320eda317c7650c5d1fd612183ef0f411fce109834d09f11fc624c813107fe0f423bcc4bb0a2a13fa15cc2b9091d13b616882cf050e095a274c4ed08ce13a20cdc21d0ef105be0cd816e8fdf08bc223850a8fdb12441fd83d08beb128c160853f0ab30d6428143d187260f441d444c9893e17d2243c4870ab21b0c05284c903b91976330865f0a2619720cfc4dd04dd045e0cd819f022d10a621486ba8f33135c25887988fd707dc0ee473989361ce20a7c14f03ad165e39684e28a3b04ac03181ca897b12f41fa84e486f70c6c1aa837a872f0e541cb44bf863e12fa1dec51d0b2e09320c6c18d03120ef23f4c06703911f9e07e80f90081011e023804908b50df6024804506f91f9615682f9059d1f8e25e83f909c91ab6179808d00e61ab43ad47e1811a14dc2c58097019a1822345c14702861a2a0a7c14f01291f7e07280908d830cfc36080ff059a0e3c03f827f04ad09560dc841f07660ed4231813704fe095239dc4a907ba07aa1e5c2f706460dea0f5c44503d61cec1e583a5033e05323eec319097f12fc273475589ce139413d83190b451cde03181c88d5304ac35485690cf2071a383c3fb02561c1a382c47309c51a46039869100e6139c3ad84750e6d10f6289870487e70fcc25e84e4887310f421c86c28beb0f442fa46f587420edc1da842704a9016617482e501ca016404845498b1216142a486150de914e61ce826b082a1ddc262c755076500ce29c80328987130c26247db855a0b32262c4c50d851f661d1848e8f0304ac3c046f585b211d437a4755803a0952315c4d1066e13d2042c7550c550206040800301091f5e27a84f90fab13443e347d385f212da3e8c1d70b0202523e7c0730b9d1e2603987888f9b06ec2ba46818d0213d23e5c4190d011df616c877d01251f2607880928b73106c27985b909060eca35bc6b70abd1f1e20a87608f8b1c7429047c385ee124c039872f0d4a07223e0c4ad05f21aba3dec1990f7904ce24c8133039516860df85a08f7f070405581e88f7b04440b747bb896e0f741304789892e04ac3c484770dce072a3c4c49702561e223dcc2cd059e006c12b479d87ee1e722e6c127035a0ffc390454f8a9e17323dbc1b90f6b083c12047b389420d5c27f47b1892a0fec09584e50b6a071a3d7c1f50eb616d436b47ad88121dfa3d5c4ab07920f0c0d0c1a102991ea625682fb096d156e0ee805503b607741f180a50ab616a22fec3db09560e741e483c308960534002810b0eee17f41db47a189260bdc19187a109c51d1617987448dd30bdc14a80f50dd11e9e04e80eb016d1e9610e87790d6e18223d1c2f70e5d1dd610e87130d6e1dd23d0c6070b660af23cfc2170a1d151e0db85468f3b0e543bf479581161e521cbc5a3072e14923cdc21d0a011696076808b012d0cc62d283308e37033c0ee411f872e047a270c3ef09c21c6c1dc47998566123a092c02302491e5e08d814302ad132e0e985c503a90afe23a84c909960afc2d4479584360752014c78b00520ff42ae4521883613c20d5c4cf09a21d84290415d83560572077c02501de02623b0c42704dd14863b0866485830894111853e823f047c1d440f381e60dfa13cc27905790a4e149832106f10afe15f827705810f0621484f6849f14c429f85970a420aac15f82c104ee093a07bc3c101ed0886263835904411e4e263821f087a1402014c78b076209142ae401f81720af40148243003d1e4621b83c48f1f10ec24f84fe8f1b016c041478b87e20e541d4431785520c5c15f42218442140a3c4c3ad0bba1e1e2bf81ca8f0b027c0ef47838a8215ea3c0c39307a60ea23bfc12707511df609f854a8ef70bdc0368325057d1de626386f48eef0e741ed83b48eeb131c2af445187860f240d084508ee70c5c19085a88deb128437a455f893e10ec28042db811a129c2ba857d0d1a04fc2a8860903ae0b6c04a821b0432052401285290abe09723b8c4a502920f4c3b84375811a0a9c17b85750afa04fc2a8817106e91dc61c983be86eb15841ba82be8edf084421184f88edb171c0e5476b86aa0d643614769804a03d404c439982c20e6408447678046056202bc2ab0112015a015c1ab005605da3b2c2110ea91d8e3198761884209ba3afc2ab057d1d762518147087a074c35b85008eb7126c03981c88eb3120c28443e587ca0006000857102c91d5e10e84a30df217140e9475589ea13e426784d10c3710b413745c5828e) (ReplayFast.packedGroup 6 0xdc337814b004e0cd40f080c9018a0a3400c8546804f002401380ab00a20a0406441798036198c0f7820d0c8607fc30e803b0f7e1274286850b0b4209ac00481b102d21f9c0da874d089e17ec0be817906d202a43bb80c500c2129c32a85ab0ca106c601d826908da11940f281b102fe06042b28709066a202c05482c502320fbc3f3836b08960b5c252866b0cb614ac28c84ec866b00ec0bf87090032032a00dc6630946006c061c22d0c89006e0f7849d00361434061831106ca0c341b381e502d20cd40ff83e90fce1d221f4c4a70c410cd625386568187127428581ef018607fc19a826f094a112431243358ba21684004826f007205b41f48814818709bc25284490cd9006e0f785a1094611c433a81ff094a129c314866f0cb21efc0048039018609bc05681e503d205a424587e70192031419c833500c2006400d864f0cc21e8c2db857f086a19a41ed83b68187128c2d087bf001200e41d1844102da19cc0f381e5036205fc2468137003a19a42d580730c9e0be406146638cca198c31a81f10c59198e0f784a30e3a13cc40784f5041a08b41f486628ccb07bc251871d09e6203c27a8419041a199431a826f03e60cee19d861c8ccb08b4331c49d061a09ba106c4a30c89060e10681828cbb0b3400d82ce8af315e40e345d383ea1ec22d5c46f08ca04ac1eb83fb0d12072a2d3c667025611c423280730396190c31d857d02e21e8a2cac6a50395152623784650a91155e1eb83a88a930ffc1eb877e8a57194c3f2864889bf0d5c2a4444d840e13ca079c29501e510960fd81c88827018c037852a87c30c8c34843d1811a1cd21dcc401065e13a21c3c6b70e250dc623a878e869f02543558434822304440a64283824607120f1c4990e4105660958158834b02240eb419782561bec3c0411785f6097a007c14b001d01360688092801f003c135804d041200140b58283037e001c0d885a703021c24212844d022e1b4c07e85aa822f05ac1048283036205fc085800f0e1201340028007034a1f9c2d5400f841205ac1418815050605ac00782090232013e0d8817e801f065c00286f707de0824141816b0aae085c1c3804d009e06fc0d885a702961b4c00786630cd21c4c25d85130d6d003e07e80430db6003c1e8863e801f17742bf85d30db6078c33781170976003a0f1c68d0e25065e00286f704de104c1f78209050605ac2ab8217070e013c33284910362052c0bf85950cd604641c983b9075105be2bd867d0d0a181c379414b8296065c0df816b0506082400286f7009e01341c381b102fe159426f83e10db604640c083ef0b4e001c04180cb062a072c33e860709c6144c322414b832e0d3c1f08209000a1bdc0b581b1050605fc2b2804d009e1b6c08c814b030206fc2d38665086a15d42bd868d0d0a0b143698043042e19cc251864b07de06fc00280070956020c06284cb03c6092c37f816e832f06fc0b582830412001437b804f009a0e1c0d8856509be0f8436d85a700c2032c38485570da6010c1b8819700e6192a1b8c0730c8d065e10b8209001f003c28980730c9d003e1eb806101960c540bf811903020fbc27183710c0e160c2eb859b032e003c23784ca89bf1b6c10485a708e612ec33986690c9e0f5c0cb85dd0afe01cc21a434f87c20134002800702d6082414181b10dee0e1c26f834f0b57020c065434f8e120d3a1f0c209000a1bdc0b581b105061594027804d037e169c1c384df01fe1f9c11485a109720f8431d817f023206041f786db0c6e13b6039832309c618342bf859687c313b41f0867288ff1aac04943e189be146432e4387800a1bdc1c3861b0c850e1e104816b050620521b8c6790c0610d42718061062a032a141c0050dee082401d87830aad065e0c0817f07de04641d4418389a61af208bc4350cc5013610480050dee05ac0df828305fa045c24281e70f06013c2d58489067e205c23f822d009a0f82027c1350d42060a026c1bf02d6079c0f680df06e2204c0268197070e013c020481382d606fc0c0817f0216204a1f0c2fd07c212da2d5c1bf02d608240f381ed01be1e0c00286f7036706cc2b242838412001437b82830aae16840b581e5090a02a42fd85ab01760902141c16b03620a0a40bc2ad05f2045a350c4170d41204e24786ff079a0ab412f4783806e1b4a141c005004e05ac37b820904761b4c01b81810aca0a0c02844b3883209ba141c283054111fe23f84b3022d15960c084250ac91a86215826e8b2b165433183d50cc916561e983d70cd513b628a865c87731e0c38940c3859a030c168411782d6001437b8209037e204c27681350742045c1dc825104de105c2ca818301be1a821dcc3a1026a0b341dc8349082e09ba276c16b000a1bdc10484ed102e0b341a480c30b2a09ba40bc16b0412001412b8289051620560d88180902705ac00286f70412155c0f28349007602a416682890bf606022f7c64107ae18f22cdc3fb0761052e0858111029617bc2cd4811899a203e279828d09e917de10e85f6901b19e40e4475f8d56071237bc209015a137437186f68e93083c06480370e910196032875e8b4f08b42d3480b8fce02ec404c22903c91ebe19187ae900f13643f7446188c20a0c22e480587be0eca401c3230579140e281819509fd200607a8025012d124e2d886030925165626d85948fff))) (q (ReplayFast.packedGroup 6 0x137e0fa81c6880b07f426f42af89621bac202412f8fce197c0b480bd03010486157812100de04ba341c34b08361c7a092c1ad024919ce34687170a52149402bc09f00ad16be258850a89cb077435384e48b23082432f80c885db03c417643e586221c920a7c08d00e6006c2d785b70d1a15fc29b814f03950ca600d84c70375080609181ad039a1b340bb4191865214641004105898e077437e809d013e1d42029c2110da100360c8800d043a1be42fb86fd0a02014c08283e4852f164414b466f835a1d1a16cc4a1027e183c16c415b835e056a336c4c70f35055e091815688f30e4c0a4847885bf0b7c12f44df8a2a137a335c06b0ec9199624c869a8cc70b8412f447988f2162c0eb44e982f20be439443a187421a5a0d4c1af03521b0a100c403040213a216ec35705b915ae09181490ad61c32330c13103e2071a32fc2090fce05a440443e185ee0f8210fc47d0d7d064610f81db0322140222bc3ad08ae1bc232ec2f904bd09b6134826d0861196e26984f48c630be43ed4145835a051225ec1490d450abe3f18754851712f43f1863081670ac415780b281a7034c145429d853a1074231420b841611943e584f48caf13ec3274653892a1264333447f88fe07222ecc1b10bb1181636b85b50c09193e17c846d0bf209840bc4649851a10ca090c1c900c60482319c10f038517f62fe81c88c37186c3b184110c65165e38283a88aa7138c239855688cf18b4216846685670c842cb405d85660d9402e44278982154a1b3c3670a190fae2fc83dd088a0f1c1e282e10eb10ae636f84270dc106761f5819d089d045608a8007057105161eb812702ad046e08d81450731189e31383430cbd189619280b6819b0384188836a809b0334026462180e61d6c17985fd811a11fa2f4c575027e15822e0c3110d8916b603885ac8797172c1e545a982c21bf226dc4db0ff1131626283b48aa71f34302412f825e0712090c52502421c3221cc08d05ea10e2206c4bb0aa50c4e24284cf09a21702176c06b0e4e071202ec2ed00ba0c4a1fcc40d07f216a22ecc41d0765174625583db073a0f0c08587ab076a0edc16481bf07ce123c26e81b0851f128c14742d58ba20b3a00bc01705a9174632e807d001105e617c84ad02f1007600e80088b9f121426d84dd0b8306c416645bd8ffa171c38945ad848e0af22d5c68d019e07521d6c4a50759168626686ee89db126c276459b84461d7203dc49700f5065e24c81968aef006c2e74371892e0dc21d6c3d307590f4625383d083c704ac0f1456380361db229cc4910b3511361ed853888530844214428b803607520e9c01b03a50666269844c802f0a2c00b411183320442161c477058512ce211846488cf12cc316428f8d1a183c2fb87910a010436384828f0ac60674086408589ea134c042437d88ce1cb2024c07305ee0c8c2bc85cb01ea01242bb426b8a5a1dac2d6826a812f0df404b42ab85520aac0524597848a0af227bc42d09ed15e633c859684f709dc13d83aa89bf1a742da86d880f701ec12586e709bd01a603485a089bf01ec0994469892a15e21d8c49507f60f5c27185d90e1d0eae1d58469076102c60f380b103d910e626f81d481bf10e426185008163037c05842b783820ada2d3c25f000916861558738875b05242f4437f829217da1b8c12d06e10126024837e84af0f7c2dc41a180f2072200bc01704ad001625583db0009042e1e483c302160682002c39d0f560f24002810b0c210dc612583ac85b30dc416c4027893211cc013448d8fd212322b2c39307a61eb2232c4d308c9156e24d880c891b1f3c0e342c7866e0d1c163848d04dd10fe281843f09fd152615785c082df12540b7452b8d4a071224ec71b0ab5123626787d8880b1014286447184221b2a237c4d509ae09ba202c369008100c6202803102ed11b61ef87ba88cb082c27944418b7a06c21bcc05905a10cd626a85bc852f07cc313426b852e0de20d8c25104dd05be0b781c682fb0d94341401b84d60bbc00d8471066a01cc3ad857d02e206c4397817c836309ac25a81b1041b1ea431d417d866a01cc13582ef00361d6c2be817108e21ce418a817d041a11941b9877b0b4e13341f4c4f5058b084c30e417d84d612d417782c5041a006c238849d091a0fa40be80730e721ea418a844108da0c8c252865a888311bc1b28440891b09ac17782c5041a006c238833500e61ce424683230bfa045e08b863a891b09ac238833505de006c0398739062a0b14106849d0bfa097c170864308df133427a82370a190cd6162863684d70cd423784a30f760f3c162820d00360f74320826b0c6e01cc2d5863c88df1b2419a446d894a19b2220c7c70db90fa62528648858b0b1417c81b0858b0b1419a417d894a05f219ac4a50c7d0b1625187bb07ba190419a82c50a32128c3dd83db0c7a18ec0d885ab055a01ac360861c84d7119431e812b04d50cd625187bb07b6006c23682c50f6218f2162c4a30f760f6c162812b0c790b1625187bb07b60f3c106801b08ca09ae0e3857b0d0a11bc23286430c7a15241d4862d07de084435d41b1894e18e20bec4a70ca505e615686af05d1052e3ef82e4804f1a240e3401b8cc6006c32181fd0c59006e331801b0c6a07d4321401b80361364106401b8cc607bc251801b02f208b411d82390cea07fc36984a50c52) (q (ReplayFast.packedGroup 6 0x6ac31142898c6e0d2c31682130d121f5c27c863507de07c414481970c790a2637784d1099e0d2c10984f9062209bc12f82890c610c461a586ef090a13e426784d104de0a24166842108f6120c2d084b508a10a3e09883aa81db131c14740d781da089406b40e1862203841b540d7811612841ac80d6844f186c27c40d181a2089a195c08d0c7509e6195827889c30464270450f81de1ada099c3fb0265141628781010715117e282835f0b3e117a175c3d505d51a3e031868a89930524383868f0991153e3b4854f0dd104ce28e83d7092a17541d5811f02660ef2349c33702151a461ed86a486f312b417c82ad06f107ae1ee833703d51a060f784f484ff09fc1c246618e7e13122d4c33f05a9165612f83cc813b028404e86c2820b16a408245278aaa029a158c2b100110116049804501290d6e293835a86e3102433042c3825201bc0e5407780ee092c16183708a5f14bc3fe40bf817e197a2a4c5190a910df617b832300e61254276859506f9152617b832300e6125409583fb0a921a44276467783fa0f82336c71d0ccb0304340412d825a1d9a330c13102dd19761ed839d078918ee00d81d682b700940ad46218c42104438e821309e5188633b871d0dd9187e17e84f080bb135c3a0805c8bb30d142e9c2fb05c916be28c86c08b570f7c17d87ba8b471b4c0f3422b81f208ac1204599868209ba07dc0fb06c20e3204fc09f014219fa0c2c3df0309040607d8101008114ae260869289df1634247433589620cd2126c24d0b32168a1bac1b5096d086637a81c281ef006c24d81c90aea1a343ca83750c1218843568219008b011407b431387660ed412181190a560af2077c0ef062618da077c0ef0faa1c64189848309de0ecc14384c489df13bc08c871d07b6126c269863500e6072c2ba868d06fd03be077862c8973182c17d85a681df13bc24d871d09a618d400d84cf09a209bc13887d5023212e40f887f30c3a01e40e685750afa1a3406d855106fe087438b87950c16076c3f582ef02c6028407786c2800f000c003813889df13bc26884cf09061b1c13744ef862618dc24184ef076a0f7c1e7869b0936190410982110c3a18b403c8123035a05243a3423f847e0e122acc75b0c3d0c4e26784d10362156438e84d307be18d41ed83130c82145c3ba431385fa06d4189455989a2133c24187610765020e04187830f6d154e17e84f482b30f4c0ac4479894a11e2246c123091915261fd855289cb130427244df8982174a253c1ff0d7509a613485d8884f006c2134439894e10e2250c4a30b55070611681c085bb128416e4447894619b2206c49509bd0e3e24c866086e7144c20643398672152214bc1d9052d0d461b9835085ff0dcc17f42a186e60a821b6c37306d90dae1b9836a86df0dcc1b7438d871a18ea1c5c38b0c750e261c4863a870b0e3c31d4101820218ea07dc0fb0c750cce199863a87070e0c31d4381870a18ea14dc29b0c750a7e14f863a86c70e0431d436186c218ea1afc3630c750d761ae863a868b0d7c31d4299853218ea1a1c3430c750d061a0863a867f0cfc31d433d868a18ea17ec33d0c750bee17d863a836b0bf431d40ff81fe18ea066c1b501fe1f9c28784d90fde120410280fd077e111c2d780cc881f07f4381434783f6199219bc65d096d0b2e2c686bf0f8a0f7c1a383370596103c137428f843a0a3a026c04d0ab11b061fd83d7025605ba21ec4950c0610f2027c203009d1af63f782ae86cf135c1b3400d83ea130400d86d70c0a11a4300868d01b6183c00641c1900e07043f381b48d7701e419687388d6f0e74247467b892a07d433d46b58a5e0732357c4ab074a1ad405843678dd60d9c02044238422108c3b786cf09e513f60f981c681c713f42b040d98122038c06c8240877f1b4c0f44157835a055a0c6c1f3039905660a483930936006c039856303960efc3a3808d011615d42bd825b0bbe14cc2ce818d02b2009429640b1800e05ac00780b0885f05cc2174687838e1a1c1d5410583ee0412355c39d07b60eda141c1fb050506ae109834b0dde06ac27c463f85f2052a2b5c06b03fe07220a5c14b05d1048625d81208a1f111c117850e89d70df42754453835a15aa1ddc3bb08a506761dd819c87d70fac31f42b9857218fa2e8c5d10c7d0a3e147863e8d4f1c2c31f42c7858e18fa085c10b0c7d169e2d3863e800b001431f46118c2218fa0f5c1eb0c7d1146228863e8d4b1b8431f444d889a18fa351c73b0c7d1a863d5863e8d371ddc31f45f98bf218fa305c6c90c7d112e225863e8893112431f43a5874a18fa1edc3db0c7d12be257863e895712ac31f444f8776113a1e6c3cd0c7d0f1e1e3863e878b0f1431f43c9879218fa1e1c3c30c7d1116222863e87470e8c31f439d873a18fa130c3bb04c10f761ee863e8b5f08b426c85ae8bb7199434387f08b8307cc0d04285850a0a8a04bc0f5012d04ce0378132824307f4090405b80b60f92246c409092a14bc34f443d897e0fcc1dc86790879070626c850b0a1a123439e81e703ca07042e0448d800e06fc2e081e888a7068c229445b83fe156a21ec48d0b450a560fe84030879020e06580830b2106be14a81af08b5154e30585db0aa51a460b8837c818308443fb4083810202ec02d80a90182020c2fd80190e96090205dc0bb0cbd1a26269820709e9) (ReplayFast.packedGroup 6 0x9bc321827103ea021c31b81eb0c9e052431c808d0c76160c33c83af07be09a2043c32303ea125400d82f700e61d6c3e1855b0a5615f415485830a9a0fbc0b887170f2a1da440186c304860fd4402863c80bb095c02e81bd09521af43f7836708ca1114221826f0c72052411e832b038220442c181230c6a190c33c840c80bb095c2228261088612a43f78149019a017415782f10c6e0f7c0aa85750d1a18ec043817d053a09ba0aac07309361d6c0e581ef0232048c0c240cd84ae11140a48155086e12a43f784fb0c720cac2c185870b1219e42a08551075a19ac31e861d08da03343f382ff0c6a0b2c3218495045a1c5412e415584ae111421b84fb094a05241c7846d07be16ac17781b50c7218dc195808d00e6126c2c385630fa2053c2a0811902aa1a64358438f84ae11140a484370c7a0bc41d686390bca162c19542578952142c118859f04ae0f0417883a084af12a4250850b0462167c10b86350e26160c33c8237071e0f7c12b845d0c8602ec091840c871f12a428584a10c6a085c11b87130b0619e431e82f102b20e3c11686370736190a1e0c4fb08da12a435184450782198c237850885e318f432b863700e6115421a81590aea1a8c22282f10d1a05042fc81d30cc61e7a0acc12b02b10f0622283dd08c10ebe3fe863c845b125410b822d0c6a0e840fa85bd0e26160c33c869f038e046431e86eb046e06121d0c25f0d4509b628c864080bb0be402e4259868a12a41d68771086e096428484850bb1030626780c082a305443164117822e18b206fc0df0c59013e027862c8023004431641b3836618b20b9c17304d90a260b9828887371994316438d89ee18b21bbc66d0c590d66259862c830b06143164083810618b20e0c17303810c36357862c816302c4316430b884618b2003c173000d0306060862c825f04bc316430582e61922171c5910c590b761d0862c851705cc145405380a618b2105c20b0c590b4e26d862c858f1a5c316400f801e18b2057c173015d095612a862c84cb05cc3de425d8f6e18b2123c5470c5908662fd862c842b1dbc316421182e61cf2107c7190c5900de01b862c82f705ec316416d82da18b2104c1730865080e20c862c83ab105c31641d182e610c201cc0390c5905ae0b5862c837708543164181830218b201dc03b0c5906e6215862c836f10b4316413b82e604ea09bc1370c5906ae0db862c8347083c3164195841218b20aec02502b9064e2ba868d0c7505fe0d1844e82d313443ff4153871a0e2414082a282a303bc238413982d218b206ac193032a074a069c0d501a504d60bf862c822f17ec3da410d8836187a06fc42d042206e4086876e817f0f0431640bb883e18b204ac61d0c7201ac078801b06ae02342fe846b0ef901c60388773062e16b4361404f801e02fc07e87e70cbe02ec0b480ab017a013c00e859305a612142d14035866609ba008c1b904060902001c1170272045c001849b0c6d000e0a480110c160bbc0a084ab0cba10dc1d381350006045c0a98151028e072c2ba857d0c1e15440b88099012a16943b481d101121a2c31b85310bce006c18b8035048e0f6428b80de806b006c2e182bd08ea0ddc2804011826a045c36d863d02a2072c2bd86850afa05c42a8811702a6051c31b82f7062e026404a82b30b4a1da407880890d8614fc34583950a76092c1d7801107ee00d209ac11702a2052425c86db027204d40e5413980e618da09ac57d0aa2054c09a82ef05f6037404a4135829212ac1e784b68007000c3224117829212ac00183cf06ea19140a484ab079e1f4c15d8149095605441e7814104be0f1c1e484370906122c1ce85ef08aa12dc1778639011a04d409c81170cce06ac16386810525045e1ab808d094614543bc84390c2e089408b413982a605240a1834f04ba104c2ce413582a6023416e85bf0a6e1f8409c41178a6e04e2006c40d001a0c6433e86070aea036c3468515097608740fa86d70cf61be4193849c81cf100c207870c80ab04d4316400382920f3c257814106b20e741e2844b07920e9c0a880030c160cdc1778117092a169c33182e3043218d4260840d03ea15d42be868d01b6154402a85070036036c346815302a205240a1814705da1e5430e87e70272074404481dd0136039c02080430a7e15540528265060a0e6c0dd413982a60254400806f0d1d01560a484af02820f3c1ce83c90c16198c10c8635066e169c16f801b022e0bbc1e2844b09f6054c0a88143028e13bc15787530086085c0ea81dd03b60154067853f0d1615542b6800b0c220bb408780a5027209940b98164843313641168752800705241e784af02820e741e284490c86133415c826f095e0e7426b83c9066e182c214830d05c21e643a9822d046e13d410c8003000e184210cc30b04310c3625783370b4d0c2e26b84fb06160c34277822d0c650d660a081490c7a0f5c178c4af0c821a8c1f5825e852719ac035875e812f10e41118225011a0d5c21d82f10ac20b642dd854b0b921854149809709860d622d0c6370646190a25ac26f0682189a19ac21d0df9075e25182250d16075a02ec4a900ba0ab435c863f02f20de402f83350361128626c822d0a1511960dc862c82b7080c316412d83a2056c096872a88a30c541c4436b87de0ffc232862c86b3145c3d94311842218b20d5c6470cce)))) (q (q (ReplayFast.packedGroup 6 0x1ee0fd81bc80e30cfc30e405b80b60e2a02ec1ff092a0cb403c86b480a707fc21e4031835a048c018404f81fe187201fc3410719008e31a812b09f9008610c8240803f035422c81890316074a00ec4990b990046005826d0f5d003e0958132801b17a43ad400b80ba1914007800b004200341a58214801b190c00e85150046007428a800f0042068c232805d0016007c27480b50ca204ac0068635009e08ac008836f0da60ce401b81b302da0784137834905c5008e00780210346007400584390f4a085c31a804f0021008622a801d0016003c00f84e90576006c09182890ca6008425d8515080a07f4386865108d215d433e808d06ae0c9c18c868d0c1e181c25e828b087d0086007800b05760a24321401f80ba1914005803f0c72002c00786830c860234005803f04be0f7c007801b003a125425d85150f4a18d403d84bd0b06161433c86030c2a048405d8052801f1874005800f007e0074010801f0c710086007800b007e097c1ef801d00ba0e7430586a105de05540fd80950c89003e007861c803f023433585810979003e00584e90c7a007403584350afa154433586388017007c30e802100ba007431b80810332002c0118643001e1912005c637003a0bdc039805d093600840408083039615f42a887690aea1a3400d800b010e01c400784090cd1021e01080810332190a007c5150ced002e1028465001e08ac0978117042e1b4c2658247001604f2041c2050232048c12384650da604bc120408187de01c43218021040a1084208816904dd01c600e863706460bdc039805d0936006c32284bb0a2a13b427184930256047409486010c1a181c2c1854d01ae16cc3b484cb0446093a029c465040a04bc22e87430021008e2328021040a01741ef80bb025e118c22e8011010608a41408660804318d4011801d0c6e007c24d801b00e60bdc010875b0aea15f434680db0aa205c438b87950ed20c5c29f852d0aaa0afc029821d0df2077404480a480a7007424d82f700e61d6c2be8171062e006c2ba868d0f2a19f430380db00ba188433a83230f8613ac155827903be0f8c36140218c6a07c40fa805d003a18dc00f80210046190c060816901bd008e02e801d0c6e007c31484c7043a008c14b81f100a5008e17b80730936006c2ac85770aea15f4044808b0d1a036c2a881710e2e07743b48317014a155429f40218936006c0f780210c52156403982f7043a15d42be85770d1a036c2a881710112022c38b85f70ed20c5c24385c5064216b2010c1ef0426068c043857501b61a342f8867d0c0e15f40b885510936006c03982f70f2a1da429680210cea1d5c19a816300e1008618b832307f213aa00fc01d00ba18dc00f80210c89007e00f8642804314540ff83e0803f01ac31b810901c60074078863705ee02d4040806b064a07641ac82070cb6066409d812303f60a0c146857905da01a42be83510a9a0084011853502e20c040578093003e02dc00480cf014e040c2914109803a03c417b8325003618d40f9875b0e721ccc2ba857d08ee008c01285350f4e19cc029812302c2050c08440e3803a03c431b82f700d60c9424d805d074e0f7c0a8841b0b72048c0fd8283033208f42bc82ed062615d42be863508ba15340118025073a1cfc29a81710126061c3d3824f0b8a0e6203dc5d10c1500fe25682f90d7d0076071846500f60f7c08680bb02aa190c231829f007e0dd409f847d090211ec0f781f503fe007431a861d01560efa01fc0e300f60f7c0c9820d021a190c24a846501761174231805d0c6e0954039839108fa0e7c39f86bf077600fc1c08011022e18d430e842708b60a9c2c1837f0cb104fe071807b07be064c106810d0c86125405d83750daa04640e380cd8cf2160c06e84bc80f718f403d82fb019a18dc0ac85f880f7017407180cd0c6e006c03986390c8a0a9c17986db0c7a04ac02981cb011a0d3c32185750afa01ec2b18025094e1a342a881470996089402240cd8382038c18584e90c86194c0da805d0c7a191431c80cd097602340fa81ff08f218d430e82a5001e16a2071c13f030a0984071863d0c7205640bc863681c704fc07182d70c860614066863d03f605640dec2890c3904fe02e85f905f6191407184ab07ba097c3538639027e190c0f781f103f618d432d8333096904fe0e08637030a048c0e7857d02e215d434680730db612ac1ee80e3054e1d1418a86430d1218d41948391079205042fb40e3837a07f40c281230382017431b81cf0cfa181c2ba813f07ba0834322863d03fa1b6431c80e307a107060da85f8837b06140fe81bd0c6e13a406641bd824607f40e7857b0d0a159431e418587be064c086864303fa0612086c3df01de16e420d8521021a08f423183410706087c262419389560dd425c418587be083424a8639011a1a7c0bec149032503de03980f680a70d6402980c109a2037e06f826e82ab015416e401d87be02ec163801d0765033631e8639011a05240c987fc810f1b9438a405d810e017426c863509ae1354266826f0c8607d4066863d075e15d434685df02aa0f740a4825901ba18ea0aac05d099a190c26c863503ea135426b826f019a0ebc25484fb0f7608341ba82ef0c7218dc153807305b5033614c805d09060f7c20e83b308be0a1c282408780ba136431a84d709aa133424184a909f6) (q (ReplayFast.packedGroup 6 0xf5c3ce81ad0f2e15d40aa857302ee00b4018802b0b1e009c04e809f042e086c0d180e706a60c6c18340218c7a003401080430c86045c05bc1fd0d81010e31e80cd01e9008600e81690c7a1c7400582c5017613d4010880f07de076412b81a103a218d40f88217045a010c066800b0262126400d81c702d615d42bd868d0a6602dc3258125099502de12582348067030c1038033019d0076006863d016e0f4c00e80f5801619c408b8132816f003431e871d02ba07ec1e98499072603d4078806b0aea15f42bd85350d0a1e743bf83ef081606642788635062a046c05b415d8e3a18f4162800b0b1a02ec01083ef04ae07c40cb414d822e19ea08ac06b084904360b483a5091d02ee38e84f281731224156859480b705b4117403583be032c02d80c8804b07b43c680ca80430084279400d804a1c7401a800d029900864078114801b163405c8021004a1c7401a81a102ba009416281ef0e3a068405c819506a604fc05d803302da09bc02083410536043431c800d0c6d057627a834109e60f9c1374021804a1c7401a831109ea00840a6c58d034500860ca8363004104561f381d0819f066440781d0806b18f4012815d018618d401a81f70e3a08dc2a98185042e002c1a3858d09e615d440781730d1a07441f381b3019e176c0ee8115029900d611b871d0069057e407826e82bb1c7411b81df09e904fe0af823c8203013c0e78240819f182432a40b1809e021c120409d87fe049c0aa80270b1e15cc0ed803102c60272019c16902c2064c0d040258c86033c019806b03fe18f424c858d06ea0f3c15d812b038a15ec2998685004a1024388813f0f3a09dc18f80b1024a0932012c63d0932009406f40b1825607fc24c816f01620ea428d831f065e0e542ae8618819f190c01986370167002c31e864100bb04ac1eb83fb00b902be0ac823e804b07fc3fe85750d1a15ec342812b00360f5c1fd87ed0e021e2c13d8101063e18d42ae87170f2a14fc0d480250d5100ce01980b3001610bc31e8643009e01c40da8389017203fc0ca858d06ea0f3c1c2849903fa10240b5819704860b3412f8489090a033c137829b045a01040b681a08067190c00580b30db618f406686410c6e04c434e857b0d0a10240fe823104f602bc147853300e60c74125851f02ba00cc10040b38316013c0438071036a06241c48385032a086405982548317002c3218641009e021c0c486350c7a0fec0c580ff03ea18f406682fb08a202c20c5c04f010e03de0c4863503ea18e407b8636831305640df4109821206240c580408223119c08841dd82d2058410941018b1a05640ad8257020206fa0bdc0c3039e079a063c2f70a9d02a6054817a8073031c06580ab007102ce03881ed053602cc3dc40fb809e002c17d836101f60e240ee82a2837f163406181a30482065410c40ad837e02b2080c16d0201095e06181a0827b01cc24d813c84ab08b412041578292055a11fc0c3034504f609e87448453077c11442358eae132c0c9823e807300e400441e987ca03220c4c159031207a20c5c159031608d2127c4f5101e080c123c33b04dd07a608480a903d108fe10b81a0847b03fc0d140cf82d2064c0b080cf079908d609c81e6802f005c0654105843a0414124809c82ab19f40aa42338c1a15fc0aa41b381fe057c0d9423182621c02117c169034108b60c38185008107c60f886348423099410883c484570e942f54229858a13e20f6c037019105ee064817b03c905ae0958686816304ac29740ad821205ac05880ad03d906f616c854a81cb0ba407281bc8447045c1f0421f8b62124c2708578842b02ac16942138746064c0d983cd01fe097a0bfc1b302fe068a102c58d01fe174a0f5c119078502d605a8350818b031430e40c981921872063c0c70c3906ee0dd861c83bf0cf430e41dd8686187207cc0f90c3900de01b861c807300e430e407f80fe187207ec0fd0c3907661a5861c839f081430e407d80fa187201dc03b0c3907061a6861c815b02b430e40a98152187205ec0bd0c3902ae055861c837b13ec1b641b38a1219120d1c50d0c8906862858644832b0d7c3224193889219120c5c2330c89062611a8644830f08c43224185845e19120c1c3650c8905e61b4864482db112c3224169895e19120b2c4d70c89058626a864482bf12c4322415989b2191204ec1f70139003e2a4800e812f145c04b410583ee04120aac499038d01de24b807681c7126c07140d58a2603520a7c1bf061904fe0fe848c827b0bcc0a7411582260452018c1fb0061008e24c80228277127c175413383fa0dc2097c49b034104a626e82b6816306fc058411984c60cda08bc00b04d9012e025828482231664278410d836a08fa05cc35d0c8902de05b80b9005a027a084c1950c39040e1398275075503fe1a2864481eb01ac14140e78a521b0c29281630f09032e065861c81c717dc2e385c081bf002c32040d78a4e0b0206ac4bb092a048c07340cf82220fb2066c00b0bdd02fe1ea8640817701ac053c0cd050502860ed81dd02ca028405340af872a0fdc1d4409d83b61fac0af809c814f099c2b8403f87c6000201ac0c1007e00d427a40a5829201ec0ab85670ad2177c33c86b30d3d026630e82b105a9025620083270f91024e1888376810f068c30e404781ea011c04c408381de02fa040c1830c39) (ReplayFast.packedGroup 6 0x10e34d80008083169c000403f87b6000201ec6ab000100e62208000806f173c00040358bfe0002018c2c9000100be0d8800080571134000402983aa0002011c3b70001007e0dc8000803b0944000401784a60002006c3b50003007c000863680070bd41ab866b011a06f2000c0170c7a000c32180cd001a008c31a85750af615fc34680db0d0a000406f400d801a134c1054017802e003400e81d9010e00ac0db8203005100ae006820e805318ac13740178c86000e018800b00061902007c08701f203f410c86d3008204e402d81808007005c00185150c7a0fec1eb809d035e04ac25d859b00560c64193802f086a0184014863d0a3a1244161801700560c9c001801b001e160c26580dd03ad00be00b80030a2a12ec31e8491005d00c600f8636805f005c001863d0aea15ec30786850bea1e2c2ae402b802e000c28a84bb0b3618f41eb812b07f61244251802f09c6024c031806f0c0e160c2b485d70996075c08f812c803b007c006862f01820072014c2f9055a1f94168831504860ec200fc00b0c8218f400b812b00060f5c014807905ee1e242bc824b0b0615343b48757003e000c31e801705ee00a428b80f102560c9403c85790b960dec24b863506d6010c2bf84348053005c31e83d70006145c095801b092e0bdc0398789048a007c01481cb0aea15f42bd860f0aa205c4342879304421da418b878b0d8500a600680870c6a02140cc833b08cd007e00f8642804b13d419d815e803f000c00b863d0976145400d812b0a9201cc024837d0af200941fa85830c26007c28183550aba0b040a381d2804b005c0018515097618f420382450f41005e00b8637002e00ac00680290062006418a800b0c8218f4095849700e600ba00cc04f010e00b411c86d3006e07b401280cb03c2006409a402d809e00b405840318006002c015863d092e18d40fa86950cfa181c1b98640805f000c25d863d0a260fec27187870c1900b604380a9043100ae00680290c86021c0ef822909ea134423340298166003401486430d12134c0cc833304060442014c63d0052017406f40298c6a18f424b812b004607cc2ba857d0af6036c0b88685005603340b583a9048a0e54014402b801a18f406d83ef00560c4427c80cd062a01dc00d800301b61a340f9800d01c6015c38b8335028600fa015c0330c7a0ff41f8802983e6000c263800d043a038c19a818f020e028200bc0df002e00a40fa8635005a00340158061005d00ae027808700e206d4015402f8c7a000c26485130976166c1fd80710256006c0668491057610d42ba857d0af619f4346860f0aa214cc34286070f1614e408f84e3048609ec19883030e9e13fc112812d086e18ec022814105de1cc405c82cc805b005c0ff80df005318f400b80030a261b0200bc00d001600b40da802900e2021c027801700620e141c4807f00fa1214004804b015a07a2016c671062200b2014c06b019a18f421a85750af615fc34680db0d0a00a431a80018c7a04ac24c878b03e6000c263801b001a087437c85f7066a1c5c0448143000202841fe824904f6040c017827c805300340ad80290c8500c6166827f0f7100b617e862b044d00ae2f180ad007100a617e865a804f1d0407282e4803f0bdc1918515097601242bc854d0b96184c026826a803b0704123400d81be000c0068513016e18f2006c00d057600743218027003d003600e86430c6e007c03c800c803b007415d863d0932000c06f851707ae049c1ff8643004e01ec0ec816b02aa1a2412186150c6a18c40cd8638803b037c31e849907ae007431b401f81be115402781df058a08a434484f5099e0744391801e804f07ec31e849901be0f5c0d6812707fe1a7c006815502d615ec03a80670ae614cc01887970779003631e80df07fe049c0fd81ad005215cc0bb802d02ea00ac018858f09320f5c001869f0e8e009c0b585750af6051c0a1868d0d0a1e7400681670ade15c42b68525007a099c160808f014603ac069853c8053126433e81cc803f0a4401a401d80e60bdc31e81310006037c28b83ff039615d42be857b0d1a183c2a881710d0a151418b83a9008e007c01484730be9003600181050c79000e001801d03fe003431e85af01bd016e05e81e4803b18f40018491003a003406f83d707f6146426f809b0c6a056404e806501f203f4020806d00b5027628c83fb07ae04ac2f985ed0afe024c193800e8137021c10b80c3045a08ec31a803703ea19ec272860d013615fc28880c48127180c2ea84910b2d01b6095814903c6024c0e980d10c75019606180870482069c0d58459021210dc2408020808701b417b83d70b6e177403b806505660e5c2ab40038006010c32140938726160c2c385d50a66150422b85568087007404940038c86010c36d8637013a05a431e812b00d60074188871d001a02ec1f781b709ea02d418481a3042e030c31a818d0aea15ec34680db0d0a07cc095801b03a61c5c001814302d60ea40138245072a028204ec00d003a0c4438e800b0b1a02ec0db820309ea02d4184817e8087190c00e80870e3a093c05d4033801619c2010c15904ad0076006863d0042007402181fb026208cc0c88642803b1c74010863d003a05a400680df0066027431a4033803a002c38e8032813b0ffc24c813103f61a7c2bd86850aae11dc2998145028e))) (q (ReplayFast.packedGroup 5 0x85c00c8101062a08640d5813d01f618e2004c00501be018c3218513092a12ec3ba83870c6a085c00480530022160c006400980e200b2001c00301be18dc039849b0a2e005433b8009002f00943214015800a18dc04b80730a2e006c031864309760524063859b070e089429685290b3a096c09d85e50bc2162c2bc81a50f9d000e002800b04c200543208003000a005c0058261002a190428b863906ae023417a87a505b218d42ba8601003e0204321401f892a048200bc0050016098400a8641002e000e0028517000618e200bc0050016098400a8641002e190c25d80050a2e10ec31c808d0f66185c2c584bc802b12b415682f9004e0164167401388a60012008c005097615ac0ff85750cfa1a3430786070f1e034c25f83f307720d6a004c005064a03c417b8517087607ec017855b00d21ce423f857d0b96184c23a82a9011614d407984470012157a007c1230cdd003604684bc8013035c312400781c206740f24005801a003c02484ab007e002c02384b700b6018c02282ef0056001415082df04de017402b849b002207ec0358325039215f40b882bd048600f4003810f0012070c108801500261a24103830f03ca1b4c11d823900a10046007803f00920114006802b04de0b1419d84f4801f003c02e8643007e0034020820d03fe088a007c00d00b6003c02e8643095600fc25b800d05fe001417080af002218d2007c00d0dca00cc00780550c860c8c25d81fd09ce18342bf869e801f0174019864300e612ec0268635001e019401e87f50085003e043803f006a008c00f803b0012018400780ab050e032202ec00d0c6d0156005800d0c9a0354325404d8646181201ac6e30956011c01a821500e900d63fd80ad001100c62da875a805f07ec09740298092077c1f44023801a011c011402580920b1402680248047015401a401d85d2017c0a5401783b206ec02e400d801a0124255803f008e12dc08c810b0d420f24018822a801b12ac01f8047002e12dc08c810b07861a841e4800d004600c41f38113005e05940864017807e12ac023801700da00741f381ea803b00fc255800b008e0824182801d0c6200f412f810a802f00fc2558375006601b400f802900de067c00b4033822e145c019406f80da190c31a83ef007e12ac0378374802f005c255804702b6053c0048075825209ba00bc01700ca00f2037c4ab007e011c0a680ed0c0101b601f84ab008e1a4c021406782c200ba000c21f0001019609b800080c70544000405580aa0002030c69100010176041800080b712e400040578a1e0002026c415000101260778000800b00140004047873a0002022c2b90001) (q (ReplayFast.packedGroup 4 0x8141738485056a04fc0c38090800f002400380010c86018c09181fb052618e2004c007001a001406f800b017e000403586430c6e018c0a4849b001d001e0098001022e125400586410012001c31a801103f1001e0ad8006802700040ff800d044618da000c001002d002600480048003001400080df00130f54009400180c6190c0048003010e0004027801501ed0026000800b036a002200ac0050006002c13082fb01fe08140a982e7056a06ac06c400180c600043214007800a000c2c6800b000d00060028117092a000c04380df0b1a002c0008639011a12f42c186790c060b0c00a81f50c6a001e0618021000e02ba00ac495038e1cdc3ee809507e6047433f4001800a000c2c68117010e018c005800d0c6e168417b80730f5e088c31a80c302b20084057819d06a605e40bd82190916090400080e90795003600280030b1a098417c87c1055a0de40c1801d00ce00e2004c04f010e01c41c483850096032c064807d00fe0f9404c80370159000e00280030012003431b849b01be00543218029022a15ec29983d502ad005624d81fd00620a52006c00501be10ec15d83d501aa0294321400981be000c0318643092a144c0048637001a07fc1968543002318342bf856a801b001400180090c6e037c03186430a2612ec3ba83870c6a) (ReplayFast.packedGroup 1 0x140008003000e190c03580a700c5001e0018001000a125431c856b011a05f2001c005000e000c13082fb01fe)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2434953 : (runProg 6 (evenMask 217) (s2434953,get4 s2434953 0) p2434953).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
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
  intro h32 h36 h60 h92 h100 h122 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3915 u36 36) u100 100)
  have u67 := (R (R Z3916 u36 36) u100 100)
  have u96 := (R (R (R Z4067 u32 32) u36 36) u100 100)
  have u33 := (R (R Z4079 u36 36) u100 100)
  have u97 := (R (R Z4080 u36 36) u100 100)
  have u39 := (R (R Z4103 u36 36) u100 100)
  have u103 := (R (R Z4104 u36 36) u100 100)
  have u124 := (R (R (R Z4111 u36 36) u60 60) u100 100)
  have u91 := (R u124 (R u96 (R u92 Z1427 92) 96) 124)
  have u90 := (R u124 (R u96 (R u92 Z1433 92) 96) 124)
  have u84 := (R u124 (R u96 (R u92 Z1438 92) 96) 124)
  have u76 := (R u124 (R u96 (R u92 Z1439 92) 96) 124)
  have u12 := (R (R (R Z3948 u36 36) u76 76) u100 100)
  have u20 := (R (R (R Z3987 u36 36) u84 84) u100 100)
  have u26 := (R (R (R Z4022 u36 36) u90 90) u100 100)
  have u27 := (R (R (R Z4038 u36 36) u91 91) u100 100)
  have u25 := (R u57 (R u27 (R u26 Z1239 26) 27) 57)
  have good : Claims4 f s2434953 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z1520,Z2767,Z3873⟩,⟨(R (R Z489 u76 76) u90 90),(R u101 Z1933 101),(R u121 Z2938 121),(R (R Z489 u76 76) u90 90)⟩,⟨(R u96 Z804 96),Z2276,Z3233,(R u96 Z804 96)⟩,⟨Z1126,Z2465,Z3572,Z1126⟩⟩,⟨⟨Z141,Z1569,Z2793,Z3972⟩,⟨Z609,(R (R Z2058 u100 100) u103 103),(R u57 Z3011 57),Z609⟩,⟨(R u26 Z869 26),Z2340,Z3319,(R u26 Z869 26)⟩,⟨(R u71 Z1174 71),(R u121 Z2523 121),Z3663,(R u71 Z1174 71)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u96 Z1656 96) u128 128),Z2833,(R (R Z4110 u36 36) u100 100)⟩,⟨Z683,Z2141,(R u57 Z3112 57),Z683⟩,⟨Z917,Z2369,Z3385,Z917⟩,⟨(R u121 Z1280 121),Z2619,Z3733,(R u121 Z1280 121)⟩⟩,⟨⟨Z440,(R (R (R (R Z1814 u67 67) u97 97) u100 100) u103 103),(R Z2910 u128 128),Z4152⟩,⟨(R u71 Z746 71),Z2201,Z3178,(R u71 Z746 71)⟩,⟨Z1028,Z2415,Z3467,Z1028⟩,⟨Z1487,(R (R Z2696 u84 84) u100 100),Z3786,Z1487⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z1534,Z2771,Z3877⟩,⟨(R u27 (R u12 Z496 12) 27),(R u101 Z1937 101),(R u121 Z2942 121),(R u27 (R u12 Z496 12) 27)⟩,⟨(R Z833 u25 25),(R u101 Z2304 101),(R Z3258 u128 128),(R Z833 u25 25)⟩,⟨(R u7 Z1135 7),(R Z2484 u128 128),Z3578,(R u7 Z1135 7)⟩⟩,⟨⟨Z247,(R u96 Z1581 96),Z2797,Z3979⟩,⟨Z628,(R u57 Z2070 57),(R u124 (R u121 Z3026 121) 124),Z628⟩,⟨(R u26 (R u20 Z878 20) 26),Z2345,Z3325,(R u26 (R u20 Z878 20) 26)⟩,⟨(R u20 Z1189 20),Z2563,Z3670,(R u20 Z1189 20)⟩⟩,⟨⟨(R u7 Z341 7),Z1731,Z2843,Z4135⟩,⟨Z702,Z2145,(R u57 Z3123 57),Z702⟩,⟨(R u27 (R u20 Z926 20) 27),Z2373,Z3401,(R u27 (R u20 Z926 20) 27)⟩,⟨(R (R u26 (R Z1311 u25 25) 26) u28 28),Z2644,Z3758,(R (R u26 (R Z1311 u25 25) 26) u28 28)⟩⟩,⟨⟨(R u26 Z450 26),(R u101 Z1891 101),(R u57 Z2916 57),Z4157⟩,⟨Z758,Z2220,Z3182,Z758⟩,⟨Z1051,Z2427,Z3509,Z1051⟩,⟨Z1496,(R u101 Z2736 101),Z3820,Z1496⟩⟩⟩,⟨⟨⟨Z61,(R u96 Z1541 96),Z2781,Z3881⟩,⟨(R (R (R Z540 u67 67) u76 76) u91 91),(R u101 Z1941 101),(R u57 Z2951 57),(R (R (R Z540 u67 67) u76 76) u91 91)⟩,⟨(R u65 Z849 65),(R u101 Z2317 101),(R Z3262 u128 128),(R u65 Z849 65)⟩,⟨(R u7 Z1145 7),Z2488,Z3610,(R u7 Z1145 7)⟩⟩,⟨⟨Z267,(R u96 Z1589 96),Z2802,Z4011⟩,⟨(R Z647 u69 69),(R u121 Z2100 121),(R u121 Z3037 121),(R Z647 u69 69)⟩,⟨(R u26 Z882 26),Z2351,Z3334,(R u26 Z882 26)⟩,⟨(R u96 Z1210 96),Z2567,Z3708,(R u96 Z1210 96)⟩⟩,⟨⟨Z386,Z1755,(R Z2856 u103 103),Z4141⟩,⟨(R u7 Z722 7),(R Z2167 u122 122),(R u121 Z3137 121),(R u7 Z722 7)⟩,⟨(R u20 Z974 20),Z2377,Z3437,(R u20 Z974 20)⟩,⟨(R u27 Z1358 27),Z2648,Z3767,(R u27 Z1358 27)⟩⟩,⟨⟨(R u12 Z455 12),Z1905,(R u57 Z2921 57),Z4163⟩,⟨(R u12 Z771 12),Z2224,(R (R Z3205 u122 122) u128 128),(R u12 Z771 12)⟩,⟨(R Z1075 u69 69),(R Z2434 u103 103),Z3524,(R Z1075 u69 69)⟩,⟨(R u26 Z1505 26),Z2754,Z3830,(R u26 Z1505 26)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u27 Z1564 27),Z2788,Z3888⟩,⟨(R (R u12 Z572 12) u28 28),Z2051,(R u57 (R u26 Z2955 26) 57),(R (R u12 Z572 12) u28 28)⟩,⟨Z864,Z2332,Z3278,Z864⟩,⟨(R u71 Z1167 71),(R u57 Z2503 57),Z3635,(R u71 Z1167 71)⟩⟩,⟨⟨Z290,(R u96 (R u92 Z1637 92) 96),Z2808,(R (R Z4106 u36 36) u100 100)⟩,⟨Z678,(R Z2112 u97 97),Z3105,Z678⟩,⟨(R (R Z911 u84 84) u90 90),Z2362,Z3372,(R (R Z911 u84 84) u90 90)⟩,⟨(R u96 Z1223 96),(R Z2592 u122 122),Z3716,(R u96 Z1223 96)⟩⟩,⟨⟨(R u65 Z415 65),Z1765,Z2881,Z4146⟩,⟨(R u71 Z736 71),Z2193,(R u121 Z3144 121),(R u71 Z736 71)⟩,⟨(R (R u20 Z994 20) u28 28),Z2392,Z3446,(R (R u20 Z994 20) u28 28)⟩,⟨Z1447,(R (R Z2668 u36 36) u60 60),Z3780,Z1447⟩⟩,⟨⟨(R u26 Z459 26),(R u37 Z1911 37),(R u57 (R Z2929 u25 25) 57),(R u26 Z459 26)⟩,⟨(R u96 Z787 96),(R u124 Z2252 124),(R (R Z3210 u122 122) u128 128),(R u96 Z787 96)⟩,⟨Z1103,Z2456,Z3566,Z1103⟩,⟨Z1510,Z2762,Z3854,Z1510⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u96 Z1528 96),Z2768,Z3874⟩,⟨(R (R Z490 u76 76) u90 90),(R u101 Z1934 101),(R u121 Z2939 121),(R (R Z490 u76 76) u90 90)⟩,⟨Z811,(R u37 Z2278 37),Z3234,Z811⟩,⟨Z1127,Z2472,Z3574,Z1127⟩⟩,⟨⟨(R u20 (R u12 Z155 12) 20),(R u27 Z1571 27),Z2794,Z3974⟩,⟨Z612,(R (R Z2060 u100 100) u103 103),(R u57 (R u27 Z3012 27) 57),Z612⟩,⟨(R u26 (R u20 Z875 20) 26),Z2341,Z3321,(R u26 (R u20 Z875 20) 26)⟩,⟨(R u71 Z1175 71),(R u121 Z2525 121),Z3665,(R u71 Z1175 71)⟩⟩,⟨⟨Z334,Z1712,Z2834,(R (R Z4112 u36 36) u100 100)⟩,⟨Z685,Z2142,(R u57 Z3116 57),Z685⟩,⟨(R u27 (R u20 Z919 20) 27),Z2370,Z3386,(R u27 (R u20 Z919 20) 27)⟩,⟨(R (R Z1282 u90 90) u91 91),Z2641,Z3746,(R (R Z1282 u90 90) u91 91)⟩⟩,⟨⟨(R u26 (R u12 Z443 12) 26),(R (R (R Z1817 u67 67) u97 97) u103 103),(R Z2911 u128 128),Z4153⟩,⟨(R u71 Z748 71),Z2205,Z3179,(R u71 Z748 71)⟩,⟨Z1032,Z2418,Z3469,Z1032⟩,⟨Z1489,(R u37 Z2710 37),Z3789,Z1489⟩⟩⟩,⟨⟨⟨Z35,Z1535,Z2772,Z3878⟩,⟨(R u27 (R u12 Z499 12) 27),(R u101 Z1938 101),(R u121 Z2943 121),(R u27 (R u12 Z499 12) 27)⟩,⟨(R u65 Z840 65),(R u101 Z2307 101),(R Z3259 u128 128),(R u65 Z840 65)⟩,⟨(R u7 Z1137 7),(R Z2485 u128 128),Z3579,(R u7 Z1137 7)⟩⟩,⟨⟨Z261,(R u96 Z1582 96),Z2798,Z4001⟩,⟨Z631,(R u57 Z2074 57),(R u124 (R u121 Z3027 121) 124),Z631⟩,⟨(R u26 (R u20 Z879 20) 26),Z2346,Z3327,(R u26 (R u20 Z879 20) 26)⟩,⟨(R u20 Z1194 20),Z2564,Z3679,(R u20 Z1194 20)⟩⟩,⟨⟨(R u71 Z364 71),Z1732,Z2850,Z4136⟩,⟨Z704,Z2154,(R u57 Z3124 57),Z704⟩,⟨Z956,Z2374,Z3432,Z956⟩,⟨(R (R u26 (R Z1312 u25 25) 26) u28 28),Z2645,Z3759,(R (R u26 (R Z1312 u25 25) 26) u28 28)⟩⟩,⟨⟨(R u26 (R u12 Z452 12) 26),(R u101 Z1892 101),(R u57 Z2917 57),Z4158⟩,⟨(R u12 Z759 12),Z2221,Z3183,(R u12 Z759 12)⟩,⟨Z1054,(R Z2430 u103 103),Z3512,Z1054⟩,⟨Z1497,(R u101 Z2742 101),Z3823,Z1497⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u96 Z1542 96),Z2783,Z3882⟩,⟨(R (R u12 Z569 12) u28 28),Z2025,(R u57 Z2952 57),(R (R u12 Z569 12) u28 28)⟩,⟨(R u65 Z851 65),Z2325,Z3266,(R u65 Z851 65)⟩,⟨(R u7 Z1148 7),(R u57 Z2490 57),Z3613,(R u7 Z1148 7)⟩⟩,⟨⟨(R Z269 u5 5),Z1594,Z2803,Z4013⟩,⟨(R Z651 u69 69),(R u121 Z2102 121),(R u124 (R u92 Z3088 92) 124),(R Z651 u69 69)⟩,⟨(R u26 Z884 26),Z2358,Z3335,(R u26 Z884 26)⟩,⟨Z1212,(R Z2588 u122 122),Z3710,Z1212⟩⟩,⟨⟨(R u1 Z389 1),Z1758,(R Z2858 u103 103),Z4142⟩,⟨(R u7 Z723 7),(R Z2168 u122 122),(R u121 Z3138 121),(R u7 Z723 7)⟩,⟨(R u20 Z980 20),Z2382,Z3439,(R u20 Z980 20)⟩,⟨(R (R u27 (R Z1363 u25 25) 27) u28 28),(R u20 Z2651 20),Z3775,(R (R u27 (R Z1363 u25 25) 27) u28 28)⟩⟩,⟨⟨(R u26 (R u12 Z456 12) 26),(R u37 Z1906 37),(R u57 Z2923 57),Z4164⟩,⟨Z773,(R u12 Z2227 12),(R (R Z3206 u122 122) u128 128),Z773⟩,⟨Z1076,Z2435,Z3530,Z1076⟩,⟨(R u26 Z1506 26),Z2755,Z3832,(R u26 Z1506 26)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u27 Z1565 27),Z2790,Z3964⟩,⟨Z599,Z2052,(R u57 (R u26 Z2956 26) 57),Z599⟩,⟨(R u20 Z865 20),Z2333,(R (R Z3289 u32 32) u60 60),(R u20 Z865 20)⟩,⟨(R u71 Z1169 71),(R Z2511 u33 33),Z3645,(R u71 Z1169 71)⟩⟩,⟨⟨Z293,(R u96 (R u92 Z1638 92) 96),Z2811,(R (R Z4107 u36 36) u100 100)⟩,⟨Z679,Z2117,(R u57 Z3106 57),Z679⟩,⟨(R (R Z912 u84 84) u90 90),Z2365,Z3373,(R (R Z912 u84 84) u90 90)⟩,⟨Z1224,Z2594,Z3719,Z1224⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R (R Z1787 u3 3) u33 33) u36 36) u39 39),Z2885,Z4148⟩,⟨(R u71 Z739 71),Z2194,(R u121 Z3149 121),(R u71 Z739 71)⟩,⟨(R (R u20 Z995 20) u28 28),(R Z2404 u39 39),Z3449,(R (R u20 Z995 20) u28 28)⟩,⟨(R Z1469 u25 25),(R u124 Z2675 124),Z3782,(R Z1469 u25 25)⟩⟩,⟨⟨(R u26 Z460 26),(R u37 Z1913 37),(R u121 Z2935 121),(R u26 Z460 26)⟩,⟨(R u96 Z794 96),(R u124 Z2255 124),Z3211,(R u96 Z794 96)⟩,⟨Z1105,Z2458,Z3568,Z1105⟩,⟨(R u26 Z1517 26),Z2764,Z3861,(R u26 Z1517 26)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u96 Z1529 96),Z2769,Z3875⟩,⟨(R (R Z492 u76 76) u90 90),(R u101 Z1935 101),(R u121 Z2940 121),(R (R Z492 u76 76) u90 90)⟩,⟨(R u1 Z814 1),(R u37 Z2294 37),Z3251,(R u1 Z814 1)⟩,⟨Z1128,Z2479,Z3575,Z1128⟩⟩,⟨⟨(R u20 (R u12 Z158 12) 20),(R u27 Z1572 27),Z2795,Z3975⟩,⟨(R Z621 u5 5),Z2064,(R u57 (R u27 Z3014 27) 57),(R Z621 u5 5)⟩,⟨(R u20 Z876 20),Z2342,Z3322,(R u20 Z876 20)⟩,⟨Z1177,(R u121 Z2529 121),Z3666,Z1177⟩⟩,⟨⟨(R u7 Z339 7),Z1729,Z2837,(R (R Z4113 u36 36) u100 100)⟩,⟨Z699,Z2143,(R u57 Z3117 57),Z699⟩,⟨(R u20 Z921 20),Z2371,Z3388,(R u20 Z921 20)⟩,⟨(R (R u26 (R Z1309 u25 25) 26) u28 28),Z2642,Z3754,(R (R u26 (R Z1309 u25 25) 26) u28 28)⟩⟩,⟨⟨(R u12 Z444 12),(R u37 Z1885 37),(R u57 Z2914 57),Z4154⟩,⟨(R u71 Z749 71),Z2217,Z3180,(R u71 Z749 71)⟩,⟨(R Z1046 u5 5),Z2420,Z3477,(R Z1046 u5 5)⟩,⟨Z1494,(R u37 Z2716 37),Z3792,Z1494⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1536,Z2773,Z3879⟩,⟨(R u27 (R u12 Z503 12) 27),(R u101 Z1939 101),(R u121 Z2944 121),(R u27 (R u12 Z503 12) 27)⟩,⟨(R u65 Z843 65),(R u101 Z2310 101),(R Z3260 u128 128),(R u65 Z843 65)⟩,⟨(R u7 Z1139 7),(R Z2486 u128 128),Z3589,(R u7 Z1139 7)⟩⟩,⟨⟨Z264,(R u96 Z1583 96),Z2799,(R (R Z4005 u36 36) u100 100)⟩,⟨Z635,(R u121 Z2093 121),(R u124 (R u121 Z3028 121) 124),Z635⟩,⟨(R u20 Z880 20),Z2348,Z3328,(R u20 Z880 20)⟩,⟨(R u20 Z1195 20),Z2565,Z3696,(R u20 Z1195 20)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z1734 u33 33) u36 36),(R Z2853 u103 103),Z4138⟩,⟨(R u7 Z713 7),(R Z2164 u122 122),(R u121 Z3132 121),(R u7 Z713 7)⟩,⟨(R (R (R Z964 u67 67) u84 84) u91 91),Z2375,Z3433,(R (R (R Z964 u67 67) u84 84) u91 91)⟩,⟨(R u26 (R Z1313 u25 25) 26),Z2646,Z3760,(R u26 (R Z1313 u25 25) 26)⟩⟩,⟨⟨(R u12 Z453 12),(R u101 Z1901 101),(R u57 Z2919 57),Z4160⟩,⟨(R u12 Z765 12),Z2222,Z3184,(R u12 Z765 12)⟩,⟨Z1058,(R Z2432 u103 103),Z3519,Z1058⟩,⟨Z1498,Z2748,Z3827,Z1498⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1546,Z2784,Z3883⟩,⟨(R (R u12 Z570 12) u28 28),Z2031,(R u57 (R u26 Z2953 26) 57),(R (R u12 Z570 12) u28 28)⟩,⟨(R u65 Z853 65),Z2329,Z3267,(R u65 Z853 65)⟩,⟨(R u7 Z1149 7),(R u57 Z2493 57),Z3620,(R u7 Z1149 7)⟩⟩,⟨⟨(R Z271 u5 5),Z1595,Z2805,(R (R Z4053 u36 36) u100 100)⟩,⟨Z652,(R u121 Z2106 121),(R u124 (R u92 Z3098 92) 124),Z652⟩,⟨Z897,Z2359,Z3337,Z897⟩,⟨(R u96 Z1217 96),(R Z2589 u122 122),Z3713,(R u96 Z1217 96)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z1760 u97 97) u100 100),Z2859,Z4143⟩,⟨(R u7 Z725 7),(R Z2169 u122 122),(R u121 Z3142 121),(R u7 Z725 7)⟩,⟨(R u20 Z986 20),Z2385,Z3443,(R u20 Z986 20)⟩,⟨(R (R u27 (R Z1364 u25 25) 27) u28 28),(R u20 Z2654 20),Z3776,(R (R u27 (R Z1364 u25 25) 27) u28 28)⟩⟩,⟨⟨(R u26 Z457 26),(R u37 Z1908 37),(R u57 Z2924 57),Z4167⟩,⟨(R u12 Z776 12),(R u12 Z2230 12),(R (R Z3207 u122 122) u128 128),(R u12 Z776 12)⟩,⟨Z1098,Z2439,Z3563,Z1098⟩,⟨(R u26 Z1507 26),Z2758,Z3833,(R u26 Z1507 26)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u27 Z1566 27),Z2791,(R (R Z3968 u36 36) u100 100)⟩,⟨Z602,Z2053,Z2999,Z602⟩,⟨(R u26 (R u20 Z866 20) 26),Z2335,Z3317,(R u26 (R u20 Z866 20) 26)⟩,⟨(R u71 Z1171 71),(R u121 Z2516 121),Z3651,(R u71 Z1171 71)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R u96 (R u92 Z1643 92) 96),Z2815,(R (R Z4108 u36 36) u100 100)⟩,⟨Z680,Z2139,(R u57 Z3110 57),Z680⟩,⟨(R (R Z914 u84 84) u90 90),Z2367,Z3382,(R (R Z914 u84 84) u90 90)⟩,⟨(R u96 Z1228 96),Z2616,Z3722,(R u96 Z1228 96)⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R (R Z1788 u3 3) u33 33) u36 36) u39 39),(R Z2907 u128 128),Z4149⟩,⟨(R u71 Z742 71),Z2195,(R u121 Z3150 121),(R u71 Z742 71)⟩,⟨(R (R u20 Z996 20) u28 28),Z2411,Z3456,(R (R u20 Z996 20) u28 28)⟩,⟨(R Z1470 u25 25),(R u124 Z2678 124),Z3783,(R Z1470 u25 25)⟩⟩,⟨⟨Z473,Z1931,(R u121 Z2936 121),Z473⟩,⟨(R u96 Z798 96),(R u124 Z2261 124),Z3221,(R u96 Z798 96)⟩,⟨Z1106,Z2460,Z3569,Z1106⟩,⟨(R u26 Z1518 26),Z2765,Z3866,(R u26 Z1518 26)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u96 Z1530 96),Z2770,Z3876⟩,⟨Z493,(R u101 Z1936 101),(R u121 Z2941 121),Z493⟩,⟨(R u1 Z823 1),Z2299,Z3252,(R u1 Z823 1)⟩,⟨Z1129,Z2483,Z3577,Z1129⟩⟩,⟨⟨(R (R (R (R Z191 u67 67) u76 76) u84 84) u100 100),(R Z1577 u32 32),Z2796,Z3978⟩,⟨(R Z625 u5 5),(R u57 Z2067 57),(R u57 (R u27 Z3015 27) 57),(R Z625 u5 5)⟩,⟨(R u20 Z877 20),Z2343,Z3324,(R u20 Z877 20)⟩,⟨Z1182,Z2541,Z3668,Z1182⟩⟩,⟨⟨(R u7 Z340 7),Z1730,Z2841,Z4134⟩,⟨Z701,Z2144,(R u57 Z3118 57),Z701⟩,⟨(R u27 (R u20 Z922 20) 27),Z2372,Z3390,(R u27 (R u20 Z922 20) 27)⟩,⟨(R (R u26 (R Z1310 u25 25) 26) u28 28),Z2643,Z3756,(R (R u26 (R Z1310 u25 25) 26) u28 28)⟩⟩,⟨⟨(R u26 Z446 26),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u57 Z2915 57),Z4156⟩,⟨Z754,Z2218,Z3181,Z754⟩,⟨(R Z1049 u5 5),Z2424,Z3508,(R Z1049 u5 5)⟩,⟨Z1495,(R u101 Z2729 101),Z3793,Z1495⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u96 Z1540 96),Z2780,Z3880⟩,⟨(R u27 Z505 27),(R u101 Z1940 101),(R (R u121 Z2945 121) u122 122),(R u27 Z505 27)⟩,⟨(R u65 Z845 65),(R u101 Z2311 101),(R Z3261 u128 128),(R u65 Z845 65)⟩,⟨(R u7 Z1141 7),(R Z2487 u128 128),Z3593,(R u7 Z1141 7)⟩⟩,⟨⟨Z265,(R u96 Z1588 96),Z2801,Z4008⟩,⟨Z644,(R u121 Z2096 121),(R u121 Z3036 121),Z644⟩,⟨(R u26 Z881 26),Z2349,Z3333,(R u26 Z881 26)⟩,⟨(R u20 Z1201 20),Z2566,Z3707,(R u20 Z1201 20)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z1735 u33 33) u36 36),(R Z2855 u103 103),Z4139⟩,⟨(R u7 Z716 7),(R Z2166 u122 122),(R u121 Z3136 121),(R u7 Z716 7)⟩,⟨(R u20 Z973 20),Z2376,Z3434,(R u20 Z973 20)⟩,⟨(R (R u26 Z1314 26) u28 28),Z2647,Z3763,(R (R u26 Z1314 26) u28 28)⟩⟩,⟨⟨(R u26 (R u12 Z454 12) 26),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u57 Z2920 57),Z4161⟩,⟨(R u12 Z769 12),Z2223,Z3193,(R u12 Z769 12)⟩,⟨(R Z1072 u69 69),(R Z2433 u103 103),Z3521,(R Z1072 u69 69)⟩,⟨Z1500,Z2753,Z3829,Z1500⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1553,Z2786,Z3886⟩,⟨(R (R u12 Z571 12) u28 28),(R (R Z2034 u36 36) u39 39),(R u57 Z2954 57),(R (R u12 Z571 12) u28 28)⟩,⟨Z859,Z2330,Z3272,Z859⟩,⟨(R u71 Z1163 71),(R u57 Z2497 57),Z3632,(R u71 Z1163 71)⟩⟩,⟨⟨Z287,(R u96 (R u92 Z1633 92) 96),Z2806,(R (R Z4105 u36 36) u100 100)⟩,⟨Z675,(R u121 Z2109 121),(R (R u124 (R Z3099 u122 122) 124) u128 128),Z675⟩,⟨Z909,Z2361,Z3339,Z909⟩,⟨(R u96 Z1222 96),(R Z2591 u122 122),Z3715,(R u96 Z1222 96)⟩⟩,⟨⟨(R Z410 u25 25),(R (R Z1761 u97 97) u100 100),Z2863,Z4145⟩,⟨Z728,Z2170,(R u121 Z3143 121),Z728⟩,⟨(R (R u20 Z992 20) u28 28),Z2388,Z3445,(R (R u20 Z992 20) u28 28)⟩,⟨(R (R u27 (R Z1365 u25 25) 27) u28 28),(R u20 Z2660 20),Z3778,(R (R u27 (R Z1365 u25 25) 27) u28 28)⟩⟩,⟨⟨Z458,(R u37 Z1910 37),(R u57 Z2926 57),Z458⟩,⟨(R Z782 u32 32),(R u12 Z2236 12),(R Z3209 u122 122),(R Z782 u32 32)⟩,⟨Z1102,Z2451,Z3564,Z1102⟩,⟨Z1508,Z2760,Z3841,Z1508⟩⟩⟩,⟨⟨⟨Z87,Z1568,Z2792,Z3971⟩,⟨Z605,Z2057,(R u57 Z3010 57),Z605⟩,⟨(R u20 Z868 20),Z2339,Z3318,(R u20 Z868 20)⟩,⟨(R u71 Z1172 71),(R u121 Z2519 121),Z3661,(R u71 Z1172 71)⟩⟩,⟨⟨(R u71 Z330 71),(R u96 (R u92 Z1644 92) 96),(R Z2829 u39 39),(R (R Z4109 u36 36) u100 100)⟩,⟨Z682,Z2140,(R u57 Z3111 57),Z682⟩,⟨(R (R Z916 u84 84) u90 90),Z2368,Z3384,(R (R Z916 u84 84) u90 90)⟩,⟨(R u121 Z1279 121),Z2618,Z3724,(R u121 Z1279 121)⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R (R Z1813 u67 67) u97 97) u100 100) u103 103),(R Z2909 u128 128),Z4151⟩,⟨(R u71 Z745 71),Z2198,Z3158,(R u71 Z745 71)⟩,⟨Z1025,Z2414,Z3463,Z1025⟩,⟨(R Z1472 u25 25),(R u124 Z2684 124),Z3784,(R Z1472 u25 25)⟩⟩,⟨⟨Z484,(R u101 Z1932 101),(R u121 Z2937 121),Z484⟩,⟨(R u96 Z800 96),(R (R Z2271 u76 76) u100 100),Z3232,(R u96 Z800 96)⟩,⟨Z1123,Z2461,Z3570,Z1123⟩,⟨(R u26 Z1519 26),Z2766,Z3868,(R u26 Z1519 26)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2434953 ok2434953)
