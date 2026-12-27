import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2459456 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227907) (lf 57349) (lf 57349)) (node (lf 29140078338083) (lf 13893025846) (lf 29140078338083) (lf 29140078338083)) (lf 35738221912093) (lf 995415378645057692)) (node (node (lf 918828891648401540) (lf 3408183) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 8560118009301034123428) (lf 123159664394326) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 106115691421881) (lf 9003056068993060733092)) (node (node (lf 117110136283283) (lf 3424627) (lf 117110136283283) (lf 117110136283283)) (lf 8781505959783715651750) (lf 1695949) (lf 130307900350637)) (node (node (lf 6936696433977169445004) (lf 17046683672) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 9002857885867424759972) (lf 1098999269653364884) (lf 16443547829))) (node (node (node (lf 872488965) (lf 3244303) (lf 872488965) (lf 872488965)) (node (lf 99517413531813) (lf 126456320278586) (lf 99517413531813) (lf 99517413531813)) (lf 103915996946589) (lf 8265145767599913156766)) (node (node (lf 1695903) (lf 3227975) (lf 1695903) (lf 1695903)) (lf 129205167038635) (lf 9445602264933595545760) (lf 9076870068535266394310)) (node (node (lf 118208171532435) (lf 3506559) (lf 118208171532435) (lf 118208171532435)) (lf 106114751766697) (lf 15906513101) (lf 140203773485287)) (node (node (lf 6375858207) (lf 139648446742556) (lf 6375858207) (lf 6375858207)) (lf 105015642742935) (lf 5839167513) (lf 16577781943))) (node (node (node (lf 13221666949) (lf 3326235) (lf 13221666949) (lf 13221666949)) (node (lf 56628540153895) (lf 14228676692) (lf 56628540153895) (lf 56628540153895)) (lf 69823216705591) (lf 1153045214564942032)) (node (node (lf 11879456905) (lf 3490133) (lf 11879456905) (lf 11879456905)) (lf 97318390292645) (lf 14295867589) (lf 15638257833)) (node (node (lf 50031738724379) (lf 1105999) (lf 50031738724379) (lf 50031738724379)) (lf 3959873587) (lf 1958095) (lf 17248690353)) (node (node (lf 35736342732825) (lf 139649252048936) (lf 35736342732825) (lf 35736342732825)) (lf 34638710399003) (lf 104576584825608357357961242) (lf 1711436586065690716))) (node (node (node (lf 11342520453) (lf 3260715) (lf 11342520453) (lf 11342520453)) (node (lf 8486322021408760414342) (lf 15033172047) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 140200551866527) (lf 1876069)) (node (node (lf 7748434236364146507923) (lf 3391845) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 4228259887) (lf 15637995717) (lf 16846282987)) (node (node (lf 15944730714125) (lf 11274616856) (lf 15944730714125) (lf 15944730714125)) (lf 29140480991253) (lf 14430150867) (lf 2056437)) (node (node (lf 1008894837821505680) (lf 102266661453876) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 9224218816401005428890) (lf 68725987057693) (lf 140203773386943)))) (node (node (node (node (lf 9518817198302440767492) (lf 3326211) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 29139809902597) (lf 125356540198966) (lf 29139809902597) (lf 29139809902597)) (lf 68723570810925) (lf 69825498701911)) (node (node (lf 647185) (lf 3359035) (lf 647185) (lf 647185)) (node (lf 8560118009301034107016) (lf 139652339056726) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 106115691389105) (lf 57731273482279)) (node (node (lf 117110136283269) (lf 3219847) (lf 117110136283269) (lf 117110136283269)) (lf 35737416622121) (lf 1794255) (lf 130307497500845)) (node (node (lf 8117414155484147122316) (lf 100066027552796) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 9002857885867424645268) (lf 1761367) (lf 974951))) (node (node (node (lf 4630618117) (lf 3490065) (lf 4630618117) (lf 4630618117)) (node (lf 125906229469349) (lf 12885549120) (lf 125906229469349) (lf 125906229469349)) (lf 1564735) (lf 6510338141)) (node (node (lf 2214731789) (lf 3244363) (lf 2214731789) (lf 2214731789)) (lf 837765199746654370) (lf 1597507) (lf 9076870068535266164902)) (node (node (lf 963857191810515078) (lf 10469212167) (lf 963857191810515078) (lf 963857191810515078)) (lf 12953460909) (lf 13758931085) (lf 16040960233)) (node (node (lf 14966595743) (lf 102265856147496) (lf 14966595743) (lf 14966595743)) (lf 9076626847213796245654) (lf 6510256153) (lf 2056315))) (node (node (node (lf 73735) (lf 3522845) (lf 73735) (lf 73735)) (node (lf 88859811084653856798556166) (lf 15033983072) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 106115691405487) (lf 1153045214564843680)) (node (node (lf 14027202705) (lf 3178845) (lf 14027202705) (lf 14027202705)) (lf 130303739125901) (lf 14295801989) (lf 15638241449)) (node (node (lf 87421711769747) (lf 14362001415) (lf 87421711769747) (lf 87421711769747)) (lf 3959840787) (lf 15101206733) (lf 1153052362329948336)) (node (node (lf 35736342700049) (lf 105564659515436) (lf 35736342700049) (lf 35736342700049)) (lf 94905178124558541550665754) (lf 14832853147) (lf 1711436585126035516))) (node (node (node (lf 24740957921293) (lf 3440941) (lf 24740957921293) (lf 24740957921293)) (node (lf 10920688686960707141640) (lf 15435874383) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 9371810785588751483038) (lf 57731139018789)) (node (node (lf 46732801122323) (lf 3359079) (lf 46732801122323) (lf 46732801122323)) (lf 4228243495) (lf 127557309087940) (lf 9224444023324234498218)) (node (node (lf 85837127537679366701088780) (lf 12482723864) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 1387137825643986964) (lf 14430134419) (lf 2056439)) (node (node (lf 2886000675) (lf 13893009460) (lf 2886000675) (lf 2886000675)) (lf 35738222026797) (lf 68725718491165) (lf 9445881521099197104318)))) (node (node (node (node (lf 1597573) (lf 3482023) (lf 1597573) (lf 1597573)) (node (lf 55528894275589) (lf 105565599039546) (lf 55528894275589) (lf 55528894275589)) (lf 106115557187757) (lf 140202833862875)) (node (node (lf 9961593105864873607174) (lf 3350935) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 58827831877675) (lf 139653010145376) (lf 58827831877675) (lf 58827831877675)) (lf 106115557171377) (lf 108203214755541699262988326)) (node (node (lf 1237015) (lf 3441021) (lf 1237015) (lf 1237015)) (lf 35737416572945) (lf 1925339) (lf 13503516619794991923246)) (node (node (lf 2214846487) (lf 10469629980) (lf 2214846487) (lf 2214846487)) (lf 65424633159703) (lf 103367511432038389123694614) (lf 8523800663))) (node (node (node (lf 78582687194285503361908741) (lf 3277079) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 125905692565637) (lf 123158187999296) (lf 125905692565637) (lf 125905692565637)) (lf 69823350956091) (lf 123710025212113)) (node (node (lf 5435957257) (lf 3178833) (lf 5435957257) (lf 5435957257)) (lf 1417261) (lf 811075) (lf 57731273498665)) (node (node (lf 2214797335) (lf 11543830572) (lf 2214797335) (lf 2214797335)) (lf 11879653521) (lf 8707854109071898083468) (lf 16040927409)) (node (node (lf 12819095703) (lf 11274936360) (lf 12819095703) (lf 12819095703)) (lf 101717107974313) (lf 1794139) (lf 8389615675))) (node (node (node (lf 1122439) (lf 3227943) (lf 1122439) (lf 1122439)) (node (lf 100617059377319) (lf 15436636262) (lf 100617059377319) (lf 100617059377319)) (lf 106115691372703) (lf 7181475939)) (node (node (lf 1812111379) (lf 3277151) (lf 1812111379) (lf 1812111379)) (lf 8707709976289488486564) (lf 125907840311429) (lf 7315742763)) (node (node (lf 120407060603027) (lf 15301640199) (lf 120407060603027) (lf 120407060603027)) (lf 12148170899) (lf 14027432081) (lf 974947)) (node (node (lf 106113677910173) (lf 116559775957036) (lf 106113677910173) (lf 106113677910173)) (lf 105015911276699) (lf 9224371956933029675162) (lf 14093884496544902398014))) (node (node (node (lf 95117487743109) (lf 3211569) (lf 95117487743109) (lf 95117487743109)) (node (lf 101716168335525) (lf 17046683727) (lf 101716168335525) (lf 101716168335525)) (lf 35738356260913) (lf 13134568224772871192612)) (node (node (lf 46732801155093) (lf 3178861) (lf 46732801155093) (lf 46732801155093)) (lf 12819243183) (lf 127557309071496) (lf 68726792429645)) (node (node (lf 85837127663781805736230924) (lf 647192) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 103915996995749) (lf 6241820693) (lf 2056419)) (node (node (lf 15235063971) (lf 125356405981236) (lf 15235063971) (lf 15235063971)) (lf 33539064504349) (lf 121510733455517) (lf 17249067201)))) (node (node (node (node (lf 1597587) (lf 3383707) (lf 1597587) (lf 1597587)) (node (lf 125905424130211) (lf 116560715481146) (lf 125905424130211) (lf 125905424130211)) (lf 103916399599773) (lf 140202833862815)) (node (node (lf 1695889) (lf 3506497) (lf 1695889) (lf 1695889)) (node (lf 102816082665643) (lf 15436054630) (lf 102816082665643) (lf 102816082665643)) (lf 106115288670369) (lf 131407143526567)) (node (node (lf 84022336846697872777953286) (lf 3359103) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 11879702701) (lf 7315628109) (lf 16040943791)) (node (node (lf 4228112411) (lf 123155772080156) (lf 4228112411) (lf 4228112411)) (lf 11437512780695877238806) (lf 1108003719927611542) (lf 17114783975))) (node (node (node (lf 10000375941) (lf 3162395) (lf 10000375941) (lf 10000375941)) (node (lf 8412526037914533249156) (lf 139650862661696) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 69823350956079) (lf 123710025113761)) (node (node (lf 9731940489) (lf 3342675) (lf 9731940489) (lf 9731940489)) (lf 59926672416805) (lf 1859779) (lf 15638257893)) (node (node (lf 10330320810210796666888) (lf 12886007872) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 3691421747) (lf 909391) (lf 15906709681)) (node (node (lf 1318945) (lf 123156577386536) (lf 1318945) (lf 1318945)) (lf 101717040857256) (lf 6376087635) (lf 17114816699))) (node (node (node (lf 1122313) (lf 3408169) (lf 1122313) (lf 1122313)) (node (lf 127005875298467) (lf 14227767375) (lf 127005875298467) (lf 127005875298467)) (lf 105015911309487) (lf 15772475619)) (node (node (lf 12013707411) (lf 3490145) (lf 12013707411) (lf 12013707411)) (lf 8707709976289488437388) (lf 12027664488512300269574) (lf 15906726115)) (node (node (lf 981871590655615122) (lf 1106044) (lf 981871590655615122) (lf 981871590655615122)) (lf 12550824099) (lf 15101206673) (lf 811059)) (node (node (lf 123705863938193) (lf 126455380754476) (lf 123705863938193) (lf 123705863938193)) (lf 7010609527555859234970) (lf 68725718605853) (lf 141304358887647))) (node (node (node (lf 95118293049477) (lf 3473717) (lf 95118293049477) (lf 95118293049477)) (node (lf 128105521160359) (lf 125358553464916) (lf 128105521160359) (lf 128105521160359)) (lf 1441187619047702560) (lf 130307497435301)) (node (node (lf 46732801122309) (lf 3309935) (lf 46732801122309) (lf 46732801122309)) (lf 16040452267) (lf 745551) (lf 13429788191944845590604)) (node (node (lf 121506572230805) (lf 15033171992) (lf 121506572230805) (lf 121506572230805)) (lf 101716973625493) (lf 121510330785941) (lf 1859763)) (node (node (lf 15235113123) (lf 102266795671606) (lf 15235113123) (lf 15235113123)) (lf 68723570860061) (lf 121510330736797) (lf 3162371))))) (node (node (node (node (node (lf 155653) (lf 3252619) (lf 155653) (lf 155653)) (node (lf 55528894275619) (lf 116560447045686) (lf 55528894275619) (lf 55528894275619)) (lf 68723839311917) (lf 1008927826794610844)) (node (node (lf 918828892453707908) (lf 3424567) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 8560081976655523119240) (lf 125358687682646) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 106115691421873) (lf 9003074083391570215076)) (node (node (lf 99516339626117) (lf 3252619) (lf 99516339626117) (lf 99516339626117)) (lf 1450033) (lf 1679555) (lf 15906676941)) (node (node (lf 8117288054694580748428) (lf 92369446043676) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 9002857885867424759956) (lf 1098995421161226388) (lf 16443416757))) (node (node (node (lf 1409359877) (lf 3260687) (lf 1409359877) (lf 1409359877)) (node (lf 95119098552453) (lf 12483264570) (lf 95119098552453) (lf 95119098552453)) (lf 864795044787617948) (lf 9371954918371161129118)) (node (node (lf 1695919) (lf 3342663) (lf 1695919) (lf 1695919)) (lf 102816082649251) (lf 9445602264933595480224) (lf 9076870068535266394278)) (node (node (lf 118209782145171) (lf 3539327) (lf 118209782145171) (lf 118209782145171)) (lf 97318390276241) (lf 14027432077) (lf 140203773485231)) (node (node (lf 10805829787) (lf 94569274638376) (lf 10805829787) (lf 10805829787)) (lf 7010591510958326464662) (lf 794711) (lf 16577650871))) (node (node (node (lf 13221798021) (lf 3391773) (lf 13221798021) (lf 13221798021)) (node (lf 56628540137507) (lf 14362001475) (lf 56628540137507) (lf 56628540137507)) (lf 69823216705583) (lf 1013431976714698912)) (node (node (lf 14026940553) (lf 3490135) (lf 14026940553) (lf 14026940553)) (lf 103915728511147) (lf 15369609413) (lf 15638257833)) (node (node (lf 10404224882845128286226) (lf 1695879) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 3691405347) (lf 1712209) (lf 1153052362330144976)) (node (node (lf 53328528777241) (lf 98967589650476) (lf 53328528777241) (lf 53328528777241)) (lf 34638576050203) (lf 14967087323) (lf 1711436586065690684))) (node (node (node (lf 11342585993) (lf 3309867) (lf 11342585993) (lf 11342585993)) (node (lf 8486322024707295297670) (lf 15034081376) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 140200551833775) (lf 59930430972003)) (node (node (lf 1220629) (lf 3424613) (lf 1220629) (lf 1220629)) (lf 7449485359) (lf 13356277897) (lf 16040943787)) (node (node (lf 51129237069845) (lf 11543085080) (lf 51129237069845) (lf 51129237069845)) (lf 11363464594523139899412) (lf 14698586323) (lf 2007267)) (node (node (lf 1008911880453079184) (lf 105565196386356) (lf 1008911880453079184) (lf 1008911880453079184)) (lf 9224227823600260169882) (lf 68725718556749) (lf 9445881521099734106334)))) (node (node (node (node (lf 1106053) (lf 3350935) (lf 1106053) (lf 1106053)) (node (lf 55528894308389) (lf 126456051843126) (lf 55528894308389) (lf 55528894308389)) (lf 68723570810909) (lf 105784551419033653416149022)) (node (node (lf 385055) (lf 3391803) (lf 385055) (lf 385055)) (node (lf 1400875) (lf 125359358771296) (lf 1400875) (lf 1400875)) (lf 106115691389089) (lf 61029942616103)) (node (node (lf 810733704834072708) (lf 3375485) (lf 810733704834072708) (lf 810733704834072708)) (lf 35737416605737) (lf 1925327) (lf 1067481769849749676)) (node (node (lf 8117414157133615890572) (lf 102265050841116) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 1499191) (lf 5839151127) (lf 974935))) (node (node (node (lf 2483200005) (lf 3178773) (lf 2483200005) (lf 2483200005)) (node (lf 125905424130181) (lf 13893107776) (lf 125905424130181) (lf 125905424130181)) (lf 35738356244535) (lf 6510338081)) (node (node (lf 3288473613) (lf 3260747) (lf 3288473613) (lf 3288473613)) (lf 1053937981860438178) (lf 565315) (lf 9076870067985174806694)) (node (node (lf 963870385950048390) (lf 10470088732) (lf 963870385950048390) (lf 963870385950048390)) (lf 11879686289) (lf 15906611405) (lf 17248936173)) (node (node (lf 10671579287) (lf 105564391079976) (lf 10671579287) (lf 10671579287)) (lf 9076653869361651826838) (lf 696345) (lf 8523849851))) (node (node (node (lf 188423) (lf 3178785) (lf 188423) (lf 188423)) (node (lf 96218610196643) (lf 15301640259) (lf 96218610196643) (lf 96218610196643)) (lf 106115691405471) (lf 1153045214430625952)) (node (node (lf 7674638256168252833928) (lf 3277149) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 103915460010125) (lf 15369543813) (lf 1908905)) (node (node (lf 102815008792731) (lf 14362402902) (lf 102815008792731) (lf 102815008792731)) (lf 12282405043) (lf 1712333) (lf 1153052362061512880)) (node (node (lf 53330676293657) (lf 13087637548) (lf 53330676293657) (lf 53330676293657)) (lf 94905178124558541550600218) (lf 14967070931) (lf 2089087))) (node (node (node (lf 24740957888517) (lf 3457325) (lf 24740957888517) (lf 24740957888517)) (node (lf 10920940892388331929636) (lf 15436734566) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 9371810785588483047582) (lf 13134568226422340206660)) (node (node (lf 29139004497941) (lf 3408231) (lf 29139004497941) (lf 29139004497941)) (lf 7449468967) (lf 1044949476048404616) (lf 1941613)) (node (node (lf 85837127663781805736280084) (lf 12885426200) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 11363464594523139899412) (lf 14698569875) (lf 2023651)) (node (node (lf 11208532131) (lf 116560312827956) (lf 11208532131) (lf 11208532131)) (lf 35738222026781) (lf 105180088500219139439820828) (lf 9445881518900173848766)))) (node (node (node (node (lf 1204359) (lf 3490053) (lf 1204359) (lf 1204359)) (node (lf 88255274378863047984037892) (lf 13087752250) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 106115557187741) (lf 123710025195679)) (node (node (lf 1187975) (lf 3375425) (lf 1187975) (lf 1187975)) (node (lf 10994736874783114616866) (lf 126459138850916) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 106115557171361) (lf 108203214782563297027211302)) (node (node (lf 30238247673875) (lf 3473789) (lf 30238247673875) (lf 30238247673875)) (lf 11215841098488869093392) (lf 1053962173398220994) (lf 13503584176538449985582)) (node (node (lf 4228128799) (lf 13892812828) (lf 4228128799) (lf 4228128799)) (lf 11437260579116744491030) (lf 1108007568553951430) (lf 8523800631))) (node (node (node (lf 10000343173) (lf 3408153) (lf 10000343173) (lf 10000343173)) (node (lf 125906229436549) (lf 125357211287616) (lf 125906229436549) (lf 125906229436549)) (lf 35738356211759) (lf 141302345490653)) (node (node (lf 3288604689) (lf 3211601) (lf 3288604689) (lf 3288604689)) (lf 59926672416811) (lf 1614019) (lf 7047274537)) (node (node (lf 1677910025) (lf 12080701492) (lf 1677910025) (lf 1677910025)) (lf 12953460881) (lf 663631) (lf 17248936113)) (node (node (lf 14966579351) (lf 13892911144) (lf 14966579351) (lf 14966579351)) (lf 106115288719529) (lf 6376104027) (lf 8523833403))) (node (node (node (lf 1237127) (lf 3260711) (lf 1237127) (lf 1237127)) (node (lf 127005338443943) (lf 1597564) (lf 127005338443943) (lf 127005338443943)) (lf 140200686117047) (lf 15504023779)) (node (node (lf 1812127763) (lf 3318163) (lf 1812127763) (lf 1812127763)) (lf 8707655931444491223180) (lf 125908377182341) (lf 7449960547)) (node (node (lf 120409073885339) (lf 15301927012) (lf 120409073885339) (lf 120409073885339)) (lf 12550856883) (lf 1843409) (lf 974899)) (node (node (lf 123705863954589) (lf 117659287601196) (lf 123705863954589) (lf 123705863954589)) (lf 105015911211163) (lf 1810525) (lf 14093884496544365527102))) (node (node (node (lf 95118293082253) (lf 3375413) (lf 95118293082253) (lf 95118293082253)) (node (lf 101716705222823) (lf 17047347326) (lf 101716705222823) (lf 101716705222823)) (lf 35738356162593) (lf 13134568226422339960868)) (node (node (lf 29139004465157) (lf 3211631) (lf 29139004465157) (lf 29139004465157)) (lf 16040468655) (lf 647245) (lf 68726792429613)) (node (node (lf 88521223397517) (lf 1695768) (lf 88521223397517) (lf 88521223397517)) (lf 103915996995733) (lf 5704818709) (lf 2056403)) (node (node (lf 11476983971) (lf 126455917625396) (lf 11476983971) (lf 11476983971)) (lf 68723570860085) (lf 123709890928845) (lf 141304358772929)))) (node (node (node (node (lf 1597603) (lf 3178761) (lf 1597603) (lf 1597603)) (node (lf 99517413499043) (lf 117660227125306) (lf 99517413499043) (lf 99517413499043)) (lf 106115557138605) (lf 140202699612375)) (node (node (lf 1302663) (lf 3522881) (lf 1302663) (lf 1302663)) (node (lf 129204361732267) (lf 139653412798566) (lf 129204361732267) (lf 129204361732267)) (lf 141300197695649) (lf 135805726941383)) (node (node (lf 84023517438318590189256710) (lf 3383707) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 106114751783081) (lf 7315496973) (lf 17114718439)) (node (node (lf 6375596059) (lf 125354795368476) (lf 6375596059) (lf 6375596059)) (lf 11437512784544503480342) (lf 1108007568553853078) (lf 17114783959))) (node (node (node (lf 11074117765) (lf 3195163) (lf 11074117765) (lf 11074117765)) (node (lf 8412526040113556504708) (lf 1597519) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 69823350956063) (lf 141302345490593)) (node (node (lf 10805715085) (lf 3391829) (lf 10805715085) (lf 10805715085)) (lf 90671650296583557193433100) (lf 1613893) (lf 15638257893)) (node (node (lf 1269787) (lf 1597447) (lf 1269787) (lf 1269787)) (lf 3959857203) (lf 1712335) (lf 17248919761)) (node (node (lf 35736342749213) (lf 125355600674856) (lf 35736342749213) (lf 35736342749213)) (lf 105565532897448) (lf 6376087579) (lf 16846250171))) (node (node (node (lf 13745036271621) (lf 3457321) (lf 13745036271621) (lf 13745036271621)) (node (lf 127005875364007) (lf 14228774996) (lf 127005875364007) (lf 127005875364007)) (lf 105015911309471) (lf 15504007331)) (node (node (lf 10403111059) (lf 3514795) (lf 10403111059) (lf 10403111059)) (lf 1433647) (lf 15503909063) (lf 16846266603)) (node (node (lf 981886983952621714) (lf 17046683655) (lf 981886983952621714) (lf 981886983952621714)) (lf 12550824083) (lf 5839167571) (lf 679987)) (node (node (lf 123708011454621) (lf 11543740460) (lf 123708011454621) (lf 123708011454621)) (lf 9224227824150620029098) (lf 68725987057749) (lf 140204578693311))) (node (node (node (lf 112711552966797) (lf 3506485) (lf 112711552966797) (lf 112711552966797)) (node (lf 128105521160357) (lf 126458065109076) (lf 128105521160357) (lf 128105521160357)) (lf 11806208975238779502624) (lf 9003074085041039229124)) (node (node (lf 83418980732527781374738436) (lf 3342703) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 12819226791) (lf 876623) (lf 13429720636300764741676)) (node (node (lf 121506572230797) (lf 15301640216) (lf 121506572230797) (lf 121506572230797)) (lf 134702591025317) (lf 121510330671253) (lf 1728691)) (node (node (lf 8338730055520019054755) (lf 105565330604086) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 35738221977645) (lf 1008927827197329612) (lf 3187075))))) (node (node (node (node (node (lf 286725) (lf 3285391) (lf 286725) (lf 286725)) (node (lf 29140078370853) (lf 117659958689846) (lf 29140078370853) (lf 29140078370853)) (lf 68723839311901) (lf 1826911)) (node (node (lf 253969) (lf 3473719) (lf 253969) (lf 253969)) (node (lf 8560118005452542083208) (lf 126458199326806) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 106115691421857) (lf 9003074085041038983332)) (node (node (lf 117108525670533) (lf 3449251) (lf 117108525670533) (lf 117108525670533)) (lf 26941189365801) (lf 1794253) (lf 15906676909)) (node (node (lf 8117414157133615939732) (lf 94568469331996) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 9002839869819446395028) (lf 9003002017000365523092) (lf 2023543))) (node (node (node (lf 2483101701) (lf 3293455) (lf 2483101701) (lf 2483101701)) (node (lf 125905692598437) (lf 139650460008506) (lf 125905692598437) (lf 125905692598437)) (lf 851282596235411612) (lf 9371950412022486253726)) (node (node (lf 927837191354318982) (lf 3162443) (lf 927837191354318982) (lf 927837191354318982)) (lf 129205167055019) (lf 9445602264933327044768) (lf 8781695141208057757862)) (node (node (lf 118209782210711) (lf 196615) (lf 118209782210711) (lf 118209782210711)) (lf 11879686313) (lf 14832738501) (lf 140203773452463)) (node (node (lf 10805829783) (lf 98967321215016) (lf 10805829783) (lf 10805829783)) (lf 9076653869361651925158) (lf 712729) (lf 1144050110474928310))) (node (node (node (lf 7231862348606289805445) (lf 3440925) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 56628540203047) (lf 14362894422) (lf 56628540203047) (lf 56628540203047)) (lf 69823216672799) (lf 1153045214564941984)) (node (node (lf 11879587985) (lf 3178841) (lf 11879587985) (lf 11879587985)) (lf 103915460059301) (lf 13758931077) (lf 1908965)) (node (node (lf 10404368998033204142098) (lf 14227767303) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 3691405331) (lf 1513262256791076940) (lf 1153052362330144944)) (node (node (lf 35736342732817) (lf 100067101294636) (lf 35736342732817) (lf 35736342732817)) (lf 67623924883483) (lf 14832853203) (lf 1711436586065559612))) (node (node (node (lf 756683911430455428) (lf 3375405) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1384489) (lf 15301640271) (lf 1384489) (lf 1384489)) (lf 140200551833759) (lf 57731139264549)) (node (node (lf 29138736029715) (lf 3457381) (lf 29138736029715) (lf 29138736029715)) (lf 3154468903) (lf 15638077637) (lf 15772442795)) (node (node (lf 51129237069837) (lf 12080021528) (lf 51129237069837) (lf 51129237069837)) (lf 1387141674136125476) (lf 14295916691) (lf 2007251)) (node (node (lf 1335331) (lf 13087703092) (lf 1335331) (lf 1335331)) (lf 1548349) (lf 51132995575837) (lf 9445881521099734106302)))) (node (node (node (node (lf 1204357) (lf 3416479) (lf 1204357) (lf 1204357)) (node (lf 29140078338053) (lf 12214829110) (lf 29140078338053) (lf 29140078338053)) (lf 68723570745373) (lf 105785658223678075989245982)) (node (node (lf 647199) (lf 3440955) (lf 647199) (lf 647199)) (node (lf 32438747504683) (lf 126458870415456) (lf 32438747504683) (lf 32438747504683)) (lf 141300197744825) (lf 108203214782563847118798918)) (node (node (lf 954848892909928580) (lf 3391869) (lf 954848892909928580) (lf 954848892909928580)) (lf 26941055115281) (lf 1794243) (lf 1957999)) (node (node (lf 1302559) (lf 10469531676) (lf 1302559) (lf 1302559)) (lf 30239992635415) (lf 6376054807) (lf 974903))) (node (node (node (lf 4630683653) (lf 3211543) (lf 4630683653) (lf 4630683653)) (node (lf 99517413499013) (lf 116561118134336) (lf 99517413499013) (lf 99517413499013)) (lf 35738356244527) (lf 6510321697)) (node (node (lf 2214731785) (lf 3293515) (lf 2214731785) (lf 2214731785)) (lf 1053944578930204834) (lf 581699) (lf 1908841)) (node (node (lf 963870386419851398) (lf 11274616839) (lf 963870386419851398) (lf 963870386419851398)) (lf 106114751733905) (lf 14832738445) (lf 16040960209)) (node (node (lf 12819095707) (lf 11274838056) (lf 12819095707) (lf 12819095707)) (lf 9076653868811560468630) (lf 794649) (lf 8389615723))) (node (node (node (lf 319495) (lf 3178789) (lf 319495) (lf 319495)) (node (lf 100616656707747) (lf 15302418532) (lf 100616656707747) (lf 100616656707747)) (lf 140200686117051) (lf 1859683)) (node (node (lf 1204243) (lf 3211615) (lf 1204243) (lf 1204243)) (lf 130303739076749) (lf 125908377247941) (lf 1925227)) (node (node (lf 120407194837147) (lf 15033171975) (lf 120407194837147) (lf 120407194837147)) (lf 12550840499) (lf 15101206733) (lf 1153051262549885104)) (node (node (lf 53330676293649) (lf 11543371820) (lf 53330676293649) (lf 53330676293649)) (lf 94905178115550791936065562) (lf 16846151899) (lf 14093884496544902529118))) (node (node (node (lf 42334217805837) (lf 3522861) (lf 42334217805837) (lf 42334217805837)) (node (lf 10920940888539839889416) (lf 1015887) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 9371806279240076607646) (lf 13134568226422340206628)) (node (node (lf 46731190542357) (lf 3424615) (lf 46731190542357) (lf 46731190542357)) (lf 7449600047) (lf 127556637982856) (lf 68726792478821)) (node (node (lf 85837127663781805736280076) (lf 548888) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 1387141674136010772) (lf 1744981) (lf 2023635)) (node (node (lf 11476967587) (lf 117659824472116) (lf 11476967587) (lf 11476967587)) (lf 68723839311931) (lf 123709890978005) (lf 9408965512754617893054)))) (node (node (node (node (lf 1335431) (lf 3514795) (lf 1335431) (lf 1335431)) (node (lf 95119098552483) (lf 12482895930) (lf 95119098552483) (lf 95119098552483)) (lf 103916399665325) (lf 140202833862871)) (node (node (lf 1302673) (lf 3408193) (lf 1302673) (lf 1302673)) (node (lf 10994736881380318601250) (lf 15301836900) (lf 10994736881380318601250) (lf 10994736881380318601250)) (lf 141300197728441) (lf 131407277777063)) (node (node (lf 30238650343447) (lf 3506557) (lf 30238650343447) (lf 30238650343447)) (lf 97318524526761) (lf 1679437) (lf 16040943847)) (node (node (lf 6375612447) (lf 116558702215196) (lf 6375612447) (lf 6375612447)) (lf 11437512784544503578662) (lf 999917328870719638) (lf 7986798647))) (node (node (node (lf 11074084997) (lf 3424537) (lf 11074084997) (lf 11074084997)) (node (lf 6641602578041397330052) (lf 126456722931776) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 35738356211743) (lf 123710025212065)) (node (node (lf 5436219409) (lf 3195219) (lf 5436219409) (lf 5436219409)) (lf 59926403964965) (lf 1630403) (lf 7047258153)) (node (node (lf 2214797333) (lf 12214919222) (lf 2214797333) (lf 2214797333)) (lf 7084346957107568115856) (lf 647239) (lf 16040730801)) (node (node (lf 14966841503) (lf 116559507521576) (lf 14966841503) (lf 14966841503)) (lf 106115288703145) (lf 6241869907) (lf 17114816747))) (node (node (node (lf 1368199) (lf 3326247) (lf 1368199) (lf 1368199)) (node (lf 127005875314855) (lf 17046683715) (lf 127005875314855) (lf 127005875314855)) (lf 140200686117039) (lf 15772459235)) (node (node (lf 10134659219) (lf 3342687) (lf 10134659219) (lf 10134659219)) (lf 8707709976289488486540) (lf 8412670172895966150788) (lf 7449960491)) (node (node (lf 120409073901723) (lf 15435874311) (lf 120409073901723) (lf 120409073901723)) (lf 12282388643) (lf 15101206673) (lf 1007715)) (node (node (lf 123708011454623) (lf 123156845821996) (lf 123708011454623) (lf 123708011454623)) (lf 138001528610971) (lf 68725987057755) (lf 14093884494345342271550))) (node (node (node (lf 112710479126669) (lf 3391797) (lf 112710479126669) (lf 112710479126669)) (node (lf 97318121824393) (lf 117661971955796) (lf 97318121824393) (lf 97318121824393)) (lf 11806208975238779502624) (lf 130307497681061)) (node (node (lf 46731190509573) (lf 3244399) (lf 46731190509573) (lf 46731190509573)) (lf 11745452199) (lf 745549) (lf 59930162339885)) (node (node (lf 121506840682651) (lf 14227767320) (lf 121506840682651) (lf 121506840682651)) (lf 103916265447589) (lf 12544200348022960848916) (lf 2056371)) (node (node (lf 12013854883) (lf 12080611380) (lf 12013854883) (lf 12013854883)) (lf 33539064438813) (lf 123709890928797) (lf 17248821441)))) (node (node (node (node (lf 873787397950718084) (lf 3162383) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125905692565667) (lf 123157785346106) (lf 125905692565667) (lf 125905692565667)) (lf 106115557138589) (lf 140202699612319)) (node (node (lf 1433735) (lf 3547567) (lf 1433735) (lf 1433735)) (node (lf 102815948431523) (lf 17046683772) (lf 102815948431523) (lf 102815948431523)) (lf 7121298999747529801888) (lf 131407143297191)) (node (node (lf 84023517546408279781031942) (lf 3408255) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 11879702697) (lf 14027432133) (lf 16040911023)) (node (node (lf 4228112407) (lf 126454307012636) (lf 4228112407) (lf 4228112407)) (lf 105015777091735) (lf 9076798001593970114710) (lf 17114783927))) (node (node (node (lf 13221601413) (lf 3244315) (lf 13221601413) (lf 13221601413)) (node (lf 1368103) (lf 1695939) (lf 1368103) (lf 1368103)) (lf 34638576148527) (lf 141302345474257)) (node (node (lf 14026940557) (lf 3424597) (lf 14026940557) (lf 14026940557)) (lf 90673421238059478307651620) (lf 11953940565911115702338) (lf 128108608659625)) (node (node (lf 32437673631771) (lf 1105987) (lf 32437673631771) (lf 32437673631771)) (lf 3557187619) (lf 1695943) (lf 17248919729)) (node (node (lf 35736342749209) (lf 126455112319016) (lf 35736342749209) (lf 35736342749209)) (lf 105565532881064) (lf 6107586587) (lf 16846119099))) (node (node (node (lf 22541129293829) (lf 3522857) (lf 22541129293829) (lf 22541129293829)) (node (lf 6715398561535624495238) (lf 14362001487) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 140200551866551) (lf 15772442787)) (node (node (lf 12013723795) (lf 3539297) (lf 12013723795) (lf 12013723795)) (lf 3288719403) (lf 8486466157489704943750) (lf 15906726059)) (node (node (lf 1286173) (lf 17046757502) (lf 1286173) (lf 1286173)) (lf 6863008549520194945170) (lf 6107603027) (lf 13651140118577370775602)) (node (node (lf 123708011454609) (lf 139649520484396) (lf 123708011454609) (lf 123708011454609)) (lf 9224227824150620029082) (lf 53332555767837) (lf 140204310388959))) (node (node (node (lf 774704907479523460) (lf 3522869) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 128105521225897) (lf 14228095060) (lf 128105521225897) (lf 128105521225897)) (lf 1441187619047604256) (lf 9003074085041039229092)) (node (node (lf 99516339626131) (lf 3482023) (lf 99516339626131) (lf 99516339626131)) (lf 16040452263) (lf 876635) (lf 15906726117)) (node (node (lf 121508719730843) (lf 15435874328) (lf 121508719730843) (lf 121508719730843)) (lf 103915996881045) (lf 1098999269653364932) (lf 9224480056518695862450)) (node (node (lf 1351717) (lf 13087719478) (lf 1351717) (lf 1351717)) (lf 35738221977629) (lf 1008927827197329564) (lf 3195139))))) (node (node (node (node (node (lf 548869) (lf 3293443) (lf 548869) (lf 548869)) (node (lf 55528357437477) (lf 123157516910646) (lf 55528357437477) (lf 55528357437477)) (lf 33538661785629) (lf 69825498701915)) (node (node (lf 385041) (lf 3522871) (lf 385041) (lf 385041)) (node (lf 8560118009301034123400) (lf 14362312790) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 141300197744829) (lf 1892455)) (node (node (lf 117110136348821) (lf 3187075) (lf 117110136348821) (lf 117110136348821)) (lf 35737416622125) (lf 1925325) (lf 15906480301)) (node (node (lf 8117414157133615939724) (lf 98966515908636) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 9002857884217955877012) (lf 1098999269653250196) (lf 1040503))) (node (node (node (lf 4630585349) (lf 3326223) (lf 4630585349) (lf 4630585349)) (node (lf 99517145063557) (lf 13087801408) (lf 99517145063557) (lf 99517145063557)) (lf 864795044384964764) (lf 1843297)) (node (node (lf 1187857) (lf 3195211) (lf 1187857) (lf 1187857)) (lf 129205167022243) (lf 9445602263833815416992) (lf 9076843046387410583718)) (node (node (lf 819742003734659206) (lf 1105944) (lf 819742003734659206) (lf 819742003734659206)) (lf 106114751766673) (lf 15906480325) (lf 9372022478413690945710)) (node (node (lf 12819112095) (lf 100066832859176) (lf 12819112095) (lf 12819112095)) (lf 9076653869361651925142) (lf 794709) (lf 966760))) (node (node (node (lf 1105927) (lf 3473693) (lf 1105927) (lf 1105927)) (node (lf 88858040197222780681601030) (lf 15033172035) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 106115691405495) (lf 9445746397716005126304)) (node (node (lf 14027071633) (lf 3359067) (lf 14027071633) (lf 14027071633)) (lf 130303739125925) (lf 15369674949) (lf 15638241449)) (node (node (lf 10404369013426501148690) (lf 14228185172) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 3959840803) (lf 1513254010252525584) (lf 1071986469257216176)) (node (node (lf 53330676293661) (lf 102266124582956) (lf 53330676293661) (lf 53330676293661)) (lf 94905178124558541550665770) (lf 16846135515) (lf 14020088513050138345532))) (node (node (node (lf 1155085) (lf 3391789) (lf 1155085) (lf 1155085)) (node (lf 57727649128487) (lf 15302516836) (lf 57727649128487) (lf 57727649128487)) (lf 7084410014100092207262) (lf 59930430971941)) (node (node (lf 29139004465171) (lf 3539301) (lf 29139004465171) (lf 29139004465171)) (lf 7449468971) (lf 14027366537) (lf 16846250155)) (node (node (lf 85835946946058649289785356) (lf 12214255640) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 1387141674136125460) (lf 14698602707) (lf 2007219)) (node (node (lf 2617548835) (lf 12080242740) (lf 2617548835) (lf 2617548835)) (lf 35738222026805) (lf 68725718556701) (lf 9445881521099733975230)))) (node (node (node (node (lf 1335429) (lf 3449251) (lf 1335429) (lf 1335429)) (node (lf 55528894341157) (lf 139650191573046) (lf 55528894341157) (lf 55528894341157)) (lf 106115557187765) (lf 123710025195735)) (node (node (lf 647215) (lf 3522875) (lf 647215) (lf 647215)) (node (lf 32438613270563) (lf 15033401440) (lf 32438613270563) (lf 32438613270563)) (lf 141300197744801) (lf 108203214782563847118798886)) (node (node (lf 954862087049461892) (lf 3416479) (lf 954862087049461892) (lf 954862087049461892)) (lf 35737416605713) (lf 1925315) (lf 69826438291503)) (node (node (lf 2214846491) (lf 13087506460) (lf 2214846491) (lf 2214846491)) (lf 34638307581975) (lf 47834326425623) (lf 8523800679))) (node (node (node (lf 4630814725) (lf 3227927) (lf 4630814725) (lf 4630814725)) (node (lf 125906229502117) (lf 117660629778496) (lf 125906229502117) (lf 125906229502117)) (lf 35738356244511) (lf 12986944728738600452128)) (node (node (lf 3288473609) (lf 3342667) (lf 3288473609) (lf 3288473609)) (lf 1053944579064422562) (lf 680003) (lf 7047274597)) (node (node (lf 1677910037) (lf 11275395112) (lf 1677910037) (lf 1677910037)) (lf 12953460905) (lf 15906480269) (lf 16040960177)) (node (node (lf 14966579355) (lf 13087604776) (lf 14966579355) (lf 14966579355)) (lf 106115288719541) (lf 1549291054145634328) (lf 8389615707))) (node (node (node (lf 581639) (lf 3211559) (lf 581639) (lf 581639)) (node (lf 127004935774371) (lf 15435874371) (lf 127004935774371) (lf 127004935774371)) (lf 106115691372719) (lf 6913040483)) (node (node (lf 1543675923) (lf 3244383) (lf 1543675923) (lf 1543675923)) (lf 6936768500368374268044) (lf 117111747289221) (lf 7449976939)) (node (node (lf 102814874558611) (lf 15033491552) (lf 102814874558611) (lf 102814874558611)) (lf 12148170915) (lf 123709085556881) (lf 1007735)) (node (node (lf 87046200935750735069642768) (lf 13892943916) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 105016045559979) (lf 14967070875) (lf 14093884496544902529086))) (node (node (node (lf 86321394720901) (lf 3178801) (lf 86321394720901) (lf 86321394720901)) (node (lf 10920940892388331913224) (lf 1695868) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 1581121) (lf 13134550210374361710628)) (node (node (lf 29138736029701) (lf 3178857) (lf 29138736029701) (lf 29138736029701)) (lf 11879702695) (lf 127557309087880) (lf 68726792478765)) (node (node (lf 85837127663780156267462668) (lf 1597464) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 101716973740181) (lf 6241820741) (lf 2023603)) (node (node (lf 12013838499) (lf 123157382692916) (lf 12013838499) (lf 12013838499)) (lf 33539064504365) (lf 123709890977949) (lf 17249067233)))) (node (node (node (node (lf 1335443) (lf 3547567) (lf 1335443) (lf 1335443)) (node (lf 99517145063587) (lf 13893058618) (lf 99517145063587) (lf 99517145063587)) (lf 103916399665309) (lf 123710025162911)) (node (node (lf 1433745) (lf 3440961) (lf 1433745) (lf 1433745)) (node (lf 96218878664867) (lf 139653278580836) (lf 96218878664867) (lf 96218878664867)) (lf 106115557105825) (lf 131407143526599)) (node (node (lf 47832447000599) (lf 3539325) (lf 47832447000599) (lf 47832447000599)) (lf 106114751783085) (lf 6241755205) (lf 17114718443)) (node (node (lf 2080595991) (lf 117658213859356) (lf 2080595991) (lf 2080595991)) (lf 11437512784544503578646) (lf 1108007568553951382) (lf 7986667575))) (node (node (node (lf 13221568645) (lf 3522841) (lf 13221568645) (lf 13221568645)) (node (lf 8412490009117514285188) (lf 12885917760) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 69823350956087) (lf 141302345490641)) (node (node (lf 82209907429036952849055752) (lf 3227987) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 59926403964941) (lf 1728707) (lf 1621353597059760168)) (node (node (lf 2214797321) (lf 12483354682) (lf 2214797321) (lf 2214797321)) (lf 1466419) (lf 778319) (lf 17248919785)) (node (node (lf 8191210140627843104918) (lf 117659019165736) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 105565532897460) (lf 6241869851) (lf 17114816731))) (node (node (node (lf 1630343) (lf 3375401) (lf 1630343) (lf 1630343)) (node (lf 100617059360931) (lf 17047249022) (lf 100617059360931) (lf 100617059360931)) (lf 140200686117023) (lf 15369789603)) (node (node (lf 10403094675) (lf 3408225) (lf 10403094675) (lf 10403094675)) (lf 8707709974640019669132) (lf 1630279) (lf 16040960235)) (node (node (lf 120409073868947) (lf 15436144742) (lf 120409073868947) (lf 120409073868947)) (lf 12282388627) (lf 1712273) (lf 1007667)) (node (node (lf 106113677893777) (lf 125355869110316) (lf 106113677893777) (lf 106113677893777)) (lf 102816351084699) (lf 68725718605909) (lf 115457101795695841518534718))) (node (node (node (lf 112711552868493) (lf 3424565) (lf 112711552868493) (lf 112711552868493)) (node (lf 101716168335497) (lf 123159530176596) (lf 101716168335497) (lf 101716168335497)) (lf 1441187619047702576) (lf 125909316706469)) (node (node (lf 46732801187861) (lf 3285391) (lf 46732801187861) (lf 46732801187861)) (lf 12819226795) (lf 876621) (lf 68726792233005)) (node (node (lf 86322065875085) (lf 14362001432) (lf 86322065875085) (lf 86322065875085)) (lf 103916265447573) (lf 121510330785989) (lf 1859795)) (node (node (lf 15235080355) (lf 139650057355316) (lf 15235080355) (lf 15235080355)) (lf 68723570860077) (lf 123709890863261) (lf 141304291655872)))) (node (node (node (node (lf 1089541) (lf 3211535) (lf 1089541) (lf 1089541)) (node (lf 125906229436579) (lf 125356808634426) (lf 125906229436579) (lf 125906229436579)) (lf 106115557073053) (lf 140202699579551)) (node (node (lf 1433759) (lf 3178821) (lf 1433759) (lf 1433759)) (lf 129204227498147) (lf 9445602264933595545776) (lf 135805189808295)) (node (node (lf 100615985488019) (lf 3441023) (lf 100615985488019) (lf 100615985488019)) (lf 12953460911) (lf 14832771277) (lf 17114718383)) (node (node (lf 6375596055) (lf 10469998620) (lf 6375596055) (lf 6375596055)) (lf 101717107859607) (lf 712789) (lf 16577781975))) (node (node (node (lf 11074183301) (lf 3277083) (lf 11074183301) (lf 11074183301)) (node (lf 30239724216359) (lf 14227767363) (lf 30239724216359) (lf 30239724216359)) (lf 34638576148511) (lf 123709890896033)) (node (node (lf 10805715081) (lf 3473749) (lf 10805715081) (lf 10805715081)) (lf 90673421238059478307602444) (lf 11953868503918561476612) (lf 1908967)) (node (node (lf 32437539397651) (lf 1597575) (lf 32437539397651) (lf 32437539397651)) (lf 3557187603) (lf 1827023) (lf 17248886961)) (node (node (lf 53330676293663) (lf 11275305000) (lf 53330676293663) (lf 53330676293663)) (lf 1531963) (lf 8255135771) (lf 1144052309766652090))) (node (node (node (lf 9739988966106397196292) (lf 3195179) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 8486285992611741450374) (lf 14362992726) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 140200551866543) (lf 8634112179769926238370)) (node (node (lf 14161240211) (lf 3375461) (lf 14161240211) (lf 14161240211)) (lf 3288719399) (lf 14027382981) (lf 16040943843)) (node (node (lf 51129505521691) (lf 10469212184) (lf 51129505521691) (lf 51129505521691)) (lf 1482805) (lf 102157552558725185994768402) (lf 2023669)) (node (node (lf 864779649745649808) (lf 100067638165556) (lf 864779649745649808) (lf 864779649745649808)) (lf 9224227824150619963546) (lf 68725987057741) (lf 140204310257855))) (node (node (node (lf 918820095555379332) (lf 3359031) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 6789194545579406164104) (lf 139652204838996) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1441187618913386528) (lf 8707908163813707907236)) (node (node (lf 117108525670547) (lf 3359091) (lf 117108525670547) (lf 117108525670547)) (lf 16040583343) (lf 12175328519692063703106) (lf 15906726061)) (node (node (lf 88521223348365) (lf 1015832) (lf 88521223348365) (lf 88521223348365)) (lf 6936804533563976614036) (lf 990909030104334484) (lf 16443547861)) (node (node (lf 29139809902627) (lf 12214460470) (lf 29139809902627) (lf 29139809902627)) (lf 68723839311925) (lf 1008927827197264028) (lf 3219847))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x29d454fc4c70af9 0x168c53b4aa18b46 0x16b44bb4aa394ea 0x143c00e4aa58b46) (w 0x1b0412a82868a1f 0x85c113801c954f 0x107c0ed84a29553 0x7640e980a49557)) (q (w 0x1ed43db8512955b 0x10641e982d4955f 0x2074483886e9563 0x21d2559c0910626) (w 0x1e143d34ab5921e 0x2ae635787a6956f 0x2026004880b1011 0x2aee2ac83310e95))) (q (q (w 0x21da55ec7b10f85 0x14443004abf901e 0x200448188a89583 0x226a561c00909fe) (w 0xce41b3489b902e 0x2b1e47e88e4958b 0x2b2e3368ac990f2 0x200600488031001)) (q (w 0x2443fe8909103d 0x4fc09e8acd8012 0x2b3e0b8816b00d6 0x197a568c905112d) (w 0x5c11b4ad383e2 0x246c43f4ad5801a 0x23a256cc89315af 0x15ac3be4adb9236)))) (q (q (q (w 0x2b7e1da849e95bb 0x191a570c7890f4d 0x243c4864ae38ab2 0x11e4573c89515cb) (w 0x17b42f9851295d3 0x2bb619d836695d7 0xd92577cabf1221 0x8bc33e4af18416)) (q (w 0xacc23b4af38e0a 0x29257ac3c70f86 0x98a57bc1d503ba 0x83c1b24af983e6) (w 0xd9257ec40915f7 0x202c4134aff840a 0x1cc16c480b8122 0x2c062e987c8904f))) (q (q (w 0x41c1c34b038dd6 0x2c1e47f875c960b 0x242a584c5e70f89 0x1f1447f8b0b9236) (w 0x243c4194b0d8eba 0x15842c94b0f90ea 0x2c4e40b887c9623 0x2c562fb85ef0a25)) (q (w 0xcac16c80bd0e99 0x246c4494b178e0a 0x220e48288829633 0x15842cb4b1b923e) (w 0x2c7e1ab801c963b 0x18143e64b2183de 0x6ac06d81269647 0xd441a7801c964b))))) (q (q (q (q (w 0x194c35e86a2964f 0x23a6474868e9653 0x2aa2595c905123d 0x2cb61c083830202) (w 0x221a597c91b1231 0x24144764887902e 0x2c6658c891891db 0x2cc61a881010705)) (q (w 0x2362599c5610b31 0x2b9c23f48d991b6 0x2cde2fa8580966b 0x4a259ccad9072d) (w 0x2cee1d283a90362 0x13fc40f8909114d 0x11043e84b3d8122 0x2d060d78158967f))) (q (q (w 0x214a5a1c65d0ef9 0x464123883111ee 0x91e00280030002 0x14642db86d109fd) (w 0x21144348171057e 0x101c1b18877101e 0x51c14884fe968b 0x22404280070006)) (q (w 0xa525a3c8a71076 0x1e9a0a0c4fd0282 0x1d2a344c75d0d12 0x8a41424b49865e) (w 0x25ec4b08965076a 0x1e0c53e4b4b92d6 0x1a242c5855e969b 0xafc432881911fe)))) (q (q (q (w 0x1c00185190bca 0xe4405780250042 0x16c02e8247071a 0xa1a2c5c085010e) (w 0x1ab45a545e5865e 0x1a2c3e746898f4e 0x23fe197874490cb 0xafc37a823d0d11)) (q (w 0x204444a886b08ea 0x5c44218847101a 0x8c01080590b16 0xe3c05780ad004a) (w 0x16c02e82470722 0xf141fa8085010e 0x2d140a08147168e 0x229c45a88530492))) (q (q (w 0x1ffc402883b10be 0xc000882d1062 0x8c0108007000a 0x2bc0568089004a) (w 0x16c02e8247071a 0x17921e2c085010e 0x162e4b283b50d96 0xafa344c96b12c2)) (q (w 0x219c37ac1710a32 0x21a437a48b59086 0xd8c43b880f108a 0x203444a84750d12) (w 0x23dc43046f5916a 0xfd40a38295107e 0xc27a84f70dea 0x8c0108059000a)))))) (q (q (q (q (q (w 0x16c0438085004a 0x1bd605780ad00ba 0x218650989370039 0x21a45a5c90511c5) (w 0x16c02c8688969f 0x382344c05d047a 0x179c37c4b518aca 0x2d4e35687a68df3)) (q (w 0x2925aac5530c95 0x15f25abc94714b6 0x13742764b598eee 0x25cc4b084c70d92) (w 0x25d44bd896f124e 0x2d6e34385890df2 0x2d7632786af0cdd 0xafc12486d116b6))) (q (q (w 0x2394478884f02e2 0x1fec3ff884510d2 0x2294453880f1022 0xd8c5a2887710f2) (w 0x16400380050d12 0x9401180270042 0x1bd405780ad0112 0x400183c50236)) (q (w 0x174123838f071a 0x8f4042808700b6 0x2d162a984ee8d13 0x131c36482290d09) (w 0x25ec4b089650f06 0x1be637586f912ea 0x1be2520ca410039 0x1fec12488f11572)))) (q (q (q (w 0x13fc3ff88a5109e 0xd8c2db86d1168e 0x219c43a8171057e 0x11d444a880d1086) (w 0x8400380050d12 0x2b404480250046 0x437a8391015e 0x174123838f071a)) (q (w 0x8f4042808700b6 0x217c0a08b468d13 0x2cb20a0c087000a 0x25a43c183b5069a) (w 0x25ac4b7892712ca 0xfd44df859f12ea 0xf9420684070802 0x41e2811b0d12))) (q (q (w 0x21402d805d0006 0x1a261928282878b 0x258c4bd86c9044a 0xf1402d823d00b2) (w 0x1bd602d805d12c2 0x217a37cc6130ba1 0x2d6e4168b479212 0x22525afc3fd08e9)) (q (w 0x2d7c1b18b61956a 0x1b241414b5f87fa 0x213a5b2c22516c7 0x19441248293168e) (w 0x194600280010c9e 0x2d1e3ff882d0235 0x1ffc42786af0491 0x19c4368829310be))))) (q (q (q (q (w 0xcbc4e44b678cde 0x23945b34b69864a 0x2d9e1b488791022 0xc8411083b504fd) (w 0x2dac5b3896496d7 0x9c02c80050002 0x194411e80250046 0x16c4b1808700ba)) (q (w 0x88436586888ca3 0x25ac5af868992ca 0x8c02c89630ca2 0x8f405780ad004a) (w 0x16c123838d071e 0x1741e286f5010a 0x1d9407043c5810e 0xf144b046518706))) (q (q (w 0x21a21e2c05b00ba 0x4045a846f5920a 0x162e2c5896a96cf 0xd8c15d86f510ed) (w 0x243c43346f5880e 0x100423a82bb112a 0x259223ac6f50b16 0x162e4b1896b16d6)) (q (w 0x1bd641689091075 0x2db608d8b6b828e 0x25f25b7c4db0d4d 0x1ab4361866f0c9e) (w 0x102c2f387c696e3 0x19c44bf875516e7 0x154c3fa874d0dd6 0x46a5bac5a712f2)))) (q (q (q (w 0x214c40288310b46 0x43d386af0492 0x91c1c880050006 0x214043805b00ba) (w 0x18443eb898090a7 0x2bac3aa86410c0a 0x1bac36b85130ce2 0x13c43a6870d0982)) (q (w 0x25e42a987f50e96 0x94013805910a6 0x1741238391071e 0x25cc4b78085010e) (w 0x2dc45ba897500b6 0x204448c891111ca 0x21dc43c8819101e 0x2d944bd836910e6))) (q (q (w 0x162c4b1896b0642 0xe3c1c683c508ea 0x8f40428087048e 0x16c02e80ad015e) (w 0x840138023004a 0x1e6c2cb439180b2 0x2d7c34489628b17 0x8402c84750722)) (q (w 0x2bc05680250046 0x91c1c6838f047a 0x214043805b00ba 0x23f44234247878a) (w 0x1d321c6c17110d6 0xca41c8c5530fea 0x17840b843c58e0a 0x15ec32544758816))))))) (q (q (q (q (q (q (w 0x1a262a987f509e2 0x13bc276851d09a9 0x214e2b185808faf 0x17402d824712c1) (w 0x2d7e1a78380848f 0x1bcc2f3838d057d 0xf0c1ca438d881a 0xcbc1444b658682)) (q (w 0xafc5a7867296eb 0xfd45114b4f8de6 0x11341ee4b77881a 0x2dee10b838096f3) (w 0xa2414381eb0475 0x51c3cb8b6496fb 0x20b441f81190236 0x50445587ff100a))) (q (q (w 0x16dc28c86d109fe 0x21a40b882bf0576 0x2064407887f108a 0x101c1b6887310ee) (w 0x8400380030002 0x22404280250046 0x91c05780ad00b6 0x2dfe48788e096cb)) (q (w 0x21aa5c0c31b0149 0x2e164898b8391fa 0x15d2424c8171091 0x22f41b58b878eb6) (w 0x5c4422880f10ee 0x14f42774b898bba 0x204443c4b8b8a76 0xc6c1288286971b)))) (q (q (q (w 0x2e4622783a2971f 0x2e4e17881a70149 0x113c1d5c76f0755 0x2925c8c2511722) (w 0x1bd408d444b8896 0x16f42ad8b6c8deb 0x2e242ee857507e2 0x9c01080030002)) (q (w 0x16c04280250046 0x14bc03f45dd815a 0xe525b6c2cf05a2 0x2e563c68b898672) (w 0x1abc1b48ac90cdd 0x13b25cbc3390c9e 0x2e6600e84b3096a 0x2e6e229879d0fc9))) (q (q (w 0xa0a5cec33906d1 0x2e7e10a83150496 0x2e863bf84c70d01 0x2e8e19082210511) (w 0xe344bf4ba592c6 0x2dd21c6c22912f6 0x2d421c6c38d076a 0x244a5d3caa906fa)) (q (w 0x2e143e148fd91fa 0x2e9c5ba4b85857e 0xe344ba8783165a 0x2e941da892712de) (w 0x2c9c3658ba5876a 0x25ac493896f12ca 0x2ea45b289629753 0x2b405781110276))))) (q (q (q (q (w 0x84011802500b6 0x25da5b2c01f00b2 0x2eb62b48bab8b3e 0x94c4b38b9712f9) (w 0xcec0a34b8f971e 0x5c41b5883b0b6e 0x20b442288790ffe 0x239408c880f1022)) (q (w 0x98c5ae838b11c6 0x84001800112fa 0x2140128023004e 0x2e5e02d8927015a) (w 0x2ebe4bc847512fd 0x7545d74bb18fea 0x10a45d884a5175f 0x203c43f8845072a))) (q (q (w 0x2e7443988771032 0xf725d9c78d0672 0x2ede1d38bb58ed2 0xf941f889691642) (w 0x259c12a8451172e 0x25ec5c780a51766 0xa1c14481eb044a 0x2ea44b9892712de)) (q (w 0x2bc088813b048e 0x8c01280a7015a 0x7c02c8021004e 0x16c4b58b650642) (w 0x17741e289789643 0x2e7443d88151182 0x2bc088813b1752 0x840118025015a)))) (q (q (q (w 0x2c841d98967003e 0x16402d896b16ca 0x2e5e38286848bbb 0x17744ba877f098e) (w 0x128a2eec05b16ca 0x26025d7cbb1175e 0x11d422089790c32 0x124c4bf8969036e)) (q (w 0x2945d784290822 0x2d744be825308eb 0x249c14185dd12f6 0x21145b2832112e6) (w 0x20444728877101e 0x21fc1ca842910f2 0xce45ce88731032 0x2bc088813b1752))) (q (q (w 0x8c01280a7015a 0x7c02c8021004e 0xecc4b3878d048e 0x177602d896b1642) (w 0x1c743a282c70601 0x2d744be84751762 0x1774112827112f6 0x211447283950852)) (q (w 0x2064407881110fe 0x2e74439887710f2 0xecc4b3878d0672 0x2ea44b989271642) (w 0x2bc088813b048e 0x8c01280a7015a 0x7c02c8021004e 0x16c4b58b650642)))))) (q (q (q (q (q (w 0x1ec43e242478d96 0x17763c68ab888eb 0x504590c5a3168d 0x203443388b50576) (w 0x2925a3c47f112a 0x167c08d4b65863a 0xaec0a08909105a 0x22544068867116a)) (q (w 0x84001800108fe 0x16c04280250046 0x50620080af015a 0x840018001168d) (w 0x16c04280250046 0x22d620080af015a 0x2d1e3d586f30f85 0x2ea6406889508fd))) (q (q (w 0x2ebe11083250511 0x130c57c807f05a5 0x13c427782fd0d3a 0x2ec638285530e8e) (w 0x2ece26d879f0b31 0x1fbc17e869d0e4d 0x141c293874d0e8e 0x1f5c2a984f109aa)) (q (w 0x2eee3dc83e29773 0x1f925decba70709 0x21d25dfc7990e36 0x2f0e1b68bc19752) (w 0x2f160568023004a 0x2f125e3c71f0149 0x2f1612383fd015e 0x1e2c4be84db12ed)))) (q (q (q (w 0x5044b14bc98f12 0x259402c8baf0283 0x16c1238975178a 0x192c0d481de9797) (w 0x10144bf4bcd8c82 0xa0c5d88bb8979f 0xec40a08221064a 0x29c02c801f1796)) (q (w 0x25cc493896f02ba 0x169c4bc8bc512ca 0x50602d824712ea 0x25ec3578b4f12fd) (w 0x2d3e2a984f1098e 0x2d3c45ac8b512f1 0x93c4be8baf12c6 0xa141c28101003a))) (q (q (w 0x16459683e5174e 0x2bc01280270042 0x2c9c123813b0222 0x1e0c00f892712de) (w 0x16c5e289650282 0x2e9e5e7847e969f 0x1f0c5dcc6eb0e8d 0x25fc4be87ab0d3a)) (q (w 0x25ec3f78b5d1302 0x154c5d884ef179a 0x17844bf469d924e 0x5c42e9869d12f2) (w 0x203442188e1121a 0x11bc0ae8ba7112a 0x4040f9801c8d3b 0x1a741f2838716da))))) (q (q (q (q (w 0x57411083250506 0x249c4b78b270f06 0xafc379897e8d3b 0x131c4bd8ba910ce) (w 0x22d4200855309e2 0x2d3c1d8869d12c6 0x7c5e289650282 0x8c013802100b2)) (q (w 0x2bc05680a7004a 0x506365805b048e 0x26da123c90f1085 0x1e243c589bd09b6) (w 0x22d610d83868d3b 0x25825a7c6530cf5 0x50602e805b0282 0x2ae25d3c78d0f4d))) (q (q (w 0xbdc0524ba98f12 0xd6c1ac801c9763 0xc941128288978b 0xfec1ff89da9797) (w 0x2f4614e82d0979f 0xe9a5e9c3ff12fd 0x7ac1444bd5888e 0x115c0524bd7850e)) (q (w 0x2cbc4854bd988aa 0x16f42db857497b7 0x20b43ff883b028a 0xc000859f0236) (w 0x16c0428023004e 0x1bd40a145bd8282 0x423e842b0b3e 0x22ec40688950006)))) (q (q (q (w 0x2b402d80850b7a 0x20f237ac141015e 0xcec41781431006 0x45ce83690232) (w 0x21401280230006 0x2f0a401c14100b6 0x94011882f97a6 0x20f602d80af015a)) (q (w 0x17d40ed86890309 0x8f42f24bdd8d5a 0x25a415d83c3072a 0xf9420f841312c6) (w 0xce45d386ad17ba 0x1f122f2c13b0f1a 0x50c2df85b707e6 0x20b43ff883b028a))) (q (q (w 0x44bf85e50232 0x9401080590006 0x5044af80af010a 0x206443f883d12d6) (w 0x203c488886910e6 0x23042de897510ee 0x2594401887b102a 0x16dc31745bf80b6)) (q (w 0x2c8441d45e58b76 0xc00085e5028a 0x17942df89788bcb 0x50405880ad010a) (w 0x200c43a880d11ae 0x1a222dfc05b12ca 0x192a344c1db0d5a 0x12540408b218a92)))))))) (q (q (q (q (q (q (q (w 0x1a240c28183083e 0x2e9c4bc81db0bea 0x21402c801f0bca 0x4ec05880ad014e) (w 0x203446b814112be 0x23042de897510ea 0x259c401887b102a 0x20f44b585bf0766)) (q (w 0x2ef22dfc05b12ca 0x2aa22f2cb2d020e 0x1a261c1838101fa 0x11f441d83c10285) (w 0x20b444a87ff08fe 0x1bd445d8119101a 0x21400180010b7a 0x50405780ad00b6))) (q (q (w 0xf063c185e48287 0x2d74142824f12f9 0xe043c0897b16e2 0x25bc5938aa9003a) (w 0x3f4328447d924e 0x25bc4938b2708fa 0xaec1e1847a8bcb 0x10744b4896312d6)) (q (w 0x17941f284170842 0x204444a886911ca 0x22f445f880d101e 0xf044ba85bd1176) (w 0x2c9c05780250042 0x5044af892712de 0x2b4088813b0b7e 0x16c00f8059004e)))) (q (q (q (w 0xf0e3bb85808783 0x8f414585d303f6 0x24341ca83c70f8a 0x2064406887f1112) (w 0x22543d8842b0682 0x11fc4bf89691126 0x741c383e5082e 0x1e0c0838b511552)) (q (w 0x2c9c057814312ea 0xed44b5892712de 0xf041d889670f1a 0x4ec2df814112be) (w 0x16c00f80ad0222 0xafc36882948283 0x5044b041438576 0x21120a0c05d00b6))) (q (q (w 0x59c1b18295957e 0x206448c87d086c7 0x16f622e83a68783 0xa560b3829506d9) (w 0x2ec22dfc3150149 0x17961ee83e1034e 0x112422546518346 0xcec1f883628897)) (q (w 0x1bd618a82ce86c7 0xd4c0a5845b176d 0x20ee14e83e09007 0x29241ec7730b2d) (w 0x1bd60a581770dea 0x144c139807b059d 0x1dc43dd87bd03f6 0xd5458f427387c2))))) (q (q (q (q (w 0x18543cd87e69177 0x27242048a36917f 0x2c7e197849c9553 0x11840524bb18896) (w 0x294c00e4bbd88be 0x2f76114838494a7 0x2f7e547840313a9 0x53c0528b9f0039)) (q (w 0x11641ed4b9f8296 0x2f8e20a83dc97c3 0x225405680af08fd 0x25f2421c843101a) (w 0x25dc4708bb316ba 0x11fc44a859f101a 0x2f963b2878112f6 0x249c4b78b270d12))) (q (q (w 0x2d7426d897c8d13 0x1f5e4b7897b0fae 0x3f400e865715e5 0x25bc5938221070e) (w 0x10ac1e44be7924e 0x258c0a187b10682 0x217c5f287d717ce 0x219c470882d0ffe)) (q (w 0x203408d89771112 0x224c44a859f1032 0x1a241d8847f12ce 0x1400180010ada) (w 0x20bc4b28087010a 0x25fc421816712be 0x2b405781110282 0x840138023004a)))) (q (q (q (w 0x1a2602d801f00b2 0x20343798867057d 0x8a444a896312f6 0x41c1c3847f0442) (w 0x2c9c34489750f06 0x94057882f12ca 0x257c00f892712de 0x504056884302ce)) (q (w 0x16c4bf80230042 0x217e45384fe8d13 0x1ffc14886f70bae 0x20b415d82bf0f8a) (w 0x203408d8867121a 0x423f88950b3e 0x9401080070006 0x2b402d8089010a))) (q (q (w 0x105c4b487b1015e 0x1a24210896312fe 0x2594421816712be 0x2b40578141105e) (w 0x16c0108023004a 0x1a14263897490cf 0x25ec11488670f02 0x1ec45c286eb0de6)) (q (w 0x105c210896912c6 0x257c41789650d12 0x5044bf884302ce 0x8c01280ad015e) (w 0x1a26365805b0042 0x382421c6570cf9 0xf8414e801d01fa 0x219e59387610eca)))))) (q (q (q (q (q (w 0x3f400e829d04e5 0x2c9c43383870702 0x1d8c1c342738442 0xa7412586f503f6) (w 0x53c0a5801d014a 0x258c4b4822104e6 0x101420183ed12be 0x2c9c34483e512fe)) (q (w 0x8c00f882f12ca 0x2bc05680a7004a 0x25cc493896f0222 0x136c2ce427380b6) (w 0x11440da82630d13 0x167c0e88977093a 0x2f5c1438b8f014a 0x98a37ac973124e))) (q (q (w 0x25dc37a87a30f3e 0x25ec5c7859f175a 0x2f5c1438225003a 0x249c4b783210512) (w 0x20be1978b7c8deb 0x292433c7a3074d 0x3fc5c780e10292 0x89400e897b0aca)) (q (w 0xc841448bd7050e 0x23864b9892712de 0x258a14ac40b0529 0x1e0c1108975071a) (w 0x2e9406b838306fe 0x2dc44bd438d876a 0x2c9c23e838d0d92 0xe361da892712de)))) (q (q (q (w 0x25d423ec7831659 0x203c42281690bce 0x2c9c1da838d11c6 0x249c4b7829512ca) (w 0xf242148b1e82d3 0xdac43988191112 0x25a214ac33b0f62 0x25e40ed82951762)) (q (w 0x257c4b989270b4e 0x3fc2c2438d82d2 0x74471c5d30aca 0xc6c4888bd70f8a) (w 0x74443b80a5101e 0xcec3d8829506d6 0xa564b9892712de 0xa2c33d877107b5))) (q (q (w 0xaee15f82bb0dd6 0x259c5c888030149 0x21a44078877173a 0xa544b4844b0576) (w 0x258c417877f098e 0x249c1c6897511c2 0x25940b4895f12e6 0x238437a8974852b)) (q (w 0x257c14a840912c6 0x15d214ac96502d2 0x1bdc27f855d0bae 0xf144b182bf0dde) (w 0x20b43eb87ff114e 0x167c4bc811b12ee 0xc000856d0b4e 0x25ac0448085000e))))) (q (q (q (q (w 0x94057827312fe 0x16401080270046 0x2aba003c05b003e 0x1d2c3f287450a42) (w 0x25f438d87990fe2 0xaee4b9896f16ba 0x1dfc2638225172d 0x260415d897b071b)) (q (w 0x1ec41e484290882 0x3fc07042bb8642 0xf643b9829d003a 0x25a42258b9f07ba) (w 0x25cc493896f0576 0x5442fc85128abb 0x7407f80e10b0a 0x19ec3bb86570caa))) (q (q (w 0x1bcc4bd877f098e 0x15744b182bf0dd6 0x249c4b7800712ea 0x25fc0b4895f12e6) (w 0x444139814112d6 0x9405380ad015e 0x16401080270046 0x25e20a8c05b003e)) (q (w 0x18142e985f70c5e 0x1ec0e881b7030e 0x1ef414c8513014a 0x2e7c1ee83d90f76) (w 0xfcc4b189690896 0x239446081510812 0x205444488d710d2 0x2064406880f1022)))) (q (q (q (w 0x21d443b887910f6 0x259c19c8b9d10e6 0x249c4b782950766 0x25fc0b4895f12e6) (w 0x4440a0827312d6 0x29c05680af0162 0x840138023004a 0x16c4b2801f00b2)) (q (w 0x546263867a8163 0xafc37586f312f6 0x1c4ba82bb12c6 0x222443488e51182) (w 0x20644078811102a 0x21cc43b887910f6 0x25a44b383f3173a 0x1d9c3bc8bc51176))) (q (q (w 0x5044b280b1066e 0x1b2c4b5892712de 0x84011827312fe 0x9402d80af003e) (w 0xed45d140b1804e 0x127417d8286852b 0x154c32442bb8636 0x167c4bb86170fea)) (q (w 0x25e40ed82bb014a 0xed44b989270b4e 0xed423e89750d96 0x5a44af80b1164e) (w 0x25ac493896f0282 0x2b4088827312fe 0x1640108023014e 0x9402d80af003e))))))) (q (q (q (q (q (q (w 0x2d6c08c4027804e 0x21ac4b18b9d0286 0x203c408841110ee 0xd8c422884712d2) (w 0x14001800102ce 0x25ac0a08087010a 0x9405680af04e6 0xf9402d80210046)) (q (w 0x1fd42524001804e 0x131c471400583b6 0x169c4ba87c50efe 0x2f5c00e800512f2) (w 0x1b2c493896f105e 0x186c2e84005865e 0x2a942f88563029a 0x1c7c38b80a50a26))) (q (q (w 0x26044bc8aaf12ea 0x11042a9854b000e 0x12544b3874d0e8a 0x1bac19780050766) (w 0x23041e482bf0852 0x2224434891111ca 0x20644078811102a 0x21cc43b887910f6)) (q (w 0x25a419d87b106d6 0x257c20f841312c6 0x25bc0a089650002 0x1b2c4b58973124e) (w 0x8c053827312fe 0x2bc00f80590042 0x9c1f2802500b6 0x25ec1148b748003)))) (q (q (q (w 0x204443582bf0de6 0x258c4af8167108e 0x41da8295083a 0x25fc365802707ca) (w 0x8402c827312d6 0x2b402d80250046 0x2f82000c141015e 0x116c1ee40058532)) (q (w 0x1405280078296 0x8630b80a4803f 0xb52011c7570f89 0x2582013c7c30dd6) (w 0x602e805b0002 0x16e3c98441072d 0xa1a02ec9051179 0x1d2a043c2fd05e6))) (q (q (w 0xd92058c71f063a 0x1cc00f41199592 0x1f420a0c7670ec2 0xf1a0a1c7530eae) (w 0x1d3c3e941698f66 0x173c31142738faa 0x1ddc3534295835e 0x244215dc4db1766)) (q (w 0x2bbc3e14363920a 0x11f63d587c286d7 0x19b224ac9090ff9 0xf9c1b2455d8c9e) (w 0x16b44af46f58676 0x1fec45284fe8fa7 0x31417980a48fab 0x265426d8b108faf))))) (q (q (q (q (w 0x136c2cd47fb8b56 0x1fee3fd895e8fff 0x292401c5570149 0x15f2406c333063e) (w 0x18543fd48158982 0x26743c389a10f0a 0x1e9c3c589970f12 0x1fec3e989988ff7)) (q (w 0x20663b887e48ff7 0x20be38d82550d45 0x19ea422c2550d4d 0x21a637e88478caa) (w 0x1dfc263857d15d6 0x2b5c485486b8ac2 0x246448d88729177 0x26542d5895e917b))) (q (q (w 0x264c4c7886b1183 0x2664357899b0d5a 0x13a4263899490d7 0x21ac4cb84dd0b3e) (w 0x2674357899b0aa6 0x1ab44c9898f1256 0x2bbc23e486b9332 0x2386585888891af)) (q (w 0x257a471c43708ed 0x18c4274490d8b4a 0x2c443bf84c70afa 0x159c2c9499b8ac2) (w 0x13044604ac98c1e 0x1c5432c86a09183 0x13a456488c10a26 0x265c26d879f0aa6)))) (q (q (q (w 0x264c4c7886b121a 0x1f4c435c9990d5a 0x7745e347d38ff6 0x18643f547fb83aa) (w 0x1e643a5880d08ae 0x5c15548c18e36 0x10940db83e30256 0x17243b7879d076a)) (q (w 0x191c3f384a50946 0x4ae30881d508ae 0x1dfc11584d30d01 0x131c35d8680921b) (w 0x241c4154aeb8ca6 0x3ee00480fb0ff2 0x6a4415c0c50149 0x103c1a683809617))) (q (q (w 0x2c9e2e48158963f 0x1b742894b2d81ae 0x10241b24b5b8a56 0xd4c22383dc96bb) (w 0x2dd6078836c96e3 0x1ac45c2c24104d5 0x19b43aa87c2971f 0x1f445ed87c49723)) (q (w 0xdfc3b38388972f 0xc9c23684a486ff 0x9041ca4389812e 0x1aec3534b9d8f2a) (w 0x2e7e329879f09b6 0x2e8e1f7833b15fd 0x2e963e387550cd9 0x203c408891111ca)))))) (q (q (q (q (q (w 0x20d2407c87710f2 0x132c3404ad195a2 0xbd40f982ae975b 0x1dcc3b088149763) (w 0x2f8603d82d8978f 0x232c27f88051155 0x22ae1f48476900b 0x1d32465c24d0749)) (q (w 0x1af433e4be58d96 0x2fa6364867c97cf 0x2a6a5f5c7710ec2 0x2dfc42c4bed8f12) (w 0x2fc60e0847897df 0x283a454c8a909fd 0xfac5f84bf38f1a 0x2fde09183a897eb))) (q (q (w 0xe1a5fcc6b90cf9 0x9541d24bfb845e 0x2ffe2a5874c97fb 0x15f2408c81110b5) (w 0x1dcc3b0864b0a3a 0x300e06b815a9803 0x1292602c1070705 0x207c0484c078852)) (q (w 0x302644a8478903f 0x20d240bc817106d 0x106c1c04835920a 0x239647e88e4906f) (w 0x23f619383170149 0x45e08b8797072d 0x216a3cbc24d1675 0xfcc576485b971a)))) (q (q (q (w 0x4540898acc95db 0x2e3619c8b5c9677 0x19b2605c4170701 0x1d643e38c0d91ca) (w 0x1da41d24c0f8eae 0x15fc3b285869823 0xe143bd85828aff 0xfb455e45878f06)) (q (w 0x30563bd83869827 0x11d260bc7830b06 0x1eec5b8447587e6 0x30662fa857e96e3) (w 0x15f260dc5610b01 0xce41cc4c1d8eda 0xcec1f38366983f 0x2e3c5f7866c9843))) (q (q (w 0x1f225f7c64f0d62 0x10541c34c238dd6 0x1b5c3a54c25869a 0xd9c5878138984f) (w 0x30a62d28a88961f 0xdfa457c8af09fd 0x17843e24c2b876a 0x283a617c7b1185b)) (q (w 0x2c3a3caca9b0f2a 0x1df2618c33901d6 0x1a82619c7990cb6 0x2261ac7990e36) (w 0x1f4261bc9070ff2 0x1d8c4224c398f56 0x18c14348458ebe 0x1a8a61ec3311877))))) (q (q (q (q (w 0x1d7c3b182530e3a 0x31060a78184987f 0xb3a621c29d03f5 0xaaa622c215053a) (w 0x1e8c3be4c478dc6 0x194c32a87269893 0x21dc59587cc9897 0x15c432183670c0a)) (q (w 0x18142cb4b2b8ba6 0x1f12627c111189b 0x2921b1c87706c6 0xcbc2524c51926e) (w 0x31563298c3498a7 0xd9a62bc1110b2d 0x14142fe4c5986c6 0x1b1433d45fd8c06))) (q (q (w 0x1c7c36287448c07 0x16ac4bc4c5b814a 0x1a143b1867e98bb 0x1a162d38c5c8cff) (w 0x31762a0853b0e95 0x25aa560c5071581 0x17bc0954c5f8b56 0x1b2c3a6852b0a26)) (q (w 0x1fbc19787e70f36 0x2abc2fb84248257 0x128c0958c618f72 0x1c7c38b8af7014a) (w 0x1fa2095c32f0fde 0x4ac3f4c7eb0ed2 0x2d6c180412b8fde 0x1c7c058874904f2)))) (q (q (q (w 0x170c30c84a5014a 0xcbc3f7812b0c6a 0x9e630a8baa8257 0xd7c09581dd0c91) (w 0x249c4b787ef0562 0x2bdc324412b92e6 0x9e409584550fd7 0x154c3f7892712e6)) (q (w 0x4ae34285ab18be 0x2925adcbd90fcd 0x2e025d5c46308ca 0x1cc42514b81865a) (w 0x25ec38f867b15ee 0x241448887c70de6 0x14942958ba310ee 0x1ee45578c6112d2))) (q (q (w 0x1f9c3b887610f52 0x1fcc22982790fd2 0x25ac4b0892712e6 0xac42e9835f12de) (w 0x4ac34285ab0812 0x1b143a142798f3a 0x2f6430c87e890ef 0x318e5ec87e898c3)) (q (w 0x319625984b509d1 0x1acc4be85531181 0x1fcc4b0892712e6 0x1dcc3f14c678d5a) (w 0x31ae19c8afe98d3 0x318e2ac863118c5 0x18c430c880d0e91 0x318c4604c6d8fe6))))))))) (q (q (q (q (q (q (q (q (w 0x1aa2631c71b0fe6 0x1d0a637c05500ae 0x140429d850b0e16 0x1e643f98c6f18c6) (w 0x8144dd4c718e36 0x1bcc4074c73841e 0x303c407836498eb 0x194c29e8c3498ef)) (q (w 0x1afc6378c7118c6 0x2e72631c7990e36 0x29ac3f48c6f8852 0x150429f8a011366) (w 0x259c5c2897c98e3 0x12925c2c30312c2 0x259c4be8af718de 0x1c7c4b089270772))) (q (q (w 0x31c42a98b850e96 0x31d44bd4b858fe6 0x21fc42c8b850d8a 0x21cc43a891b121e) (w 0x319c2e9835f06ca 0x4ac13c8c630812 0xac43428c5f0b56 0x21fe102896090eb)) (q (w 0x259a5c2c4131311 0x21fc43a8c638672 0x4ae13c812b0b56 0x2d6a13cc4bb09d1) (w 0x192428f8555155e 0x21d63f9879b0c2a 0x21fe228844f0149 0x13a2557c70d1645)))) (q (q (q (w 0x2d6e2928b238a3e 0x25ea5f6c78717d9 0x164a633c255173e 0x1f3a637c5c50b86) (w 0x26da638c4290e1a 0xc7c199892f0042 0x144a010c53f065e 0x1d2c3a6852b0dae)) (q (w 0x31e630b880c98eb 0x31ee29f8a8512ae 0xdb41b1c7ab06c5 0x21ac26d80f71512) (w 0x1ab42e985f716b6 0x2a0a435c59f0b4e 0x1d0c37e895318f2 0x31ec43585130e2a))) (q (q (w 0x1fd42cf86ad18ea 0x1acc2e1853f0aa6 0x31d401082050d6a 0x192429f85c318ca) (w 0x1ab420487f50aa6 0x9441d240218b3e 0x31e62d3897890d7 0x21c1f180611789)) (q (w 0x127c57b842505f2 0x318c1b34087894a 0x10a407b80870766 0x171c2e487cf12be) (w 0x1d2c63a870d0bde 0x25bc1af86cb065e 0x246c48c8973124e 0x245c44e887d1216))))) (q (q (q (q (w 0x1fd42e987ab0f8a 0x76c4af40878aa6 0x1e9c1b6802101ee 0x31e40438961040a) (w 0x1f1448b889d10fa 0xac42e989810f56 0x1e1c4c040218812 0x135c13c40218042)) (q (w 0x4ac010896a810f 0x216c1b440218b56 0x216c135412b971e 0x109626d859284f3) (w 0x316c20f81d10945 0x17f44a78a9117b2 0x1d3462e83c50aae 0x135e19487050d8a))) (q (q (w 0x1e6c30a883d0fcd 0x29418b84a290b7 0x1c7c3f44bc597b2 0x18d40ee8af717b2) (w 0x1c5c37f874898b7 0x76c1dc84a698c7 0x31744c986cb083e 0x316c43a49938652)) (q (w 0x31e652689531506 0x904327870d11d1 0x26dc54287491236 0x1b2c35f870710e6) (w 0x3dc63a851306ce 0x19244cb85c30816 0x2c5419c8c5b10ea 0x23a6194855318c6)))) (q (q (q (w 0x291263dc5ab124d 0x316c47486490c2a 0x1802474c55318f2 0x14244c98c7d82ba) (w 0x167c50249938a02 0x27f449a8c5b10ea 0x1fd41af856d1326 0x1afc38d874a98ff)) (q (w 0x284c58a898a9903 0x320e22684a29427 0x18545424c858822 0x31e462d86af0c92) (w 0x32042cf8c7b11d2 0x135c4c98c7f0f1a 0x189c2b6835f0652 0x135e3e585530fea))) (q (q (w 0x316c43a859f13a5 0x135c4e58931139e 0x16ac4b144d78fea 0x319426a84f090eb) (w 0x135625984d491d3 0x31e607b80f112bd 0x1d34295856d11d1 0x1faa474c5530d96)) (q (w 0x31d414185c305fa 0x23a400580110446 0x264c365874b078a 0x1fd42a9832906be) (w 0xf7c50943c58ada 0x1fae1f2840b07e6 0x227419c887d06cd 0x1f242d5891712ce)))))) (q (q (q (q (q (w 0x2bdc17f82f90fd6 0x171c2e485c30c92 0x1d2c2e98c6518ea 0x154c3fa874d0dd6) (w 0x25bc58a895e8fd7 0x1443f580f701e2 0x1b2c3a686ff078a 0x1fd44c983290aa6)) (q (w 0x31d21e2c35f0ada 0x104425347eb98ca 0xe2604a81dd0712 0xbfc474c7070e91) (w 0x10442e1846d0c02 0x129c32481b5083e 0x2c5619487f5094a 0x127c495844b1315))) (q (q (w 0x31961f2840b07e6 0x1eac63ac33918b1 0x31ee2d5898112ce 0x2c540ed8c6518f2) (w 0x15b41af83b90712 0xf1419487f50ba6 0x154c26b88751326 0xe262b6835f0fea)) (q (w 0x28121e2cb1b1871 0xf7226bc78b0f1a 0x2a024c9c5c70b92 0x2fca58ac5a70b3e) (w 0x1dd41ec4bf38f0e 0x206461a43d987be 0xe2434243df8e36 0x1fb439280a48713)))) (q (q (q (w 0x208e47b88229033 0x23de28085090c01 0x1f123ffc79f0ffd 0x28942058c658f56) (w 0x31e62e984751426 0x16562ca876d0b35 0x21f43e980f715d9 0x166e23a8917113a)) (q (w 0x31fe29f853b0c91 0x316620580f718b1 0x321e04b809508d9 0x1ea43f9844d117d) (w 0x102c07b8c5918f6 0x167c2d5897712be 0x841c48c5e98f7 0x1c14112867e8713))) (q (q (w 0x2074483884a9913 0x1c6c3a2484b8122 0x311c3f24c8b8fe2 0xf641ee876f06b2) (w 0xc7c3f8880d0296 0x311e3dc844d0826 0x1df2646c6eb0e91 0x311c6414c8f83ea)) (q (w 0x15643a44c478826 0x1c1433f4c838666 0x324e3b086829923 0x325628f852b0e91) (w 0x325e4b0820b12f5 0xf6a64cc7170fc9 0x326e20c87bb0542 0x18f43a34c9d86a6))))) (q (q (q (q (w 0x1fd4253463d8e8a 0xb52650c3b3193f 0x1cc2ac87490dc6 0x284c43f87f50dfe) (w 0x107c0ae8a17126e 0x1c1416846e3888e 0xa2c07881fd192e 0x21f41e38aed06ca)) (q (w 0x245c48d889d1112 0xfcc3d8833b1216 0x328421485d308ea 0x1b8e37181db083e) (w 0x1b8e37187f51555 0x1b8a43eca1718a1 0xe243428c5f0652 0x24de38f87488dc7))) (q (q (w 0x21f2509c59b1449 0x114422784470b36 0x1fd42ac864890fb 0x246461c860503ba) (w 0x21f448587871236 0x114c2238c791426 0x2b042fe85d30852 0xeb243ec56d11ee)) (q (w 0x14c02a895d0f3a 0x284e2d589809233 0x246457b84a30fe6 0x14ac29682d50532) (w 0x10441a989930c02 0x21f42b688f70bfa 0x23de2d589688bfb 0x174c2fe859b8b36)))) (q (q (q (w 0x1f14577836c8bfb 0x257c20580f71557 0x14b416c81fd0b56 0xd4c4c986010a56) (w 0x21f42b685d30822 0x174c2cd85fd0f56 0x171c2e187e68bfb 0x2b063ba87e690fb)) (q (w 0xe9a2fec3290bf9 0x25da628c7a3024a 0x317a63cc59f0b56 0x21d41c486e30bfa) (w 0xf4c16740218042 0x190a1c4c419030e 0x242447945fd8aa6 0x1b8e27f8711114e))) (q (q (w 0xf6a453c7bb07b5 0xc6405248f3853a 0x246c5834ca18656 0x328e0a58ca0960f) (w 0x329630a85530c81 0x1bea1e0c6050781 0x13fc452890711e2 0x1fe4483884c8df7)) (q (w 0x43a3fcc0090426 0x62c0c3803f029e 0xe9a1c4c0730712 0x1d6433648a58246) (w 0x329e38382d491e3 0x22225c9c0c51725 0x1ad43d348899236 0x223e44e888e9953))))))) (q (q (q (q (q (q (w 0x11d409d89170792 0x38c2b881851957 0x1ad45d34cad87e6 0xa7e14f82d0995f) (w 0x112a658c6eb05a1 0xb3a1c4c41f0712 0x1fd42514cb3855e 0x15b41af8389196b)) (q (w 0x1a1462f841f0042 0x32de20f8c9e8713 0x32b43e888bd15d9 0x26044b486050f56) (w 0x32dc24685ab0c8a 0x10a419c878d083e 0x3c1118cb2917b 0x35c0ad810f0a22))) (q (q (w 0x115403981870316 0xd7c45e8bd908ae 0x22087c41f0ada 0x138c35347fd8ffa) (w 0x32b61298300917b 0x107c010810f1969 0x43e1c4868518be 0xd7c08783b9193d)) (q (w 0x43e3428c5f083e 0x43c64fc5ab12cd 0x32ce2d58972821f 0x173c601410f821e) (w 0x1cc57181870316 0x1fd4251845110fe 0x8244004c03883e 0x1a1265bc33f067a)))) (q (q (q (w 0x317c01083891806 0x3212087ccb3021e 0x179c62c43898fe2 0x2424a882c9807) (w 0x208e4118090892b 0x31663cf84db0d41 0x259c2f3833918f5 0x317c2d5868512be)) (q (w 0x1fd43424c7b821e 0x31ec22384a3190b 0x191263dcc5f0822 0x32ee3f98cb98c2a) (w 0x166e3e985e70b35 0x32f622987f30949 0x166a65fc5550149 0x2c92087c10f18f6))) (q (q (w 0x14fc14a459b80a6 0x2c960bc8b2c852b 0x1c9a130c05504c1 0x12d426e47278a82) (w 0x188629f862089bb 0x197a312c53f0c49 0x12e4569465f8972 0x188e29f862295a7)) (q (w 0x98a551cb151545 0x15412e426380aa 0x97e02a825e84bb 0x4b257cc2f515f1) (w 0x14c093412d80a6 0x4a60298128824f 0x2cc2032c05100c9 0x14fc5854b158f06))))) (q (q (q (q (w 0x2bae3bf8aea9617 0x312a3ebc5410fad 0x1b0461f4b2d8a82 0x2bce3c08af29663) (w 0x47208dc04b0235 0x14cc2a2411d8096 0x136602784d88a8b 0x12fa02fc04900bd)) (q (w 0x14dc30544bf8956 0x183629b860c8c17 0x12f2388c5390e21 0x14cc2a344bd8956) (w 0x151e29c87128a67 0x9222afc4af0abd 0x1b1c5e54249809a 0x16e1a0805a8e27))) (q (q (w 0x1572002c3530009 0x1b2c61e4bcb8d5e 0xe261948388987b 0xaea5dbc353176d) (w 0x17cc60042bb8f3e 0x2a862d38aa09803 0x502050c0a10ca1 0x14e437141418832)) (q (w 0x1b8e3fa8c5a8ca3 0x230200fc353003d 0x12c59d48c18fe6 0x1fae62e87ea9677) (w 0x31b21c4c389188d 0xfd45674c3f8a7e 0x264038008959f 0x242018c8130061)))) (q (q (q (w 0x207404848079042 0x24641280909027 0x13fa05bc829016d 0x22e42af44ff915a) (w 0x157e45b855e903b 0x1d722e0c8c70b81 0x246c2e0475d9202 0x208646d88c28b83)) (q (w 0x2da018c8db0061 0x243c44540b791b6 0x1d76482875c904b 0x2172414c89d10d9) (w 0x241c41c485d913a 0x204e48388129073 0x217a3fec9090ff9 0x240c450485f9212))) (q (q (w 0x2146481885090db 0x222afc9030abd 0x234c048400991a6 0x13fe46984fe8123) (w 0x2152420c8911081 0x12e400e48559122 0x12ce259801c8973 0x72281c5030039)) (q (w 0x12a400e44b7896e 0x12d625a801c8953 0x72286c50d0039 0x28ec00e488b9276) (w 0x227651e801c9123 0x72450c9cb0039 0x295c00e48ad935e 0x22e6526801c916f)))))) (q (q (q (q (q (w 0x72461c98f0039 0x291400e48c794a2 0x236e4f2801c91a7 0x72480ca270039) (w 0x25bc00e490393fa 0x76524801c920b 0x144a00cc0190a25 0x6c28940118022)) (q (w 0x144e49f85128037 0x136629a84ad09b1 0x137244ec9431139 0x15457c44dd8a7a) (w 0x12a649e84a8920f 0x222a25ac0570969 0x25044484047808e 0x144e4a185129117))) (q (q (w 0x22b2448c9311141 0x257445b48a1925e 0x22de4a988b8915b 0x231a45cc92b1185) (w 0x252c46948c392ae 0x234e4a38a40918f 0x240246dc93311b5 0x24d448149019272)) (q (w 0x241649389049207 0x72484c95914a5 0x26c050401d929e 0x7e20c801e8143) (w 0x8e21c4c7f10711 0x1bfc382801b0022 0x84a11cc2d5059e 0x200442688a90de2)))) (q (q (q (w 0xf403f4213986e 0x243e2598584909b 0x246e3b3877b06b2 0x44495c01911a5) (w 0x24c652d829d0542 0x1aa2499c1570a19 0xe5a352c6a50ed6 0x1dec2c249398672)) (q (w 0x1dcc2c1493b8ece 0xd641f0493d8ec2 0x2940a583d8927f 0xd6c5a849418896) (w 0x254e3bf86829287 0x25024b7c76f1769 0xc5e2088317064e 0x1ef40aa85ed0df1))) (q (q (w 0x1ee45bc41558ac6 0x52c22d83d88df3 0x1ef449983dc88b7 0xcf419f8800931f) (w 0xb241638044935f 0x15242f98530808b 0x1dfc54f42c98982 0xd6c1ac850c9397)) (q (w 0x190c30b8ca093cb 0xd4c22e8bba93fb 0x1dfc32a877c944f 0x28f63de85d09477) (w 0x24e41b38ab51101 0x16944bc4a418672 0x2412522caa51502 0x2a42524c01d0b5a))))) (q (q (q (q (w 0x259a526c9810b5a 0x294e5038a518b5a 0x295e48285a5118d 0xf7254fc76107b9) (w 0x17e40a780190f76 0x25ca57cc35b1326 0x32d2531ca630b5a 0x229c00d4b798652)) (q (w 0x1d8c1e148a7853a 0x1c8432c86e88787 0x209e20c8826976b 0x2eee2ac87ef0c95) (w 0x311e3b087730b01 0x312e20c8073059d 0x316e54586b51371 0x31763cc87210d41))) (q (q (w 0x2b32636c7930729 0x6c4954acd851a 0x6c00c88609257 0x22ae18588aa98f7) (w 0x1a8465ac7770b25 0x6c4484cc189b6 0x218c1494cc38032 0x12da004c6d50012)) (q (w 0x15c2b385690036 0x1a82149c5950b2e 0x86c1c048638eee 0x18143224cc5869e) (w 0x24447c8710998f 0x16643ec88629993 0x3c41b347d98b2a 0x225455a8afe90c7)))) (q (q (q (w 0x2c6e58d87ce9997 0x6c00c80111201 0x6400888da9203 0x446614ccd8036) (w 0xc3403482be9987 0x31ee0088c7a999f 0x274a668c1f10ef9 0x164a669ca83040e)) (q (w 0x240a66ac1250c46 0x280400d80110032 0x72c0e0899899af 0x6c406a81288397) (w 0x19b266cc3a50752 0x27a46664cdb840e 0x14cc3ea88b0999b 0x193c358866c8a67))) (q (q (w 0x10e421d88069163 0x335666a859899bb 0x2f0266fcb6108f1 0x11da5e0cc2107ce) (w 0x10c466f4ce196c2 0x28ac4804cdf9842 0x338e2188bf49203 0x19ea495c0111255)) (q (w 0x180a672c4c30d76 0x225423b46038986 0x33a6228880c99cf 0x228258ccb1908f1) (w 0x33ae008801b0032 0x33aa66fc3e719bd 0x12c45834ceb9366 0x14dc3e644af895e)))))))) (q (q (q (q (q (q (q (w 0x6543e84ced8a72 0x125408e4cef8326 0x33c6466860a892b 0x33ce184842d08ed) (w 0x33d60de842f08f1 0x33de25b84b90ef9 0xe1c1bf834b0775 0xd2c1d7838299f3)) (q (w 0x22ae21888aa99f7 0x33f607e81031209 0x218267fc1c708f1 0x340e07e8d018206) (w 0x34161a583af0701 0x191a683c9af1151 0x8f43474d098aa6 0x24ae52d892a8d1f))) (q (q (w 0x29da685c6050fa1 0x2422686c5ad16aa 0x29bc00d80110032 0x344621f83969a1f) (w 0x11e2689c07b0a61 0x16ac53e4d15837a 0x1a0a68cc97f1a2f 0x7244034d1b8cae)) (q (w 0x129c67484a09a3b 0x1e7c3444ce9875e 0x292c4a88b3c8d13 0x194c5fc4d1f94ca) (w 0x34861a8890297f3 0x266407e81030039 0x34960cb83c89a47 0x2a5a402c8050bd5)))) (q (q (q (w 0x11fa693ca8b0fde 0x2cf2694c3110392 0x1f3a695c94d148e 0x1fbc53f4d2d8882) (w 0x1e9c2d6878714ee 0xfcc4f14d2f8b56 0xa5c1684d3187da 0x3bc0ff87fc9a67)) (q (w 0x2bb41b2881f01ca 0x2c4c6798cf51a52 0x33ce1f9833b1136 0x15540928bab1031) (w 0x164c32185950ee6 0x259c4be8bc90c2a 0x1e1c3c687891302 0x1e9c3428c790f0a))) (q (q (w 0x20da2cac973124e 0x25d240cc781045e 0x20de69785958b2a 0xdfc1a8834f1a01) (w 0x9643514bc98702 0x1afc680c7a10cb6 0xc2421c84769a53 0x24a44c68b3c8613)) (q (w 0x1c5c3da87e29253 0xd0408a8d10931b 0x34460c783c8822b 0x34be08180fd11a5) (w 0x20de2d588371a19 0x34362178d1108f1 0x1652688cba712cd 0x8bc5fc4595906e))))) (q (q (q (q (w 0x1d0a41bc7810e0a 0x34de2a98d358e36 0x34e64ce80fd1185 0x2a3469dc4db18a9) (w 0x34fe3f78d3d9502 0x2a026a0c4db1869 0x32e45424d4389b6 0x34ae5308d2a9a8b)) (q (w 0x1d142ac82ef0669 0x194c38d86a30e86 0x1c343e643358f32 0x35263f786849a8f) (w 0x154c44983c10c85 0xf063c388ab0862 0x1ec46a489810fee 0x10a43f44d4b92d6))) (q (q (w 0x352c5aa86849a9b 0x194c57989631a97 0x34642d5897b12fa 0x165435986b50d5a) (w 0x135c69d8a0a9a9f 0x137c3a14d3b8f1a 0x169c5aa89789aa3 0x32166a785ab190a)) (q (w 0x1c0c37e86111255 0x353e3f783351a12 0x29fa685cd0b0bf9 0x27445168d4f0782) (w 0x354e3fa864a8783 0x16b453b85530782 0x29e453d865315e6 0x1ad43568c8512ea)))) (q (q (q (w 0x34643d885950d66 0x6400884b48783 0x1bf429e8d090c22 0xcd461a8d010e06) (w 0x34f46a286530e36 0xcd6356878b1a76 0xdc25984c30031 0x13bc56484e90e2a)) (q (w 0x2e7c26d82590d42 0x29cc54486530aa6 0x1e2c5f68bf312ba 0x2d52642c7850f0e) (w 0x1d9433d4d098fea 0x1c1469b8d449a77 0x1ab469f8d3d066a 0x321454843358f16))) (q (q (w 0xcd63568787066a 0x1f1269acd491a69 0x1c3448e8b2b15ca 0x27f430287471872) (w 0x26042188c790bfa 0xcd44b187051a6a 0x249c3d8896b1a96 0x154c1f9833b12e6)) (q (w 0x1ad44bd85a712f2 0x354c35686b312fa 0x25942d389790aa6 0x1c143a143358b56) (w 0x1fbc38d88c11a9e 0x17f62a9894714b6 0x33cc21889231a15 0x28fc4a287b1145a)))))) (q (q (q (q (q (w 0x29fc2d68a7714b2 0x154c2fe8c851aa6 0x29e453d85ad14ee 0xf0419a897513d6) (w 0x1acc35a86ad1a32 0x23dc50c43358b2a 0x201a19ac3350783 0xe1a21ec43f087a)) (q (w 0x2eca21fc42101fa 0x240a2cac1230ad2 0x34e22fec9890206 0x22ba4a3c99d0206) (w 0x1b444fec1451082 0x34c595c3c70792 0x195c5794c858792 0x342e1178c9099e7))) (q (q (w 0x336a69ac2fd04b9 0x106c2534d378de6 0x2bbc1b24d398652 0x244c3e14d3f8f86) (w 0x244e69b86f3158e 0x218468183510705 0x262c5e4822d0436 0x100c20289e1138e)) (q (w 0x1f424c5c3e507fe 0x2f263d584370f26 0x129a391c7230fc9 0x2cd43e44d03883e) (w 0x1d8c3bb8582966b 0x352630a8b109a8b 0x1dfc2638d450d01 0xcac2a888e89a97)))) (q (q (q (w 0xd0c1a287fc91d3 0x355615381fa9a9f 0xd9a6abc7570f9d 0x311a6acc0eb07e2) (w 0x19126adc93d0a4a 0x32fa6aec5ed0c22 0x32fe322864b0c32 0x1aac36181f504b9)) (q (w 0x357e3b787790d42 0x49a6b0c55309e1 0x21b44544d63834a 0xd4c5ea486d89b2) (w 0xd3420a838097ab 0x10dc1cb4d658442 0xcc45b24d678672 0xd6c0a783dc96cb))) (q (q (w 0x23ce1ac88f29ad3 0x14c26b5c21106d1 0x2b9c3e14d6d8a96 0x262e1f6898a9adf) (w 0x35c621a81bf08f1 0x28323aec75d1221 0x12ca6b9c9f90f62 0x1dec2c04d7589a6)) (q (w 0x35e632986a69aef 0x161c1a8834f1ae9 0xec43cb4d75870a 0xfc33f4797869e) (w 0x3c45204d7b89a6 0x75c19684a69afb 0x2bc619c8af09aff 0x22c26c0c1c70c5d))))) (q (q (q (q (w 0xbcc39348b18416 0x1df2179c74d0e86 0x15842be4d838cb2 0x361e06a81269b0b) (w 0x36262cc85930366 0xeb26c5c8fd093d 0x36361aa87a104b2 0xe9a6c7c40308ed)) (q (w 0x10dc5744ac19582 0x174c3e24d9188fa 0xb3c36e82ae9b27 0x88c03c8d9585b2) (w 0xdb465b83669b2f 0x10e421d8b3c996f 0x366e071836c9b33 0x22a2347c70d0d1d))) (q (q (w 0x21fc6c54d9d8dda 0x2b026c5c1d703a2 0xd9a560c1a50352 0x201c3fe89af01ca) (w 0x3bc4d74d9f903e 0x16026d0c36d06ca 0x36960718da38ba6 0x35c421981cd1679)) (q (w 0x1f126d3c47708fe 0x36ae2ea8da98f5e 0x8f43868b1b1711 0x2c6e3c986a70d42) (w 0x10840838c15166d 0x30560838b369713 0x1aa432d82fb04b9 0xf7e38d83df186a)))) (q (q (q (w 0x31ea3ecc4db0fb1 0xd444304dad8982 0x36943e24861869e 0x6cc0934da586ce) (w 0x36c62d988049b5f 0x1ebc59e86f70625 0x21bc3e287c90f5a 0x1bbc3e14db39026)) (q (w 0x22bc1898db58f5a 0x21bc6d985d50bbe 0x10cc21a880b1026 0x36ce19c836490df) (w 0x1fee25287fb0fd1 0xccc406873118c1 0x2bdc31c893698c3 0x1fa23fdc4a50ff6))) (q (q (w 0x2bdc38f87490c72 0x36de35987a6926f 0x6d43f24db98f12 0x36ee38d87990fc6) (w 0x1f8a0a8c77f02a1 0x25a26dec6150fde 0x18542124dbf8b5a 0x1e142b08dbf143a)) (q (w 0x1e1c512878b1436 0x1ae462a4dbf8f4e 0x127c56087d698ab 0x3706229879d0942) (w 0x200e6408dbb1005 0x194c5cf8d3518b1 0x1fd42a9874a9b87 0x371e0e880a49b8b))))))) (q (q (q (q (q (q (w 0x1a8a6e4c32517c1 0xa026e5c7150cb2 0x31626e6c32f076a 0x371a6e7c7150cb2) (w 0x82c3394dc783ae 0x374610188008ce7 0x28826e9c0e706cd 0x19943d34dbf9b7e)) (q (w 0x1e6c2c94dd586ca 0x21444034dd78c2a 0x1e9c3c48dbe9bb3 0x13a45648dac9b7f) (w 0x285c26d8dcf0f3e 0x169450d4dad8aa6 0x28726d6cdad1bb7 0x25a46d68ddd8b5a))) (q (q (w 0x36fc35686af1442 0x352626d8d489b5b 0x1f921e0cdad0781 0x12fa6d6c72508aa) (w 0x2e6a25fcc37113e 0x17a46ce4c378e2e 0x8c40087c30bb2 0x39c0798757067a)) (q (w 0x39e205836d06ca 0x36b26cec5d91b51 0x30345a34da98f32 0x1eb437687c29b5b) (w 0x1e0c2108b049b7f 0xa7e37f829e9bbf 0x44289835d19ed 0x8144d3435d8032)))) (q (q (q (w 0x440854de1938a 0x6c1ae4de38032 0x1e6c093859c86bb 0x12dc25a88c70c2a) (w 0x379628980190036 0x2d7e3c0821f16bd 0x15043cd8c690b39 0x7ea634c53d0a7e)) (q (w 0x343a6f3c2f705f6 0x136c3544de98f7a 0x20aa354c79f0d86 0xeac1d1482b8346) (w 0xd943ab87c68747 0x2f8a1d5cab515ca 0xd5c5fb4be3869a 0x30b63d58c2c97ef))) (q (q (w 0x37ae07b80eb12e9 0x37b614080c10509 0x13526f7c3550969 0x18145cb4df1806e) (w 0x18443db87e69be7 0x37de0d581289beb 0x13a26fcc0630511 0x140429d853d1be2)) (q (w 0x37f636b87269bf7 0x37fe2a0853f0fc5 0x1f92700c6eb0e99 0x381622a8e038e3e) (w 0xa1a703c447093d 0xaaa704c05100aa 0x4042594e0b85ee 0x1272706c5810afa))))) (q (q (q (q (w 0x33ea707c4131b8e 0x100c5a34e11883a 0x2dee1a78b7a9c27 0x385610b82271159) (w 0xa2270bc5270e99 0x1f3a70cc0610456 0x1c3e3c784390e1e 0x136c62c8aaf0b25)) (q (w 0x6ac5b882aa955f 0xc8419680a51282 0xe94128824d1c1e 0xd4c2238413074e) (w 0xa1c031887e96e3 0x37da704ce09074a 0x8044004df781b6 0x4143bb85849c1f))) (q (q (w 0xd544654e1b921a 0xa0401a82869197 0x94423183a49c3b 0x14c02a83a89c3f) (w 0x388e47287c89c43 0x160425d85d30cd6 0x17c40084e258b06 0x134c70d86550bf2)) (q (w 0x89c25b4e1b921a 0x1dec1c24e27842e 0x1882713c5651c4e 0x38a63f287e3036a) (w 0x38ae3dc845d0fc9 0x38b63a68dfd0e95 0x25fc4b283ff12d5 0xea40d883a49c5f)))) (q (q (q (w 0x10640a781889c63 0x196c12786a29c67 0x128418d8dc69c6b 0x35425c4e37893e) (w 0x38e62be85810082 0xd4c12884590749 0x21fc62880a49c77 0x35e271fc7791c7b)) (q (w 0x35fc43f46bd8d7a 0x1b244234d799c6e 0x1b0c7044847898e 0x35fe3bc876b04aa) (w 0x181e304860710d9 0x9543618d7f16dd 0xcb418d8e3e8c13 0x95426d86090d4e))) (q (q (w 0x37da18dc6c30f42 0xd4c1d2432d8f46 0x1e8435e4609888e 0x1d7c33e46bd84aa) (w 0x382c1f0486d8ed6 0x5c0068511131e 0xaaa6bfc15706b6 0x382622483e103da)) (q (w 0x32c298817502b1 0xb1416082c707ba 0x1c40068043006a 0x6c00c88ac80e3) (w 0x17cc00d417594e6 0x2bbc3e442c18bda 0xb1e47287c6858b 0x160a298c0c709dd)))))) (q (q (q (q (w 0x30c03248e5898e 0x38fe15083e09c17 0xf6a720c2270709 0x440ba4e438532) (w 0x15c26e417594e6 0x2136294884c89bb 0x37a2430c34d10c1 0x285c63d4de98f76)) (q (w 0x31ee4e78cc2942f 0x2ed262ec65918b9 0x41c6974bb58f6a 0x34be35f8dce9987) (w 0x2825fbc7a317ed 0x1c0c30140a1812a 0x33963298ce48c07 0x355221fc351087d))) (q (q (w 0x1e6c6de4d5586b2 0x373e3ce8e1e9b7b 0x3862702c7f11c09 0x37ec5c54e198d92) (w 0x211e3bf88469bf7 0x246a6bfc7bd1afd 0x27944c7491b86b6 0x356619d8d58931f)) (q (w 0x370a5c4c7831711 0x1c1c6e44dc38d76 0x2b062328ac09b93 0x386a617c3f9185d) (w 0xd644534e1b8efe 0x25062098940914f 0x24a266ac7a319a9 0x1dfc6ba49299322)))) (q (q (q (w 0x1e5e00b87969323 0x31826bac00f1b2d 0x1e643ec473f8e7e 0xf7e3cc83de8fb3) (w 0x35e225fc4ab097d 0xecc5b84c618766 0x35e63c18e0c96e3 0x181a6cbc7771c71)) (q (w 0xecc18d46078a6e 0x31fe63f8cbe8637 0x24da65fc41f1b15 0x1fd43fd49378fea) (w 0x2abe3cf8aae8ff7 0x1a92238c47110dd 0x1a92437c53d0a82 0x285a6c5c05500ae))) (w 0x38363dc87b50f6e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,12645524643845),(2,9224218816401341014189),(3,75564800543959785789448349),(4,2251510887994791519974630409420804),(8,1053962173398220933),(12,1053962173398220947),(13,1053962173398220963),(14,1008895386771816544),(15,619032286222306828269533659270),(16,995364242830393397),(17,1711436584052031539),(19,7707781168041525466265415607861308),(24,129659803073003585993244677),(34,71636086715060426458071173),(35,89070240825351),(45,1396185707433091094),(46,3449173),(47,1188963496839159812),(50,92368641532036),(56,22838394147670992534588661047346903572227323732101),(67,127557308047429),(72,14942214005766452543494),(80,9224218816401005355167),(88,9445881511201578803369),(91,129660245848911147956273160),(115,63144577091456966753701091441725644806),(125,1703885825068828578298268649308164),(135,435807185773713844138603446325),(138,11437512782895235981337),(139,11437373172956055093273),(140,1607818055877279780),(141,10256777031044749778962),(142,10256777044239291965458),(147,100066162565266),(148,117658348609682),(149,2089338269688743300261433269583892),(150,117659959279767),(160,606652885829453025520542392454),(161,1720444882952634419),(168,1062977070778040533),(170,1013430326977323167),(180,94905362591999278646181930),(186,1144042962843959422),(229,1008892082800304153),(265,11419197076555677939049360733958707010131013451780),(284,36225641566653671964313710445479657612),(291,3416349),(292,10847144907794660253730),(302,819750800968704162),(303,1035923583082487970),(304,1035927981128999074),(305,1035927981531652258),(313,1720444884026638398),(316,11400556238304780271652),(329,609137229680177306967404101764),(330,139653010940059),(335,8670816488142069334179),(349,1044962121572728982),(352,8634089657922559262883),(354,1391681011582730300),(355,13171538285659498971196),(356,1062973221413429388),(377,77380624464303882124443856),(388,11806488200064943906857),(395,510089633756252594936701231238),(397,69823399110544168339185798),(406,135801968222359),(410,8117522257819062239273),(430,41543364945226588714589561438342660276),(433,1391682112235208764),(437,1391681012522385468),(447,846777897163456660),(452,77076621928288521381191814),(454,1044961021926940841),(456,1062977070509334704),(465,855785096552431766),(469,126035128867282860168880164),(480,12483076154),(481,124809335447700),(482,11474446839727413510206),(492,855787295844155546),(495,77380661339775979484528808),(530,1108012516826079442),(542,119686534117683002794442758),(543,9002826354621578190995),(549,7600927858112328761478),(557,6936818045461833441437),(568,4237311745022750506392440503135045280143114246),(570,1711436584052023349),(574,1711437685778645052),(586,1744450650320982405170890815881220),(596,89070240825411),(599,1860053724232704050),(601,887298196832829572),(602,109412279795844),(603,950348591616016516),(604,1022406185653944452),(606,1459221260487196741),(607,25390246427773483714920452),(618,1026937276964839556),(619,14362787959),(620,21878194247),(622,15436792007),(639,14942340130748496445506),(641,923326993851793540),(646,986377388634980484),(647,1058434982672908420),(649,128657491853447),(664,1044943976006819976),(665,32039854998555396720312336),(674,184724396580940),(675,1648386740300103726),(686,13134568226422474448932),(687,14647120165776485146642),(703,120960574849172),(707,7859195782094451409044),(709,1148539965200285846),(714,127008022913171),(717,12215083159),(734,77078097640791172657332374),(735,62266210636771150550663302),(736,124826092304153396034289690),(750,6913040439),(754,5071112489035516588560464538108038),(766,55012803243485373355442204),(769,134155788370125),(771,38387305919409498479976514),(772,9076667381809868628134),(773,12913153249393756520478),(774,12913288357382577635358),(784,1008928926708973726),(785,1144037465621479582),(786,1144036915530088606),(798,8781713156156256133296),(808,33551602663466231138893870),(815,1053968771944571042),(825,107598382910851808959569961),(831,1062977070777794724),(834,1835093),(836,1040453574143393942),(839,108207679151342560238952546),(846,109412682227752),(850,1071984270166769830),(852,1071983719336976550),(862,1040457421293019305),(881,77077323030674559485616262),(890,1387144423317872676),(892,9408708775686597656730),(893,269902968788186869195566759980),(903,14093884496543895527471),(904,1648378493627318318),(905,1031425481348817032),(913,77380661420849021597499567),(915,1144045712696983726),(927,77077618196594137348055174),(942,14056968488198980911154),(970,1144040761404145783),(971,74356833937021490886369414),(1001,1277980),(1002,14352044320389790793794),(1003,1076457628526428294),(1004,9482774999350541738134),(1012,1153061708313116862),(1013,9445777922363506688176),(1020,2028404381750012634529708617285636),(1021,5172598824639396938776754913673350),(1022,14499438098204019703812),(1023,127008492937366),(1024,14647012050793696116740),(1025,633902378359527614988447760518),(1026,2150173130585465956269840052797468),(1027,14610172612439680614406),(1028,15089733908562725355524),(1029,15089787958356128956422),(1030,927847637989965958),(1031,765084727195193116863389728804),(1032,3481897),(1033,14351918195407746891782),(1034,1098999269653364941),(1035,3547417),(1036,8449478081654275063981),(1038,15052948535398095282194),(1039,14462598659850004201478),(1040,3514711),(1041,14794640053176776130566),(1042,3416379),(1043,71333523232275341860118673),(1044,3547437),(1045,7600855791170697257094),(1047,77078097843478997297979561),(1050,3449113),(1051,127008962420909),(1052,3186971),(1053,75564800543957036674867354),(1054,1130538761300140182),(1056,3350811),(1057,9003074085041038721187),(1058,9039949558238112309417),(1059,1062978720045375657),(1060,3547421),(1061,10662569380665836568582),(1062,108312365498509),(1064,3252519),(1065,1098999270056042644),(1066,3350823),(1069,9445881507353757991062),(1070,3547433),(1071,14499618272979467206722),(1072,99517815881786),(1073,11363577188362316300313),(1074,945824577910340330971661320231),(1075,7932955736791659724950),(1076,1099007517265797316),(1077,74355948497810652570968233),(1078,1112518865903722660),(1079,127558852665510),(1082,11543420972),(1083,1153052362330120400),(1086,9445881518899032973502),(1087,7600927858112060326022),(1089,3449143),(1091,3547447),(1092,3383611),(1093,89070240825423),(1095,3547451),(1096,774708206148550700),(1101,3547457),(1102,113810326306948),(1104,756693807639068712),(1106,74356870862036485904154771),(1107,539804124335263322627856769187),(1108,14610298737421724516418),(1109,11806488200064876781609),(1110,1144003375592931454),(1111,15053020595190753755202),(1112,13134568225872584024105),(1114,73751411787513495148585108),(1115,1026909785281298532),(1116,729668911339962396),(1117,3121463),(1118,74357498236005667434709129),(1119,9445881521098324631742),(1120,631419546256490775023692816518),(1121,1035916984536039526),(1123,963859390498111574),(1125,9076653869361651851427),(1129,954852191243370580),(1131,1391682112235339836),(1132,3514721),(1133,810737003167514676),(1136,3121467),(1137,11806488200064943972400),(1138,1099004217455689876),(1140,1153052360249286801),(1142,3449191),(1144,13134568226422339821604),(1145,9224227824150619988131),(1147,12482945082),(1150,7600927850414807957638),(1151,9445804952208547520681),(1152,1053962173263904832),(1153,819744202422255670),(1154,89070240825368),(1155,126456052408487),(1156,89070240825468),(1158,8560320698775009304709),(1159,4949452701291341407418559786696836),(1161,309521885896220999688657412137),(1164,855784546460819582),(1165,66498779234051551420006532),(1172,386269332112014665571836854288),(1173,1053962173800874068),(1176,65894279507321682803384404),(1177,8080516166485946712196),(1179,5172598824639396938776754376679558),(1180,11437512784544503603222),(1181,990909029164671124),(1182,138003005079700),(1183,9224218816400468500634),(1184,510089633756239082487679156358),(1185,7859155233203050152083),(1187,8486317514509389709340),(1193,8707894651364685938852),(1207,1112493574183149722),(1221,9002848878664410996797),(1222,1153061708850094302),(1223,66195699233428502100361348),(1224,69218862314674768766468230),(1225,8154447273364238590130),(1229,74357498226997919632498886),(1239,14647012061241271173124),(1253,125908847075538),(1266,986391134744920196),(1278,2150158270771006118226433197432850),(1289,17046683733),(1291,1053962173263855674),(1299,1148520721598988442),(1309,75566940582470409327886514),(1310,8191345281055680061594),(1312,35665599345142918407176212),(1314,1835222),(1316,123156175143044),(1318,17047486590),(1320,12214607926),(1321,15033876534),(1323,117658617004164),(1329,1835215),(1359,9039760383413524512922),(1360,9003042553245571104865),(1361,15034138836),(1362,1753185),(1363,8523224525002375504008),(1364,864785690750591029),(1365,37783433282875301464145940),(1366,8301962670360853979270),(1367,7748454942596971497850931870908534),(1368,584365431650461100515561529484),(1369,193133457167108237248782532614),(1370,3416373),(1371,2023528),(1372,7919689829),(1373,9445804950009054306449),(1374,1711436585125773371),(1375,3449141),(1376,77380661402800534737658015),(1377,2150158270771006118228631549427716),(1378,1387141674270367764),(1379,3481957),(1380,1108009218089869510),(1381,11400574283493642354724),(1382,106179065807071620372715647736749119029252),(1383,25942680003081725013854013281011702741382419578886),(1384,2629913),(1385,1053968771944571045),(1386,1026915284316102803),(1387,3383607),(1388,2629943),(1389,3383655),(1390,75566940623001157109170323),(1391,77378373754336014509670569),(1392,852071),(1393,9445746397716004733073),(1394,3416445),(1395,3121473),(1396,1715907196317302816),(1397,127008962683044),(1398,1387177408666705940),(1399,3121461),(1400,11363649245956488470569),(1401,1044961022799421613),(1402,517282373208643998530327267998798855946285),(1403,8301962680807086891142),(1404,547233880264946906173145325715),(1405,11363649245956354228269),(1406,11363757354887399489581),(1407,11363464594523139973161),(1408,1711489362825150524),(1409,1711498165360762940),(1410,73752334156244027620753565),(1411,15237560108916392214578),(1412,14020088513048594579485),(1413,1004400035360940166),(1414,309521886412716319656584380466),(1415,148568824826174063128862687240),(1416,1108007568553976006),(1417,3547445),(1418,959370087072440467),(1419,77379812776014148785176721),(1420,1724914395572043808),(1421,40878466961410820043467013833714229301),(1422,1108007568553975958),(1423,9002880405515030405284),(1424,1153045214430601376),(1425,1044956623343763652),(1426,121506639339669),(1427,995382389537726610),(1428,9076870067985375895718),(1429,234973840395912376422046390803157348393671558875545618),(1430,1144045712361414830),(1431,3383679),(1432,134705677983913),(1433,1108003720128938134),(1434,37782916774043986845630496),(1435,9003024534998502056084),(1436,11843341154166113714198),(1437,1582191373794443236556237485244420),(1438,2150158270771006118235229424582662),(1439,115457101795695840444506167),(1440,1004422574141300882),(1441,75566940623006104307515555),(1442,127558449938568),(1443,14020097521898190503981),(1444,9445804950007913652393),(1445,3449189),(1446,134702322122836),(1447,9003074085041173471428),(1448,7859114700806403817619),(1449,1908854),(1450,140752589652128),(1451,954858789118541908),(1452,1099003118413848772),(1453,127558181560518),(1454,11363757328498919055396),(1455,1031427681110368419),(1456,2629941),(1457,8449401512213265809544),(1458,927838841360072838),(1459,7859128224799693914259),(1460,97318120980524),(1461,10293688548984243838994),(1462,465518653890705178656339263620),(1463,9076843046387410722982),(1464,609128766129402734851728318598),(1465,114852565098906732856778781),(1466,11363577188362316185625),(1467,102258675392541),(1468,8301904132363603255456),(1469,9002857885867424686243),(1470,4706083584322330994628697533776004),(1471,3416421),(1472,7600927850414539522182),(1473,3481901),(1474,7121294495598011400220),(1475,12544200348022021185556),(1476,8301994199407341633693),(1477,15570952328),(1478,11363757329598632009764),(1479,89464311135655545251635236),(1480,940942028867007175288410308644),(1481,927846538478362758),(1482,1396149973036736550),(1483,314474553411886577410468462652),(1484,8560018913614342701188),(1485,9445881521099196866743),(1486,11437445230550093021225),(1487,127008962699430),(1488,1044961022799683748),(1489,1387141124380270633),(1490,7708197100478522779962659396091940),(1491,852023),(1492,843877),(1493,9408767324130752200838),(1494,9003056068993060470917),(1495,8560118012050081652872),(1496,128655344099495),(1497,127008023134358),(1498,1148547663124029610),(1499,57430913249740898260172950),(1500,1071984268623085677),(1501,1148541614802862225),(1502,9408767324131020636294),(1503,1153061709118496958),(1504,2398342471100536193044),(1505,19647258416743740181053460),(1506,42540468389655872902007994016028819590),(1507,138003474981069),(1508,14093884498192558989367),(1509,1603340847884836900),(1510,77379554481075716596400272),(1511,94562362564661),(1512,71333560175304735051776163),(1513,35738221977624),(1514,9076667381809868628118),(1515,8560118009301034098824),(1516,9408767325230800699526),(1517,3137917),(1518,73752924434039987816964244),(1519,1008900880973963325),(1520,71334187369106840803901597),(1521,9224227823600461521050),(1522,1153051260939010217),(1523,73753182900152593737392292),(1524,9003074083391569993892),(1525,1130533264211386532),(1526,17047535735),(1527,32644797613767974040444964),(1528,11806208975238779346969),(1529,17047142519),(1530,11806208975238712238105),(1531,968375087236694163),(1532,1099008066954502308),(1533,73752924452054386326478996),(1534,74357461157846844609806505),(1535,1153051262549860528),(1536,9445863492955114414240),(1537,4612235504314728464413),(1538,73752334156245677089636509),(1539,9445602261634255159359),(1540,1873533183275270176),(1541,73751374907537796214587549),(1542,14056905430107817787428),(1543,309517654655852345188011106340),(1544,9261121310098747441318),(1545,1711436585125814331),(1546,9003024534998502252701),(1547,7859195784293474664596),(1548,1013427027301343380),(1549,1098999269787607188),(1550,1112523263144796356),(1551,11437512780696078565398),(1552,1387144423317872660),(1553,1711498158918041660),(1554,9002853380617992962196),(1555,9445800448059164459184),(1556,139652339056665),(1557,7121289988698977632404),(1558,14020097521897922068509),(1559,1711436584387567645),(1560,148569429399764337084931948552),(1561,77078245471474781429055651),(1562,1148545463832297670),(1563,9445881521098995540151),(1564,14093884498194169839678),(1565,8560118009301034123409),(1566,101166412513425),(1567,631421359829687645951894233222),(1568,66497856896837421186056339),(1569,68311208692245968312369315),(1570,56826413396899792099238028),(1571,138003474981012),(1572,75566866754954021060403378),(1573,56523776100114064710279313),(1574,1108003719927218271),(1575,1108003719926767639),(1576,7932955736791659724959),(1577,9445602264933326987424),(1578,140203236565190),(1579,1108007568553951255),(1580,1071984270166999255),(1581,1026943871617933408),(1582,1148547113166889158),(1583,12885598272),(1584,633887566915114843949338173574),(1585,9445881512850846253229),(1586,1711437685778513980),(1587,8523364136590353661976),(1588,1153061706769490070),(1589,11363464595622852927529),(1590,11437553316941149913126),(1591,1108007019066613958),(1592,14094388937636923261046),(1593,1026913077574344741),(1594,37783433282875301598502932),(1595,309517654655852345188011122724),(1596,1753173),(1597,1053962173263740972),(1598,995415378645057565),(1599,77380661308244733168189574),(1600,1153061707843240112),(1601,9445804952208077758609),(1602,234973840395912376422046390803157348393671558875545623),(1603,1144019321196298385),(1604,1044961020786090153),(1605,9408902454662783312048),(1606,1153052360450637933),(1607,75566940623001156505100451),(1608,1044961020786090148),(1609,9261328500423503937700),(1610,1153052361323290800),(1611,1026913077574279192),(1612,9445881521099734081726),(1613,8670825501388973645981),(1614,8670825501389309190301),(1615,12214509622),(1616,927838841628508294),(1617,62266579589669222207414406),(1618,1153061707440685271),(1619,7564011843719496286348),(1620,7919673385),(1621,3144083010451462239192467322085426),(1622,71939609518613187676946601),(1623,6778445865),(1624,6936768500368374268013),(1625,1695829),(1626,1108010317802823878),(1627,983017480915942727563469815814),(1628,9445881507354093740192),(1629,9408852908468738728096),(1630,77077322904561674620371104),(1631,5192806948168473227682587933384838),(1632,9076870068535266361559),(1633,815240603533221972),(1634,9002857885867424719011),(1635,1153045214430232671),(1636,274854729019061305799199555590),(1637,11843079940439588315177),(1638,1053962173263806516),(1639,742796666782169733297973993489),(1640,75566940622992358264578211),(1641,8412679162495584509989),(1642,76775054668776904834203831),(1643,1053962173263822902),(1644,74356833941526190629372053),(1645,107598382910851810972770345),(1646,119688341966159519812812806),(1647,4685765761137155244052),(1648,1391648023146627120),(1649,11806488200064876650521),(1650,1099008066954502349),(1651,1873533183275270192),(1652,633887566915114843950143504518),(1653,1053962173263708200),(1654,1720444884832141391),(1655,14093884496544901898271),(1656,14462679751585358856222),(1657,1044961019779457187),(1658,11806208974139200626713),(1659,619044377583409274917980520580),(1660,73751559392992931148497044),(1661,9002880406064719110292),(1662,815240603533221912),(1663,11806353092076257116189),(1664,1071984270166646947),(1665,77378373727307819138678941),(1666,9002880406064719110308),(1667,2150158270771006118239079124484100),(1668,123709823656096),(1669,1044961020786155693),(1670,792376530320781445275872280607),(1671,128657491853436),(1672,12214665240),(1673,71334740861516989100040349),(1674,11806208975238779363353),(1675,14228095001),(1676,1736828),(1677,9003074083389556687011),(1678,980472087565787576298069237766),(1679,564532698138107373520033136656),(1680,6715430092779994251318),(1681,8264956585624875040796),(1682,777463219196383572383053897751),(1683,1157550457016320096),(1684,130857387352227),(1685,554629177676250378731163729936),(1686,115457101795695841518247991),(1687,15772475607),(1688,864790092890742843),(1689,71333560125764589394886819),(1690,1076460377775333538),(1691,107599010100150317097525289),(1692,9445602261634590810272),(1693,8707908163813708030148),(1694,77077581321130277935513686),(1695,37783433354932895502188580),(1696,1148545463832297687),(1697,1040454672580345942),(1698,124808865546388),(1699,14094388902452215595102),(1700,9408947490108898730197),(1701,1044961021926867092),(1702,1153061708313116735),(1703,14499438109751106387972),(1704,9445804952208547569861),(1705,1013430876397641888),(1706,8670987630974753603747),(1707,14093884494345342009395),(1708,1387141124380139545),(1709,138003005153428),(1710,9445881507354026614944),(1711,8781690619463535583406),(1712,127558449922184),(1713,100066363891858),(1714,9002853382267797348521),(1715,93696437024588977114882070),(1716,9224227824150619857043),(1717,11363649242107861958661),(1718,1062970472097415308),(1719,1445724208050831420),(1720,11806353092076122857503),(1721,102266796204086),(1722,465521676315952699018717667461),(1723,1098999269653110932),(1724,66498779337635443300679812),(1725,8707908163812835106949),(1726,292179541232683067103909191702),(1727,8080520683830610387078),(1728,106389051217826614904102941),(1729,75566940623006105717063858),(1730,1098999269787607236),(1731,100066162565269),(1732,9076766473646994014357),(1733,130857454854279),(1734,1040435979809480854),(1735,11806479192865823391789),(1736,38388006945207401595723808),(1737,1711489362825265212),(1738,465521676315952699018382164108),(1739,73752850809210870676250758),(1740,21103644591356310488466182758950109190),(1741,1387190602873348132),(1742,1711436583984922653),(1743,3434420939639543337634424304236807586849013764),(1744,983017480915942727563134312454),(1745,1098995421160833117),(1746,63144577386120550896776992256707436594),(1747,3568263527607189239452275158109090302256349190),(1748,9445881521098727104687),(1749,1711436584387829820),(1750,2576175537318417996189787459264548),(1751,122607761547410),(1752,2150173131190039546541596897460252),(1753,1387141674270367780),(1754,1711436585058664493),(1755,7919689769),(1756,843817),(1757,1153061709118496927),(1758,1148555359906701527),(1759,1711436585059000380),(1760,633902377953528098685929840774),(1761,8523427204578195865762),(1762,1071984269764075696),(1763,7600927848764735201414),(1764,7564011842069960360093),(1765,1108014716520554662),(1766,8560158544446459527332),(1767,9408668240540568248489),(1768,982954919004746136508650536964),(1769,11363464594523139842067),(1770,93091641996845834123518002),(1771,1148541614467727558),(1772,10883930309550351187974),(1773,117660226895897),(1774,123157785034777),(1775,7859128224800969097373),(1776,6715389554328785559589),(1777,70730204155725629590044821),(1778,42373889006630359676255567456345555030),(1779,8338788606713825362083),(1780,138002401026172),(1781,116551789551637),(1782,8560118005452542083217),(1783,896316943174353028),(1784,1026937276964839561),(1785,552159645528287889540593991740),(1786,9445881518899301408958),(1787,14362566807),(1788,8560118009301034107025),(1789,127558651379919),(1790,1144045712898310318),(1791,1153061709118619855),(1792,1153049061915754605),(1793,9445881521099733713071),(1794,1148555360443310255),(1795,77378373745328265700499632),(1796,41543121430028463827984601657904504986),(1797,114910240514180),(1798,140204578537530),(1799,982944340424173133789904551940),(1800,9002880403315805626516),(1801,14020097521898190544941),(1802,9371761233896812986494),(1803,9445777915215808602288),(1804,1031425481550143621),(1805,70126147105814232777859205),(1806,8560118009301034123397),(1808,1107986675685277831),(1809,1607853793696514108),(1810,40545774544665063296724337208698093628),(1811,604179122256514814108337602694),(1812,633902378359595186578265948374),(1813,9445881518900173562039),(1814,77380624446287282980651182),(1815,105565196361752),(1816,9076626847213796245663),(1817,66497819940297229112336524),(1818,9076870068535265927331),(1819,5192806948168694611135518435680390),(1821,9076640358562769789097),(1822,4361228154418754740303500282036358),(1823,75566534542408513138040986),(1824,73751264213560905203613829),(1825,75564874335441879278411949)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2459456,get4 s2459456 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2459456 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x35fa6aac65d1aa9 0x1e745604d7f8026 0x1e5e00a87969583 0x181a6cbc7631b2d) (w 0x1ddc69d44ad895a 0x1eec36e83e28c0f 0x1bfc38a86e89a77 0x54c0c44e1f8542)) (q (w 0x1c1c37f8d0e9c73 0x391e38f87449c8b 0x310a6b3c7931acd 0x310e1ac865b042a) (w 0x343a0e7c84b039d 0x972425c7030dfa 0x1dc432d8b9b1b52 0x39263cc86a50d42))) (q (q (w 0x7fe10481ff1001 0x33dc287850d0f7d 0x7ec17b84688413 0x1f223dfce31074a) (w 0xffc6d04e4b8bbe 0x393621b8a089b43 0x20c408e4e4f952e 0x14a466b4e519046)) (q (w 0x263c2c281890f76 0x15940a78d6915f2 0x86c11689030026 0xd3408383871402) (w 0x294a4c7c4170f06 0x169c5014af98fea 0x1ef40a983dc9ca7 0x395e14c82ce9cab)))) (q (q (q (w 0x24fa72cc6fd0cf9 0x1bf44a9493f8f76 0x39760f882349cb7 0x41c64fcc9f1405) (w 0x39862fa8a529cbf 0x35a41ed82a71205 0x39960ed8a529cc7 0x3262733c6fd108d)) (q (w 0x24447c4c998f6a 0x1f4417687cc9cd3 0x34861a78d209cd7 0x1fa2736c07905b1) (w 0x398464f4e6f8e36 0x39c62d58a029cc3 0xcd43c1893b070d 0x128419789a70772))) (q (q (w 0x52c0d68af90946 0x62c01e803b030a 0x15fc501493b9cc2 0x39d65038e738b4e) (w 0x62c01e8e778fea 0x19145034e799cc2 0x112c0ad85cf1ce6 0x24ec4068e790946)) (q (w 0x2804040800d007a 0x39840c2818b126a 0x123417f87489277 0x39cc73b84a29ce7) (w 0x24d4500880d014a 0x39dc3238e749cf3 0x14a40c28e79035e 0x62c49d85230a5e))))) (q (q (q (q (w 0x39dc2534e759cc2 0x39e649a8a01101a 0x39e40d68e770941 0x61449d85291cea) (w 0x294a49dce610316 0xe404085230c8e 0x12840d681b5030e 0x24ec730880d15f2)) (q (w 0x129a73aca01126a 0x39d673a8e7795f2 0x102410788d706d9 0x397c4ef48d78de6) (w 0xe2450780e311ae 0xf7273cca01126a 0xd6432b81ed1926 0x141c294852f0556))) (q (q (w 0x25040c380390102 0x112c406831f0296 0x250457c84a29283 0x112c5068e791412) (w 0x271473089351402 0x3f41dc49419276 0x324c2fe83b89927 0x41c19a45fd82ba)) (q (w 0xee44d38e611927 0x250457c84a3065e 0xee273cc93b1cea 0x1d3473987270d82) (w 0x141c29785230e92 0xf2409d81870102 0xcec57688731112 0x3984083810513be)))) (q (q (q (w 0x10a449d8af901c6 0x283c3d98e750912 0x280449a8e7917b2 0x25044fc89c507ee) (w 0x1ab45f987a68a0f 0x20429785230e9a 0xf2409d81870072 0xcec57688731112)) (q (w 0x24ec57c80e31cc2 0x1ecc73a84890852 0x24d473c8bd9141e 0x27e44e283f71402) (w 0xcd44d345239282 0x141c29189df076a 0x28344a08e751cc2 0x1ab42ae8a0a8a0f))) (q (q (w 0x148e3a4874d0e36 0x19b43278c811415 0x1c2c36b874b0d5a 0x271433086f30a46) (w 0x176c5014523941a 0x17443238563140e 0x1bf438b87488a5f 0x1f8429787c48abb)) (q (w 0x1edc3e186eb0e92 0x148a297c55d19ae 0x2f42978a09041e 0xf2409d818700ea) (w 0x2afc4448ac71222 0xcec576887310f2 0x128c4fc8d730852 0x24d450087f10712)))))) (q (q (q (q (q (w 0x38c28383331cc2 0xe2650689c50812 0x148e55f8911168d 0x17f4297c2a7127d) (w 0x1d3435c86c70e4e 0x2d8c6f0455d8e92 0x38241f0836d03e6 0x1ef44f28b131206)) (q (w 0x11f466b89171afe 0x28242ae86eb0dfa 0x5dc05c80bd11ae 0x25c49a807500de) (w 0x28344e2840901c6 0xccc2518c87141e 0x1be4ef83890a0e 0x195c10c827703f5))) (q (q (w 0xcc50489030772 0x38c19980cb11ae 0x156452940b993be 0x35c1e983d10172) (w 0x128c643806f030e 0x271428383331cc2 0x28344ef8389141e 0xccc73b8e5f15f2)) (q (w 0x1eec731406f8a0e 0x1f0a05cc15319ae 0x354c5294389856a 0x3984037818b017a) (w 0x2b1c5e5406f8a0e 0x1cc649818a87a3 0x8bc6ef4507934e 0x1e46548d211412)))) (q (q (q (w 0x2fcc19a81070316 0x12340d68507178a 0x1bc73089351402 0x294a246c3b5134e) (w 0x1576037850796f2 0x15742468c930309 0x123673083b5134e 0x1bc2468af91a71)) (q (w 0xf341458026891b 0x222419481870276 0x9e55f891110e6 0x2fcc5298cc70fa1) (w 0x128c2148bd9141e 0x2cbc013807315f2 0x28040718aed10e6 0xcec6b98329126a))) (q (q (w 0x283424689df07e6 0x9e4fc8e6100de 0xd943e181fd1961 0x222417b8abf1216) (w 0x6b41e480a5111a 0x4ec1f9833b0852 0xca449a8a010a0e 0x283424689df1ae6)) (q (w 0x1bc0c5807313f2 0x9e7308027030a 0x54c38386ff19ad 0x112c03981871562) (w 0xca473089351402 0x240a246c02700de 0x41407f83b9188a 0xa741ec45078316))))) (q (q (q (q (w 0x1e407f81771206 0x61448d80b882ef 0x141c03d807902ee 0x24d41af810f1406) (w 0x277c4c78e528173 0x2de424e8a070172 0xca45068027091a 0x9e730846f00de)) (q (w 0x1dfc2c286c50c0d 0x9e732802680df 0x2e63a585210e89 0xb3a0bbc7b91c09) (w 0x11241ec4297852e 0x1ddc3b28be8891b 0x1ef44f2883a8a0f 0x26ba2aec41902a6))) (q (q (w 0xd341c140f381e6 0x2b9401183668bb7 0x110463645fd956a 0x62405d80809077) (w 0x2d845784081830a 0x4142c148d788ee 0x17e42be49038992 0x1c2400d491b8982)) (q (w 0x250610d8dde9277 0x8e616a87070471 0x24fc6f381ad0149 0x312c03d801b0cba) (w 0x10641ac8215188a 0xa7400a800f0aba 0xbfc16686e8931f 0x6b400f846b1bce)))) (q (q (q (w 0x2ef432e893f0f76 0x1ec039801b0896 0x3c2ae841906b2 0x45a558c29d002a) (w 0xffc46b4af18672 0x26e44f78a071462 0x24ea46bca8f1516 0x17e400d493b8e02)) (q (w 0x157420c8187127e 0x2be614e8015001e 0x32844c7c98f0471 0x2ac400a800f0aba) (w 0x10641ed83e1035a 0x2a625b1c359053a 0x26fc5068a9517de 0x11dc1d5889496f3))) (q (q (w 0x2fbc4f943ab87fe 0xeac4f889df134a 0x24ec16b43ab96f2 0x17d43214b79843a) (w 0x25045c9898e978b 0x157414e8ab106b2 0x263e20c8015001e 0x263c57c83d516c5)) (q (w 0x263e1ac89411562 0x16fa57ccca91525 0x16fe00a8c450646 0x16fc1ac89410471) (w 0x1ec14e83d90296 0x3c2ae898f114e 0x52c6508419002a 0x5420c898f07b2))))))) (q (q (q (q (q (q (w 0x93c621498f853a 0x1ec55888a697d3 0x54007855d0832 0x2ac665183d8914f) (w 0x310e54a8caf1419 0x310a625c7870f4d 0x8544df8ca108b6 0x229c5bc82d705aa)) (q (w 0x54007855d053a 0x3c2ae8e450832 0x313c3e84c43802a 0x321e0608064989f) (w 0x8e2649c52b030d 0x2fa445382cf0436 0x3c2ae829d062e 0x29e2651c419002a))) (q (q (w 0x3632658c9b50d6a 0x8e2663c0170252 0x7ec10d8be9114e 0xa741ac865b04b2) (w 0x106400a800f0aba 0xa7422d80151942 0x33841b64d218832 0x845164ce187fe)) (q (w 0x61c0718ce11aa7 0x10a45c981fd0302 0x52c38383d905ae 0x1eec1818ca10036) (w 0x157420c8b630472 0x229c14e8015001e 0x2fa41af8c43131e 0x24445c8498f9946)))) (q (q (q (w 0x328e43c8abf158e 0xe4e1cd87530725 0x3c2ae86ff0035 0x328416a439b802a) (w 0x6c49f814b0736 0x3c2ae829d114e 0x1f421cdc419002a 0x2b6c5978691095a)) (q (w 0x1ac41208b8f10ae 0x339a256c78f0c9e 0x12b242bc3ff0bfa 0x277c4f889f70dda) (w 0x9941d5885713e6 0x27ec19c812a8757 0xeac4f18a33146a 0x174c2fb80e311ae))) (q (q (w 0x1ee41ea81870302 0x7f410d8b630f52 0x157414e88a716f2 0x14546218419001e) (w 0xc0c21482650736 0xb5a095c0151726 0x229c09583ab8e0e 0x4ae1cd8419053a)) (q (w 0x106414e88a7194d 0x4ac55843d58736 0xa7420c801507aa 0xf566508ca68257) (w 0xa7445383d90296 0x12b61cd8419002a 0x2b1228ac29d194d 0xffc23b885796c2))))) (q (q (q (q (w 0x60410d80e3134a 0x3284383814b05ae 0xc0c21489ab134e 0xe6c09585151726) (w 0x1064453829d1886 0x324a095c015095a 0x8542df82d70296 0x12b428a8b930256)) (q (w 0x106400a829d114e 0xc5c653412b8736 0x5414e88a70256 0xf52095c39b0832) (w 0x229c1cd812b08b6 0x4ae20c8015053a 0x277a16bc21b0755 0x229c1cd82d7174e))) (q (q (w 0x263c6908419053a 0x1ad44d243178256 0xc5c16b83ab93e2 0x157414e88a716f2) (w 0xe6c20c8015001e 0x4ae095898f17d2 0x100c6c78ae7168d 0x82c08c88b085af)) (q (w 0xe6e5d48a6a862f 0xf561a281130731 0x116e5d08cb314b5 0x37fa256c6c110dd) (w 0xec41c045158f3a 0xf461e888788abb 0x167c52d84c709d1 0x116a2dfc53d0a76)))) (q (q (q (w 0x14f429d84e90cf2 0x229e3b586798d8e 0x235e36382291b99 0x297c2c9877708b5) (w 0x1b1c29e853f0b7e 0x142c280870b114e 0x116c33a867888b7 0x116e28585010e16)) (q (w 0x140619c843718d9 0x142e53582551401 0x29aa2dfc30f1679 0x1e1c3c48a7318aa) (w 0x116c4d946758a7a 0x19e6067839888b7 0x142e3c4878d0a15 0xffc28088bb08f9))) (q (q (w 0x1fd43f78a2b14e6 0x29aa453c23d14c6 0x229c50082551572 0x299c2848e450dd6) (w 0x26cc285845b0e0a 0x2276080889c8a13 0x37ec3c183850066 0xec41a5824d175e)) (q (w 0x22741c248a78442 0x2e2c6af806104ee 0x1e0c55c8a6b049e 0x14f405185411bf6) (w 0x229c110850b14ce 0x1c1439b850913d2 0x2c4213bc9b308b6 0x142652f8a5b0f46)))))) (q (q (q (q (q (w 0x150429d8b530e95 0x26cc192850b04ee 0x12b41cd427788b6 0x116c13b870514ce) (w 0xffc23e42779366 0x297c2d289728737 0x29ac32986a10f3e 0x19d429e85411b6e)) (q (w 0x1ad4625445b84ee 0x9dc22d8a67095b 0x19d63c587a68a17 0x9741d0859d14be) (w 0x1dc43bb865b0fda 0x29ac61a886f0f32 0x15042858a731752 0x99429e80a30a7e))) (q (q (w 0x9dc22d8a670d6a 0x9de158870a8147 0x31a43b883a10d55 0x280452f87e90a2a) (w 0x1e343c58a7314d6 0x15043c287870f12 0x1cdc5a9853d0a7e 0x1e0c67d40a38146)) (q (w 0x16942d5850888b7 0x3842284c53d0a7e 0x20ea285c1070f06 0x88461545158682) (w 0x21be1118e6c9077 0x202a44ec6ad1895 0x1afc53541cd839a 0x229e35687a70f12)))) (q (q (q (w 0x1aaa49fc60b0f99 0x8bc61246ab996a 0x1fbc3f4498f8f02 0x1504214843714e6) (w 0xff467f453f8a7e 0x27a63b581fa9367 0x2e9a52fc20506d9 0xdc0324a6b8d66)) (q (w 0x2641928b8b09d2 0x150445387470a7a 0x299a04cc0a30a76 0x14fc27482d7098e) (w 0x16ac2848a5b1402 0x2644e7853d0a76 0x1fd43f78a2b14e6 0x229c3a187470606))) (q (q (w 0x29bc2a0853b0146 0x1e0c602409992e6 0x26604c8a628147 0x8cc284c565096d) (w 0x3cc1b6453b843e 0xe9419683a281e7 0x14f63c18b04865b 0x1f2229fc78117f5)) (q (w 0x1e40c445418bd2 0xc8408748a78206 0x273e2038ac492e7 0x11e2500c42b08ed) (w 0x170c6cb4a2b87ce 0x2ecc5888cd500a6 0x296e32d877709b6 0x28aa531c3530751))))) (q (q (q (q (w 0x17c46874a2b8862 0x299e53e899f0bf2 0x13a2537c4c70afd 0x62a539c6bf0aa6) (w 0x1eec70f4ab183b2 0xd8c1b24b058cb2 0x2d8e2e6877c86c7 0x16025bcc4c909d1)) (q (w 0x21125c5c57d0082 0x15fa5c7c6c309b6 0x88c14180370066 0x19c425d857e97f7) (w 0x442898cf6980b 0x310e04c89930032 0x165a554cbcf1551 0x1c2416c4295852a))) (q (q (w 0x1ee41ac8c3298d3 0x2a641ff8a3498db 0x2b2e56583649927 0x329e329870502a1) (w 0x292556c0991559 0x26422540a58132 0x7e04c801e8897 0x23022f2c0990bc9)) (q (w 0x26457b48c18132 0x50604c814095ef 0x3282406c0991019 0x2643714ca18132) (w 0x2f6604c8bd88dc7 0x2eaa5dec0991779 0x2645c94bab8132 0x21fe04c887e9727)))) (q (q (q (w 0xa4a00dc0990035 0x26447e42938132 0x6604c801891fb 0x33a2008c0990021) (w 0x2645b24cb38132 0x32d604c8dc696cb 0x200a39fc0990e7d 0x26449b48038132)) (q (w 0x32fe04c8cbe926f 0x31823fdc0990ff5 0x26470d4c618132 0x339e04c8e3c99c3) (w 0xd725b8c09916e1 0x2646f2435d8132 0x33fe04c8de299d3 0x20aa690c0991c6d))) (q (q (w 0x264160482b8132 0x8e604c82388583 0x2e0249dc0991275 0x26418d4b818132) (w 0x26604c812a8637 0x17d4095c5611395 0x1ddc375867c9abf 0x36366d785929aff)) (q (w 0x1a8a6d7c35b0039 0x7ac12e4dc78e36 0x378e21484789bc3 0xe8a6f2c4290fcd) (w 0x31fa6f3c05300aa 0x37045cd4c7f955a 0x37ee38f80a49b83 0x37fe02980570b31)))))))) (q (q (q (q (q (q (q (w 0x29fa526c7871499 0x13040ba4e098b52 0x2b2426d8d2f14e6 0x1e2c5448bed09b6) (w 0x29fa708c7850f0e 0x1e1c7088e1b8b56 0x34fa70fca4d1c23 0x34fe0a881fd0dd6)) (q (w 0x1d4c35d865315d6 0xd4c3be4e378e9e 0x38da729c7b91c7b 0x2a3c5188a8d07fe) (w 0x350271bc7890b5a 0x1afc61a4d418d7e 0x37fc6cb8c589cbf 0x350c35f8d291666))) (q (q (w 0x1c6c48887c50ba6 0x82c2b08365157e 0x2a345038a8107fe 0x1e142d68a8f1516) (w 0x1e2470f874f0ea6 0x38de71b878d0f16 0x38de71b85ad1461 0x38de71b85ad1371)) (q (w 0x29ec53a84db18a9 0x398e2d58a769cc3 0x1d0a71bce370b5a 0x321a732c71b0d7e) (w 0x321e5758c81006a 0xcc736c0d50215 0x18546af85830b16 0x13a464384dd0ac2)))) (q (q (q (w 0x131c2a986c509e2 0x15c3eb4c878efe 0x1f5e274874d0e86 0x2a1a643cc8714e9) (w 0x1e1453e8a991a92 0xd92739c78b0f12 0x82c35a8ca39946 0x321c7328a830dd6)) (q (w 0x1fbc1af8753150a 0x321e3c4878b0aa6 0x190273ac5531cc9 0xd4c2de4e778be6) (w 0x39ce2d58e728b7b 0x29ea643c3ff190d 0x3ac64087d30bea 0x2c4c23f83670606))) (q (q (w 0x6e43e289171136 0x154c32086490ba6 0x1d4c64386150fde 0xffc2d587890e9e) (w 0x1d3e70f8e371ce6 0x28d45178d491459 0x387c3c285ab0e9e 0x1d3e3c587891c6e)) (q (w 0x2eac67585591ced 0x36f43f487b50f6e 0x15846ff87ef0e36 0x269c3c489bd0f0a) (w 0x1d3c4db86150f1a 0x321e71b8e1f0f16 0x321c70fc5ab1369 0x155c3f5474f8e9e))))) (q (q (q (q (w 0x1afc7244c878666 0x38de3f884db0e36 0x230a724c7211735 0x39ce00c801b0022) (w 0x39de3f8871b1735 0x39e600c801b0965 0x39ee26984cd0a26 0x2a3273ece7709ad)) (q (w 0x4411a4e7f8b5a 0x16b471b8a809d03 0x39fc526878b0e9e 0x2d6c2ff4a4d8f12) (w 0x3a162d68a769d07 0x72743c7871539 0x3a2600c80110036 0x4400c801b118d))) (q (q (w 0x2e6c6fa87211d17 0x1e1426b8a8508a6 0x2e6e3f9878b0f12 0x2d3c09286950759) (w 0x153c290851d014a 0x22fc3b984248a43 0x2a6454384530c2a 0x1e243c5878d141a)) (q (w 0x1d3c3c28e870fe6 0x136c4cd4425949a 0x2fb43c58a890d76 0x1e1c70d87870f0a) (w 0x17cc5904695949a 0x28ec2f9835c8d77 0x2bdc06e8cbb1aba 0x115c2268455024e)))) (q (q (q (w 0x1dfc3f988bf08a6 0x37630a858b1bfe 0x2a121aec5490c81 0x1e243f988bf1cfa) (w 0x158406e499b8f16 0x266c34a40dd9406 0x2924cdc74f149a 0x24d430a8af715c6)) (q (w 0x114c22b845509ae 0x293434a87f31336 0x29d24cdc78d0e9e 0x2c863c58b9b0be6) (w 0x2c8445f845301b9 0xd7c3c2899b0042 0x1a543f9842508de 0x3763c6874f149a))) (q (q (w 0x3a2c3b087710c05 0x1a5406e87b70f6a 0x39ec6c2499b8f16 0x148457b86469643) (w 0x280c49587251232 0x1fcc30a87e914f6 0x1e1c3c285ab1642 0x1d843ba878d0f12)) (q (w 0x266c06e87b70f6a 0x14863a78a4d0d2a 0x39ec5cdccff0b05 0x39ba6aec5f30bea) (w 0x29ec3f98e6f8c2a 0x266c29080211aba 0x29343a7846f06be 0x1dcc3b08789084a)))))) (q (q (q (q (q (w 0x1a5406e87b70f6a 0x280c01086468a43 0x29457b8c010a9e 0x115c22a893519ae) (w 0x1edc29087db08a6 0x1fcc3c680dd0f6a 0x29343a7846f0d2a 0x384452640dd884a)) (q (w 0x153e3da8e488a43 0xd7630a87f306b9 0x2304336873f1919 0x1c6c2a68ac71232) (w 0xda473e88790eea 0x1ad410587510ea6 0x2a1426b854f1d16 0x1fcc3c28df50f12))) (q (q (w 0x76c35d43698f16 0x3a2c1b480eb132e 0x135c5428a830a9e 0x1fcc3c28df50f0e) (w 0x33fa2a7c78b0f12 0x32ec62381db06ba 0xd7c2a788bf0f6a 0xd763f987851bea)) (q (w 0x2a0c53a80f106d1 0xd74737878b0f0e 0x1d3c29087f301ba 0x16ac53d4369949a) (w 0x1e241ae83690d2b 0x1d3c52680dd0a42 0x2bdc5718bd886bb 0x1e3426b89350c2a)))) (q (q (q (w 0x1fcc1ae845308aa 0xd763a78a4d0a42 0xda63c5854f14e9 0x4400c84b51621) (w 0x29ea2a7c5f30582 0x1fa43da854f0e36 0x37d41b48615117e 0x843c487f30f0a)) (q (w 0x1c843f1436988de 0x18542f6854f0f6a 0x114c26b8a0b1406 0x1e243c6802106d2) (w 0x37429087f306ba 0x11bc3c28a4d084a 0x38dc4de40dd8e9e 0x1d3c3c589b70f12))) (q (q (w 0x3763c380dd1382 0x246a1aec3571bdd 0x296c5b743698ac2 0x9543c286c1084b) (w 0x2a2406e8bed17e6 0x2a4470487870f16 0x2ec0f145218f0e 0x1aee0c28189034a)) (q (w 0x1cfe22e83530759 0x1aa23a7c1531d11 0x28ea3edc71b04aa 0x36242c148c18f6a) (w 0x1a9c70e835c9237 0x2a121aec77904aa 0x18224cdc7890f16 0x29361d98b7100aa))))) (q (q (q (q (w 0xdae57e86f306d5 0x296e51683ff14f9 0x1aa25b7c3e71445 0x1f6c5034b718e36) (w 0x3742d68a8d1502 0x1e343c587890a42 0x29f41f98a188a43 0x2dbe5b78a368fb7)) (q (w 0x2dbc69883ff1421 0x117445f4b6f86be 0x5d42f98d969803 0x1a9c56486590cb6) (w 0x257436184db0576 0x37412a85210f0a 0x386c3c3878b1512 0x2c4052495d8f0e))) (q (q (w 0x1fbc2a98dbb1576 0x1e146c586a30ee2 0x1a9255dc71b0d86 0x153a646c6c10e36) (w 0x2aec290454f8bda 0x25764ae80dd04aa 0x14843c28d4909ad 0x39c255dc95d17e6)) (q (w 0x25764ae8abb0f1a 0x190455dc5ed0fd5 0x1fbc365855316ca 0x15846ff8597024a) (w 0x266c30a80dd0f0a 0x1e34505852117da 0x1e2434a895d0f12 0x186c3f340dd92ba)))) (q (q (q (w 0x25765e9896a8a43 0x1d1a5e9c3030e8d 0x282a31bc7450c6e 0x1e563ca878f0f26) (w 0x32ee0528bab18a1 0x39ea67fc2590d4d 0x3243a24d318f6e 0x4467440c98e86)) (q (w 0x35262f88e7a99d3 0x22da5dac2a11769 0x357600880190036 0x1f8a6c5c0191209) (w 0x254a6f7c7b70c36 0x35a2704c4d30462 0x186c3f64e118f72 0x30343e14e1b8f6e))) (q (q (w 0x392630f80a4981b 0x3202290c7b70a41 0x3744c04e6f8aae 0x1ae462c4e718f0e) (w 0x1e2c4bb8e710e36 0x25da73ec0dd0ca6 0x3a1e06e878b1766 0x13240088b231b2d)) (q (w 0x2c444828c350c36 0x136c6978d290d7e 0x48c38d85611bfe 0x2c4c4ae83649647) (w 0x15845918e869d1b 0x1e2c4bb8e710f0a 0x2c8e06e878d12ce 0x1d4e06e87531d19))))))) (q (q (q (q (q (q (w 0x2c8c743c68512e9 0x136c5394b2381ba 0x1d4c473866f0976 0x25ec35a8265192e) (w 0x25dc59187511cfa 0x6a337c0dd0f16 0x25da3a9c7b50f6e 0x362a591c78b01ba)) (q (w 0x62a64bc0110036 0x38dc4bb407580ea 0x994738878b01ba 0x9c4c4466f8cde) (w 0x262672487e6804f 0x19be33780dd12c1 0x9545918b711ce1 0x1e3406e89670cde))) (q (q (w 0x1e2406e897c8cdf 0x42467b40dd8cde 0x1e4453a466f8202 0x10c275479194fe) (w 0x196c67f44eb806a 0x48c14a80e09647 0x321214ac3570ad2 0xff41b64b719a4a)) (q (w 0x96c22c83ac990b 0x1c0524cff8f42 0x2d844554d2599fe 0x1f32455c2050dea) (w 0x270a6c5ce6b0ca2 0x2f3e5e789f50806 0xd9271bc07911a5 0x2c46340f381e6)))) (q (q (q (w 0x39ae0ff80f29c93 0x39c60dd81c5100d 0x287a73ec31119b9 0xc2c23f4e8d8782) (w 0x3a460e2880a9d1f 0x36d474788af0376 0x72749c4051b3a 0xbd412f4e95845a)) (q (w 0x11da12fc3ad07b6 0xf6a74bc3fb0616 0x32a0f9c3ad03e6 0x11fa39ec73d0e76) (w 0x7cc12f4e99861e 0x2b605681ce83e7 0x11dc23c8311039d 0xc4625b890e84bf))) (q (q (w 0x243e10b822711a5 0x11dc0598307039d 0x89c00e4e9b88f2 0xc8c0524e9d842e) (w 0x3a7e10a827f062a 0x7ca750c3fb1d1d 0x1b146a541f386a6 0x3a963bf88e49d47)) (q (w 0x2e82753cba91375 0x10047474ea98d5a 0x3ab66dc89a49d57 0x26d2757cdb91369) (w 0x168c53a4eb19b6e 0x131c36284e89d67 0x193c3588d369d6b 0x11e473e847e9a6f))))) (q (q (q (q (w 0x374a73ec3091ce2 0xff473e8e6b067e 0x39ae6dc89b89ba7 0x374e44d8b131ba5) (w 0x13ba73ec28b03f5 0x1d545654eb78aae 0x298c2344acb8eae 0x15404d809d1bce)) (q (w 0x1b2c75b405580a6 0x1efc1e781fa813b 0x11a612688cb0cae 0x3ea531c20f06d9) (w 0x27e275bc33d067e 0x276a75cc4370862 0x288a75dc9c707da 0xfa675d83e90806))) (q (q (w 0x34d2511c8510491 0x34d635386a103d6 0x11aa75dc30b1b1d 0x332c74b446b834e) (w 0x1341c94ccb87f6 0x2ba46324e978096 0x6fe0df81cc9d7b 0x1aaa0e6c4051d79)) (q (w 0x50c3e786050e1a 0xe4c1cb823d0eae 0x32c43d341438f3e 0x3af617583948d57) (w 0x3afe10f82331185 0x50a760c22d070d 0x2b5c26d87ff0222 0x215c23c4143965e)))) (q (q (q (w 0x2f4610d8bd08fff 0xb7c1718d570729 0x53c71f80189aaf 0xd6c56e4ec386b6) (w 0x3b160d6815895bb 0x310a763c4cb0cfd 0x17840e64ec98ef2 0x101423c4ecb838e)) (q (w 0x3b141f04ecd838e 0x313c49c4ec587b6 0xe1a627cad7165e 0x18140a14e959d2a) (w 0x50e4498b2f1872 0x11e2767cc5b0f4d 0x3b4e0e38ed18802 0x9ca72bc3151cad))) (q (q (w 0xdfa139c5390a6e 0xce46014ed58442 0xf942ed898a9daf 0x389e3c18e268bb7) (w 0xa0a291c52315f9 0x140276cc215049e 0x10dc56b8b2f10ca 0x21962b88c648a03)) (q (w 0x24745728da318c9 0x3b6e3798d909b47 0x305c29dc53b0b05 0x14ec5754c17898e) (w 0x16fc6d3453b898e 0xb1276ecd711b6a 0x1e9a162cafd0de6 0x16b47434edf8cce)))))) (q (q (q (q (q (w 0x3b8e32a867c9dc3 0x17f41b385d71a0d 0x179c0e64d07956a 0x2b946da8d06839b) (w 0x16fe6da85be9a0f 0xa52772c70d0e8d 0x89c48242958f46 0xbe43934ee7842e)) (q (w 0x12ac3388a4a9dd3 0xd341ed4eeb8962 0xd2c1d883829ddb 0xaae37282aa9ddf) (w 0x1f02778c52b05b1 0x26467e4ef397b6 0x1c092883c9deb 0x1c345dc483d86a6))) (q (q (w 0x15a409185969773 0x3be6382874c9def 0x262c2ed8ef512c5 0x262e202895f0806) (w 0x2bcc08180fd0971 0x2bca07ec099131e 0x394229fc53f0ef2 0x15ac7614e518096)) (q (w 0x38cc070807b0ee6 0x210a2b5c14f0d76 0x72c76846bb843e 0x86c45048439332) (w 0x2242768c9a3045a 0x3b441108217044e 0x25a420a89629da3 0xcc0208d609df7)))) (q (q (q (w 0x2ff63d08bfc8083 0x1ac632786b119b5 0x19aa66dc5d70f89 0x2b6c5a58691010e) (w 0x193c23e890b1222 0x29430b8ef6810f 0x359403080630412 0x21c3798963175e)) (q (w 0x1f2c11e824d04a2 0x154c36587a30696 0x2d947738280810f 0x1e8c1a58e3117ee) (w 0x2ebc3578086975f 0x37cc77b40878d96 0x1044af810d0bce 0x25ec114838519fa))) (q (q (w 0x1b2c5d7824d010e 0x262c63c87a300aa 0x1a143e5856d08de 0x2c22043c7ab0696) (w 0x1b2c5a2498b880a 0x714187847a9613 0x85c484447b8802 0x3bfe3758bca9dfb)) (q (w 0x3302780c1f10971 0x1c740524cc18f3e 0x3c1612682809e07 0x1b2c5b28df90149) (w 0x47c0a480e09bf3 0x37e4128828081c3 0x97a08fc6cb16ca 0x5261848479032a))))) (q (q (q (q (w 0x65676187bb0031 0x9a212fc5ef0bee 0x97c0c24ec3847a 0x2ab40c3425f829e) (w 0x19aa783c3d90532 0x922255c4ab0962 0x3c261e384b183d2 0x2cbc44d81491871)) (q (w 0x34720a4c90b122e 0x8b46124d1d837a 0x33cc21f8e489e17 0x265c4e9822f01fa) (w 0x10fe0ec85e481fb 0x182a458c6eb1161 0x1240564e498b62 0x25f46338c788093))) (q (q (w 0x319e77d8964815b 0x29277dc3150149 0xd9a786c053024a 0x3a60748f0f867e) (w 0x20ea4a0c34f1281 0x1e84591483b8836 0x16f63ce85bc9647 0x37ba39fc79d0e7d)) (q (w 0x1e6c70d4def8f36 0x33fe1a98cfe9c37 0x3b8235dc7810d75 0x1e8c77b4ee18c4e) (w 0x24e606e89389def 0x365a641c7f51905 0x1ae46534d9780a6 0x229e21088a6994f)))) (q (q (q (w 0x39d2729c79d1ca5 0x10640ca4e758fde 0x2f4620a8bd0832b 0x1a04ec0630139) (w 0xd5c070400786a6 0x35f606e8d7c81c3 0xd72590c77f1641 0x5474f435d8ede)) (q (w 0x97e20c825e9d3f 0xcd2520c0dd1481 0x1e0c337433584ca 0x14ee3bf853a9e23) (w 0x20f2162c4090589 0x1e4c3d3483d8f46 0x34961a98d249e27 0x3f2280c0dd0a01))) (q (q (w 0xd543df40fd8f02 0x11a61aa84688f7f 0x313a038c09500e1 0x100c76e4c4f81ba) (w 0x16fe20185be9dbb 0x1c2234c21908d1 0x102468340718a0a 0x16fe18385be9a0f)) (q (w 0xd043d98f090a29 0x33bc3ab83969e13 0x33da78ac1cf0322 0x309278bc0110036) (w 0xec44334f198442 0x1b940fc865e90cf 0x3c760a788c29e37 0x394278fc3b117f9))))))))) (q (q (q (q (q (q (q (q (w 0xeb2728c19701a6 0x5ba790c7a104aa 0x51c07a85750052 0x156c58683451a9e) (w 0x1c4427e86d30c16 0x207c468883f11f2 0x238c17188230122 0x212402e87cf0fa2)) (q (w 0x245c4888b2f1136 0x262c0dd81c51216 0x189c20281cd0bce 0x23ea014c7ab0d0a) (w 0x1b54784871110aa 0x14540b487cf05d6 0xd0456b8889165e 0x3d63c38ab88123))) (q (q (w 0x379c63c8c51023d 0x1e0411480870852 0x36e44b0834b0f0e 0x21c07a897a810f) (w 0x134348408792fe 0x89c77e404d809e 0x325c268897a809f 0x2c8c27489051592)) (q (w 0x165426d8d2f0d6a 0x31e43d386bf0aa6 0x5be3d087870d0a 0x1b0412a8baf18f1) (w 0x1e8402a816f12c2 0x1563e5846f12fa 0x10ec0248ec30749 0x3aec74783090852)))) (q (q (q (w 0x217444d84030616 0x156e28c8b2a8613 0x1b4e08481011209 0x258a36ac64f1c49) (w 0xfb42018969131e 0x17e42f88194907f 0x24122b5c56b10ab 0x325a468c0ff020a)) (q (w 0xd4c20c8c9d1caa 0x195437e815091f7 0xe6c0fe8d7e961b 0x21cc4858db31b4a) (w 0x2ebe19c87ab07fe 0x3c526a7cb131b35 0x11e45ca80b305be 0x2254440891d11c6))) (q (q (w 0x12ca6bfc3ff01ba 0x95c1d14d9b8086 0x1b2c5b28bd69bcf 0x396632a8e589c4b) (w 0x36b2761c0991985 0x100c76d4dad8de6 0x15343838d129db7 0x2f6e5ed8e129a27)) (q (w 0x3bf61a684170145 0x15f45c580ff0965 0x2cde2fa8b371e13 0x7278acb8b1af1) (w 0xd8a791c0ff020a 0xcfc1094f258ba6 0xd9c1cd8dbf1b3a 0x83c1ff8ab515ca))))) (q (q (q (q (w 0x3682109c2030422 0xc3c48b88071626 0x4140c5433f9c26 0x3c2678485809e4f) (w 0x70407583fd0ffd 0x264661898e8fff 0x7fc0728cb69e53 0x3942ad41ff9b42)) (q (w 0xe6c23a819b0b76 0x2b941e48c3915da 0x22544448b2f156a 0xffc06e87ab1126) (w 0x337a0cdc33b0862 0x7fa2adc1c101d6 0x12bc0cd41ff87fe 0xcec06e87ab1126))) (q (q (w 0x40400e419b8ab6 0x1c0c33d44af8212 0x32de20b853c8b77 0x2c4c23f8da11a39) (w 0x83c48b833f1136 0x10e421d83ff1c26 0x36b61078dac9e57 0xc1c19f889b1a29)) (q (w 0x384c10782d7122e 0x1eec51d42d787fe 0x1bdc37788ae867f 0x3cb628c88049a2b) (w 0x3cbe23e8c651b6a 0x1e0411483b11815 0x175468a4c0b86a6 0x32de1a68cb69e63)))) (q (q (q (w 0x365a799c7030cfd 0x10e45594f358ba6 0x10844d14f378876 0x2aec5e64f399306) (w 0x2d865b08ea09577 0x3a863bb865b1e29 0x15940f980070251 0xcc6a54f3b8ee6)) (q (w 0x13a40618065006a 0xdb279ec4c709da 0x3cac16b4f3f8416 0x1dc432b866e85af) (w 0x8a43408d4b0ed6 0x19be263877f0d92 0x19c2795c2210775 0x90c59d4f418eb2))) (q (q (w 0x9161ca8397048a 0x5be4be816f12c1 0x33b442f8cf11b15 0x1ad41d889609677) (w 0x1e1c07a87a700aa 0x1314482405592ce 0x1ec6898cfd1c66 0x33c64af88fb0132)) (q (w 0x19c202ac43700a9 0x2bf41b687590ae6 0x245c4888b131696 0x33f63798b47041e) (w 0xdb42ba86690f4d 0x24443ad8b1300ba 0x179c2bacc03122e 0x1eac3c38deb1316)))))) (q (q (q (q (q (w 0x3c1e0a78f068cd3 0x344c26289050026 0x23ec04c841900f6 0x33f44b1866912be) (w 0x25a4214805512ca 0x25fc21b89670862 0x33c44b144c592ea 0x13147178403080a)) (q (w 0x11bc4b4896712fe 0x131621b84310852 0x15d2334cca9137d 0x1e1c4c585e701ee) (w 0x13144bd45758f56 0x257c2fb88fa898b 0x38bc67e857512c6 0x259c4bf805512ca))) (q (q (w 0x11bc4ba897b12d2 0x131421b84310852 0x32a44b040559d0e 0x14403084b2898b) (w 0x154c2778a731646 0x25f44b0859509b6 0x1ab435786b518f2 0x1e1c743897b0f4e)) (q (w 0x33c6365874a8aeb 0x10fa642c0f71909 0x2440144cfd829e 0x262c48587a70d5e) (w 0xa63d58787080a 0x190c3a386171e05 0x11e423b81b90606 0x258c1108dc89e07)))) (q (q (q (w 0x3c0a7a1c3e50806 0x17dc2938f430286 0x29cc5848c9700a2 0x136c2a9809d1592) (w 0x31e44be879f1a5e 0x1e1c3d386ad0d5e 0xa44af896112ca 0x50e492896d12e2)) (q (w 0x2ad4572886506cd 0x50c6bf833912ba 0x189c237897f0052 0x12b44b8896d124a) (w 0x262a014ce8712ce 0x15d401441438f56 0x355c559402980aa 0x11dc23c81c50376))) (q (q (w 0x1561398e970f0e 0x1520e2c3fd13e9 0x2afc56b8b2f112e 0x27b2139cac510e6) (w 0x25ea2bac9f309b6 0x11f2014c9750052 0x36e40b748658cce 0xec4043416f84ca)) (q (w 0x207c7388e98810f 0xcf410687fd1002 0x25946018c8501d2 0x5bc4b080ad010e) (w 0x10dc21d843912ce 0x1eac4b8896d124a 0x50c48b8b131136 0x3924300481f92fe))))) (q (q (q (q (w 0x190c3a388d50a56 0x1c3418183071016 0x11ec0dc81bb0c0a 0x73461c87cf08ee) (w 0x24943308627103e 0x167c0ae87ab12e2 0x245c44d890b165e 0x1b1474385530286)) (q (w 0x736014897f0f0e 0x259407b8b871805 0x2b464880870976 0x259c0b78961044a) (w 0x179c3d58661086e 0x1b140a1891100ba 0x1c345e9405d92fe 0x1c1402e87cf08ee))) (q (q (w 0x154c36281cd12c6 0x242c48b8b2f1136 0x1e1c0148e870286 0x325a02ec97f0f56) (w 0x25f43298d2f0c06 0x105c72a8db918f2 0x1744af80290f02 0x10dc4b383530852)) (q (w 0x2cea043c43112d2 0x36d42cf86f70bae 0x245c491847d18ca 0x1acc4be87a10612) (w 0x25941de82051896 0x189c2378265010e 0x25c44b687871d0e 0x10ec02e897f0f56)))) (q (q (q (w 0x25a421b896706a6 0x249c5b240878862 0x20a415f86eb0c6e 0x50e2618f32815b) (w 0x2b40fe8e59192e 0x183c30b87cd0e1a 0x12da056c6c70c0a 0x39643be822b0432)) (q (w 0x325c49386550f76 0x190c77b85ef0bee 0x257c3638353015a 0x325a056c5530f46) (w 0x1c3431b87030dfa 0x183c30b87cd16ca 0xf8a0b7c6c70c0a 0x5f47868c97054a))) (q (q (w 0x190c2cb85ef0bee 0x1d843b28dff02de 0x1e8c1a9895f015a 0x83468340ad8aa6) (w 0x319437b857106da 0x140a0e6cae508fa 0x344c03d84d11e0e 0x106404c88fb0bee)) (q (w 0x8045ae42a5924e 0x18f2184c801135e 0x2d9405286fd0e32 0x395441e85f7192e) (w 0x2a40b780ad0c86 0x6e40e7891d014e 0x226c589847f039a 0xd4c3d589270c4e))))))) (q (q (q (q (q (q (w 0x25942a98c790d8e 0x258c04389611816 0x25a421b8967054a 0xa402e895f0852) (w 0x25fc218843b0872 0x1e1c492896d12e2 0x3b943e640a99d0e 0x74c3058b65015b)) (q (w 0x175c42f8643119a 0x5bc37586f70ba6 0x248c23e8c651b6a 0x25c44b68627122e) (w 0x5be36387ab124e 0xc2407c820d06d9 0x3a41878cdd01f3 0x154c0b78b130152))) (q (q (w 0x302c4b2859f18f2 0xa944b1808712c2 0x10dc21d896912ce 0xa474384290862) (w 0x25c44b689250f0e 0x21e02e895f12fe 0xa474d889b02dd 0x154c63c859f12be)) (q (w 0x25c4492897f010e 0x3a1c3c3862700ba 0x73448e8cee8153 0x1e1c44d8b1308f2) (w 0x2ee43e7416f8f56 0x1eac48b892308fa 0x130c3078c96839b 0x1bac2e9867f0c86)))) (q (q (q (w 0x3964572847d18ca 0x33bc3c08229123a 0x5bc23c89650372 0x6345b281cd1136) (w 0x1eac49380290152 0x154c63c87a70d5a 0x25b4492897f010e 0x2a6743878712e2)) (q (w 0x23e43e7808b0e21 0x175c27f8b2f1676 0x31946da88930dee 0x52475d8db908fa) (w 0x167c3d580a912c2 0x25b4492897f010e 0x3a1c313805d12e2 0x1b3464b405d8f0e))) (q (q (w 0x178c32186fb0c1e 0x11f463285d30bae 0x1f3c0dc891d15ca 0x130c44d870d08f2) (w 0xc9464881cd0e8e 0x1ab43d58661044a 0x21c2a98c790f4e 0x1e1c4b8896d12fe)) (q (w 0x1744b187051d0e 0x130c64b405d8052 0x136c6978ac914e6 0x25846dc897d0f3e) (w 0xa47438c7900ba 0x258c77a896880bb 0x101420183ed12be 0x11bc4bf8e2f107e))))) (q (q (q (q (w 0x176014805d010f 0x312a045c0991185 0x10140e240a98d66 0x5be65082d48293) (w 0x656719807b0329 0x1f3a0e2c7bb1c7d 0xec408f42a585d6 0x11ee03180ca85d7)) (q (w 0xd1e1a3828f02d1 0x134667687ab14d9 0x1f2227fc7af19b5 0x2cf22ebc5e30dee) (w 0x1f4a2f1ca431292 0x40c7604637880a 0x2942fb80748c7b 0xa8c153801b155a))) (q (q (w 0xa8e2e78b4080eb 0x1f9c3f286191bf5 0x17dc57142a78fde 0x1c7c5564719955a) (w 0x15342fb87e90c8e 0x1534029885a8a9b 0x178a2a6c7ef0c2a 0x3954008481f94ba)) (q (w 0x20fe2fe8894907b 0x216e4cf85f7151d 0x23e628980191e2d 0x1ab43578c591531) (w 0xe1c795838291f7 0x28742158a069317 0x15440388be094e7 0x29472a8e451942)))) (q (q (q (w 0xf740a583db0532 0x1c6438b8ce880e3 0x2b265568ae30bde 0xd2c71083b1125d) (w 0xd2c110855c925f 0x2ba657487c28abb 0x51243bc70310ed 0x1fbc65241458692)) (q (w 0x2d0622e83a48693 0x28844ab801f13b1 0x154c30a8648970f 0x18743f34bb98fde) (w 0xce419d89f88c3b 0x5c428d87c693f3 0x1e745d582a68a37 0x2f4e2e98348854f))) (q (q (w 0x2945d587250fc9 0x155c5f247258f3a 0x20fe41f84789817 0x165a642cae70f91) (w 0x380a652c7650ebe 0x27ca66dc0a5177a 0xa9a674ca930f02 0x186c2cb42a79776)) (q (w 0x100c4484bbb8ace 0x4c005801512b2 0x13c2018ed092b3 0x2ec0c2404f84ca) (w 0x18546524ced8312 0x9f613e86ba994b 0x1e7412884630759 0x344e1d88ed49a0f)))))) (q (q (q (q (q (w 0x24e26abc2111ba1 0x31fa56cc47915b2 0x8346cf4c7f8162 0x12c415e4d7f971a) (w 0x2b944498af49b3f 0x100c4408ad7104a 0x8046bf4af58f62 0x174c0954d7f971a)) (q (w 0xd9c07283089ba3 0x380e1078db29bf7 0x37ea71fc7e115c5 0x17c474449af935e) (w 0x147c3f54dfb8bf2 0x3a1e06381de9c93 0x2bbe23a8aef15d9 0x16ea646c2551919))) (q (q (w 0x2b9c76645bb9cf6 0xa02573c42b185e 0xe32617cded1df6 0x17d463f438d8d96) (w 0x3c4263fc6cb0aa6 0x1ee41a68c2517d2 0x35d26f6c2210f06 0x78e0f180970646)) (q (w 0xd5c4524d758346 0x3a5e2f7892a914b 0x160274cc7011dc5 0x38e26a4c5831a92) (w 0xd6c2b54e398be2 0x54c0c2456b8832 0xd5c486850c9d83 0x2c0c6054ed58ef2)))) (q (q (q (w 0x11e444a8ae50c82 0x156456489950382 0x11845ab80930662 0x22fc6de842908be) (w 0x16243dc85ab0c2a 0x2c0e2d28a749593 0x29f44e884031592 0x1f12564c5ab14ee)) (q (w 0x36f644a8ae517a6 0x36f423c81b91771 0x10ac57a811714ea 0x2b2450c87b10682) (w 0x280c53e89d10806 0x2b262d685ab14ee 0x2b8a600c7b91801 0x1c660ec87191d2e))) (q (q (w 0x22fc13f83a11949 0xe0408687610066 0x108c77b890f06fe 0x26341988c010e32) (w 0x373c3ce86151976 0x11bc581834b0762 0x16ac4978e850b56 0x2bba1d0cac90f3a)) (q (w 0x1534495490f97a6 0x153630a898d1bea 0x11945ab80930e31 0x37ac4ca854d08c6) (w 0x18543ce898d121e 0x1d32049cc011432 0x24c742454d8e06 0x16ac53e83a113d6))))) (q (q (q (q (w 0x24e2d58b031592 0x16b41d0c7ef14ed 0xd22049c5ab0126 0x18543cd898d0a9e) (w 0x19040d28e868e33 0x18542b0858b1972 0x16942f4881e8b17 0x1f0c3e487af0fa6)) (q (w 0x1abc5df8a84921f 0x16944a5866f1506 0x135c3dc834d0f4e 0x137404e4ac99bb6) (w 0x2ef45b2880316af 0x286c3dc846108be 0x28125dfc5a51296 0x2efc5644bd38b4a))) (q (q (w 0x10cc1838d8e9593 0x31fc0538bcc977f 0x174c37b85e30aa6 0x1f143e1828d0b6e) (w 0x252c1e383c91b6a 0x4544448ae514ba 0x2bd44498895022e 0x11bc1a0842b08f2)) (q (w 0x45626b8bd30f62 0x10ac57a8131072d 0x4545e985e38682 0x3b4208ac4d71592) (w 0x41c65b84171882 0x2bd62d289d29593 0x33f45644115822a 0x261429e85f5009e)))) (q (q (q (w 0x100c20287b9069a 0x4541f283e912b2 0x243a08ac0930e32 0x36d4181830f1c02) (w 0x2afc44b891108fe 0x1ffc5628433086a 0x1b2c63f899701d6 0x16944a589ed0aa6)) (q (w 0x252c63f8996921f 0x243e48781c10b4a 0x25664d7820d1b41 0x2f3c57a890f17a5) (w 0x4560498719022a 0x1792487c5a5150d 0x1c64487499799da 0xf8a08ac093022a))) (q (q (w 0x7e600b81f90546 0x38441f0845f0555 0x32dc10b804f029e 0x13e1a689850efa) (w 0x2b4c32f8cb703f1 0x1df4337871b0e2e 0x1ee41a687e50fce 0x37fc3c1842914e6)) (q (w 0x3a820fcc5610f36 0x1abc3e48a8d0ba6 0x1df43378a8b0de6 0x37fc3c187b9069a) (w 0x2a2a155c5610f36 0x1f0c2e986f31396 0xaac50e87b10f8a 0x158444a8ae50f4e)))))))) (q (q (q (q (q (q (q (w 0x155c5de8e108557 0x32dc2f887eb1d3a 0x41c6ee8581082e 0x11e442183030bc6) (w 0x1b2c0fc82ab08ee 0x16b46ff89d517be 0x15843cd878d022a 0x13c20fcc0930f06)) (q (w 0x3a2403185510982 0x1c7c30d861f014a 0x1ee43f287e70e2e 0x1e6c6ff842914e6) (w 0x215a2a8c6cb0ac2 0x197e56c8479025e 0x197c09881351481 0x16b44f785510cbf))) (q (q (w 0x45404981f9179e 0x4545298115148a 0x7e42d68a8e83f3 0x38c6a54115822a) (w 0x39a42a341f983fa 0x2d6c47c45478a72 0x350c62e8ea11c36 0x1df46ff85890e36)) (q (w 0x15463c1879b0ac2 0x2a2c2a88ba91cfd 0x29cc3dc834d0cde 0x1e6c6ff84790852) (w 0x1e3415586cb0ac2 0x53c37283e08557 0x17c43be8e9d11f2 0x21847068cb7082e)))) (q (q (q (w 0x240c1b48a1d0b02 0xaac0e585e3020e 0x1e6c3c687830b5a 0x2a2a155c7ef0ac2) (w 0x2e2c48685d3058a 0x1df41ad8359003a 0x1640718b0e8aa3 0xe3c26382870b06)) (q (w 0x1abc3498d27047a 0x1f621c7c3390f1a 0x39fc1628c6d1e6a 0xc0c2a3838f0d6e) (w 0x244426c847f1b6a 0x23bc4518adb112e 0x204c4058873157e 0x291c2c487cb1afe))) (q (q (w 0x10d4219894d14c2 0xce43dc85510c9a 0x349a1c7c79b0ac2 0x380c6d98ac503f2) (w 0x1abc6a08e7e83f3 0x13663b1877f1516 0x225c23f830f071d 0x1f2c0fc87a7157e)) (q (w 0x17c447c438f8f1a 0xda42b0833f0256 0x83c3578d9e86d3 0x21441b48a8b0de6) (w 0x4c42398d1d0732 0x15443bc838f0396 0x2b5c5c187a709b2 0x1ee40fc887310f2))))) (q (q (q (q (w 0xce432f843314e6 0x29844a689ef0d96 0x1fbc15583b70b5a 0x1e3408a87cb08de) (w 0x7e604985610f36 0x2752155c7831829 0x4540fc87ef0b5a 0x1ee43c1804e83f3)) (q (w 0xfa45e78403080a 0x1e6c2b081f907ca 0x1fbc522404f8126 0x294a027c04f022a) (w 0x13e08a804f0fde 0xe9208ac5610555 0xe920fcc34b075e 0x16020f7c1eb03de))) (q (q (w 0x1b7c3f642ab9c4e 0x641ce87b50efa 0x1e741a5878316a2 0xe763da8d82871f) (w 0x26e04d80e10965 0x26ac519878b1951 0x6940944473945e 0x87c11984b489b3)) (q (w 0x1d4c668454795d6 0x41c2b085828aa3 0xd2c29e80430f06 0x1a4e2fa8a448bc7) (w 0x15442fa85e31491 0x17e429e86930ac2 0x178e3c1834b0f3a 0x5ec36c86e502dd)))) (q (q (q (w 0x28ec5a8877d046e 0x38400c81230f6a 0x15442f1800d0026 0x14f477786930ac2) (w 0x1e741a581070f06 0x2920b7c5f90be2 0x2d446e7812316ae 0x388404d84b3046e)) (q (w 0xd2c1ba85510086 0x5f421085f90f3a 0x1e0c083858302de 0xe3c09186208137) (w 0xd2c08380e116a2 0x5f42fc85f10bea 0x16b44be416f82de 0x1e9c3c48a8d02fb))) (q (q (w 0x12cc49e438f8bea 0x23e400885130036 0x17e41c7839d0032 0x41c1a5879d0be2) (w 0x12d461a438f8f06 0x23e4008801b0ee2 0xe76356839d0032 0x446ae86af1185)) (q (w 0x22da2f1c7b50ea6 0x1ade46186218d5e 0x23e2372c7831205 0xe742f186b71686) (w 0x5bc04d83848bc7 0xe3c1ce86e50bc6 0xd2c3ce85f10bf2 0x352204dc783020e)))))) (q (q (q (q (q (w 0x41c3c1809b1182 0x1a4a04dc79d0696 0x284204dc09b0ac2 0xfa451b89c907ee) (w 0x41c3c1858082df 0x10c780438f8136 0x32dc7298d691232 0x1f2c20b845d0f72)) (q (w 0x41c3c185850696 0x15841c7439d8136 0x1d44489438f948a 0x28ba1f4c6b50f4e) (w 0x1a4e4b585e38b4a 0x1bac3798e751525 0x3a3c0dc82a68dcb 0x1b943e189171136))) (q (q (w 0x16944db42a79b72 0xa9c3a8c9610dcb 0x311c2b28a57002a 0x1e0c60c84c9182a) (w 0x4541d8809b020e 0x376c4b442a78f62 0xa9e08a82a70ea7 0xa9c3ecc90f12fd)) (q (w 0xe3c08a83b108e6 0x258a0b7c50b02de 0x5bc153c9d30b4a 0x295a0b7c38f022a) (w 0x377c1168c150aca 0xd2c3c1816f1282 0x2ac20b7c38f022a 0x37dc1888d250076)))) (q (q (q (w 0xe7448c8f3b00ea 0xf746b480071caa 0x11743dc8cb707b6 0xe3c08a816f082e) (w 0xd2c08387830f96 0x1d61d8809b0f3a 0x15fa0b7c21f096d 0x1dcc2b28cf709a6)) (q (w 0x1e741a581070f06 0x131c2c243118136 0x26c08387830622 0x36e462a88c28623) (w 0x4c0058057125e 0xc4603a879d0622 0x16144608d310ef9 0x23e43818952871f))) (q (q (w 0xe3c2b187731cf6 0x41c1a5879d0136 0x131c72d439d8f06 0xc4432b821f073a) (w 0x1584094407580ea 0x7ac2a884650752 0x1e0c1c2801703de 0x1e741a58075020e)) (q (w 0xaac11b43118982 0x1e74710809b0622 0xe1402183830842 0x41c1a5878300ea) (w 0x366c2b2838e8557 0x26c155821f0cee 0x38840838783070a 0x1d63ce834b00ea))))) (q (q (q (q (w 0x15fa0b7c23302dd 0x1d6083809b00ea 0x291204dc6f31721 0x174c6f94295852a) (w 0x1e1c2ac864b0c92 0x1e74360882e8557 0xe3e3638ef88623 0x30921cec24d1d3d)) (q (w 0x15aa20bc7830202 0x1444385447381fe 0xc1415e44d38a0a 0x20a46678acf051a) (w 0x1ec43e389171092 0x178415ec3f50de6 0x1c0400c41c38386 0x174c2be45598e12))) (q (q (w 0x19de3cc8dc68ad7 0x374654470b8d82 0xf1c17387ce905f 0xbdc15442e78886) (w 0x35d467c42a9879e 0x229c116834d0316 0xd921e7c63d00f2 0x24445898b4b1e82)) (q (w 0x110e3798b47122e 0x210e1a583b117b9 0x106465a82990919 0x83c1f78364891b) (w 0x112472143ef8676 0x39f2428c7610ece 0x221c1ca83c7047a 0x2d7242bc341111e)))) (q (q (q (w 0x81419c824104f2 0x21863ce8b4084f3 0x325a451c05d12e9 0x1bf438189cb0ac6) (w 0x1ad44bd865302a2 0x228a477c9610d5a 0x380c02a48f99cce 0x372c3d08967086e)) (q (w 0x226c58988f912f6 0x242c48b8ad7165e 0x25fc64b87ab0f8a 0x228c2e985ed0be6) (w 0x23e635683fd04ca 0xa1414383250475 0xedc08584e3002e 0x1a942c08b8b0afa))) (q (q (w 0x1c543af876d0f42 0x10dc13942879b96 0x6d4321427387fa 0x9cc4b38f21034e) (w 0x1cac164807d0562 0x1d7c59886a3014a 0x3545e6857d0ec6 0x42c03180d90aca)) (q (w 0x15fc6b080e30082 0x11bc1af89270982 0x23e4356815d04ca 0x25fa020c8a30aa6) (w 0x228c2bf84bb0886 0x168c4bb407d841e 0xb263d0842484e7 0x3a84212c34f0ef9))))))) (q (q (q (q (w 0x188c2e685c31e2a 0x136c5d98b110366 0x1e0c522879f0ac2 0x228c3e589271233) (w 0x25e426d8272925f 0x4ac654897a927b 0x2c442b08cd50b86 0x228c3e58961148a)) (q (w 0x25063d0893d0f0e 0x1b0c12a82c904e5 0x25e445187cb1282 0x25fc3d58b1a8593) (w 0x49c2e180171b2e 0x2ccc58881b30c46 0x1e9c52286ad0f3e 0x24f41648967086e))) (q (q (w 0x228c3e5892f12ca 0xf144bf42c98f0e 0x2c4408886051ace 0x259c21b87871666) (w 0xf163cf84db1146 0xd9423e866712f5 0x228c439890b175e 0x25744bf83390d5a)) (q (w 0x21941b2492f88de 0x30e249ec8731216 0x2b5c59783970b1a 0x25ea4a0c4370f0e) (w 0x2504497893d0efe 0x228c237897f12ba 0x864284492f8672 0x194c57589cb121a)))) (q (q (q (w 0xf1449789768a13 0xf163c387a712ce 0x14ec575821f0da5 0x258a497c8a3124e) (w 0x2b944b48e1317d2 0x1e1c491891d10ae 0x215e32d87ab086e 0x258c27183251db1)) (q (w 0x190c0dc8edb0afa 0x257616485531146 0x3554485809112d1 0x25742e982c10f8a) (w 0x1c343528e350eda 0x215c61c87cf0c0a 0x1e1c1a7824f042e 0x1e0c21b82c90d0e))) (w 0x215e4b087ab1146 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,12645524643845),(2,9224218816401341014189),(3,9224218816401340883101),(4,2251510887994791519974630409420804),(8,128657491853445),(12,128657491853459),(13,128657491853475),(14,1008895386771816544),(15,75564763632451740893315206),(16,995364242830393397),(17,1711436584052031539),(19,869298094389772316),(20,1026937271796375576),(24,129659803073003585993244677),(32,314458295730641033656061912198158164926488),(34,71636086715060426458071173),(35,89070240825351),(36,237708063293524588113074257929),(38,13208400238713586335751),(39,631404432506777544242952994841),(42,520004632062886802356281105700706555592733),(45,1396185707433091094),(46,954832945695694872),(47,1188963496839159812),(50,92368641532036),(55,8707894648066151055508),(56,340316432242453798605056338104238419779708),(58,1148535015250239645),(62,4462496581442117273664095735095320),(64,544755279439118144216222564484),(67,125898443956248),(69,69520134489333801914761318),(72,68623971450508982361529346626880462888),(73,77076843194631911740080153),(76,102815948365981),(77,940942028866989159237881798692),(78,13288939665),(80,9224218816401005355167),(81,7859159753297432559773),(82,95668115996806),(84,8523669545),(86,7748464846418852977324119278141534),(88,9445881511201578803369),(91,129660245848911147956273160),(92,1153052362061488304),(100,1153052362330144913),(110,974901),(112,7748456757111532191891),(115,63144577091456966753701091441725644806),(116,1387155418501259283),(121,983017480915942727563134345222),(122,8523669605),(124,65969186582495076837594343561932980230),(125,1703885825068828578298268649308164),(126,574473397127638121263025979420),(135,435807185773713844138603446325),(138,1013428127954018461),(139,11437373172956055093273),(140,1607818055877279780),(141,10256777031044749778962),(142,10256777044239291965458),(143,6789226070776663490694),(147,100066162565266),(148,117658348609682),(149,125908847091925),(150,117659959279767),(160,74053606357933454424907910),(161,127558718431396),(162,85232590962505042110939163),(164,98960409075741),(168,1062977070778040533),(170,1013430326977323167),(180,94905362591999278646181930),(183,8449559144797226287238),(186,1144042962843959422),(187,1148553157863235759),(190,15435874401),(202,66498963701488990584733843),(205,794795893228024235897945235481),(223,123616244075262640916799494),(225,93545331599955759284249284038599297560912969662103558),(226,8670816494189718904986),(229,1008892082800304153),(230,8762575415826386485493308668231740),(231,1947304454500553425822304321011718),(241,37222278570143221767277705540612104325),(247,9076653869361651818659),(249,5071211536932491250450796930990230),(252,9076667383459068944550),(255,8052879221495280078494403580338182),(260,5152341179578190681795455718834308),(265,38091802690414730546360416582377220688796109144070),(284,539798683283568282616250826892),(290,421969743184182849975524084990973204103172),(291,3416349),(292,10847144907794660253730),(302,819750800968704162),(303,68008977214817165452148883),(304,1035927981128999074),(305,1035927981531652258),(313,14362091544),(315,1067481769849749549),(316,309516445692932055387276156969),(318,71335072799314329027813539),(323,319903977203361103816115599297880018698396),(329,74357571982443518782259332),(330,1144037462936551571),(331,56826007564026570526187660),(335,8670816488142069334179),(337,122606016749714),(338,115457101795695838296924199),(339,14362705964),(340,860291444220715170),(341,5192853979914888962046624033914940),(349,1044962121572728982),(350,93545331544203896287922726184760001879293715433029638),(352,1053966022695624867),(354,4612140932570844381229),(355,13171538285659498971196),(356,1040454667748253720),(363,21104029984373460365543212132409221126),(371,7748657933327505630536693407170607),(373,6752323575429989646470),(377,77380624464303882124443856),(388,8052879221495280024446808461721604),(392,1148544913740587177),(395,32644797613770723155132457),(397,8523364142088851890310),(406,7010591510958326464667),(410,990908478737612841),(415,74357608907455764484284594),(419,94905362591999278646140963),(420,140202833838295),(430,70126220762173494709846185),(433,38388006873147058308923428),(436,5071211541165170586751232246169757),(437,37783433323407698110595117),(447,846777897163456660),(452,114852565098880341893275685),(454,125908376985769),(455,9445764404414980137129),(456,1062977070509334704),(457,1396149973036613654),(461,14020097521898660306997),(462,55617339989819574940057736),(464,1157565306194624596),(465,855785096552431766),(469,1026919682362122292),(480,12483076154),(481,124809335447700),(482,8523215487009345151000),(487,40545997675942804759440921044477706373),(488,1391671665398423588),(490,11437512780695071825939),(492,855787295844155546),(495,77380661339775979484528808),(500,4612235513111291207721),(503,1387164214527172653),(523,7859155248048000762003),(530,75566940623001156505215139),(542,119686534117683002794442758),(543,5071159530757009433010910906237062),(545,314474552636898127638983712804),(549,869299743993495686),(557,7859182273494726910100),(564,5152341175044940268721173840601251),(565,9371810785588483047585),(568,4237311745022750506392440503135045280143114246),(569,67707705076188578455986323),(570,1711436584052023349),(573,7674638261117061832844),(574,1711437685778645052),(582,58337570657900681810362502),(586,1744450650320982405170890815881220),(596,89070240825411),(597,1603340847951945795),(598,8523653161),(599,8265100711259184210016),(600,10847144907794861588519),(601,887298196832829572),(602,109412279795844),(603,950348591616016516),(604,1022406185653944452),(606,1459221260487196741),(607,25390246427773483714920452),(610,92366896406552),(616,210015244697679),(617,130307430506668),(618,1026937276964839556),(619,14362787959),(620,117658549936274),(622,15436792007),(629,1044949476048150661),(639,1711436583985127484),(640,1022576860345975360118189383733),(641,923326993851793540),(643,1062975420302172324),(644,70126220964855821188276358),(645,959372835784401053),(646,986377388634980484),(647,1058434982672908420),(649,128657491853447),(650,1396185707433091110),(653,63144090313632826490722271018652770324),(656,9445881518898898723006),(657,38388006913679454955257901),(663,1058449279075770522),(664,1044943976006819976),(665,32039854998555396720312336),(669,8523427203478616965254),(670,7859159751647963676829),(671,8560320677882140926100),(672,14020088505351476314141),(674,184724396580940),(675,8523427203479825195154),(678,9445777926760882086064),(679,74357571995958167096451285),(680,631423777976407215946939539619),(684,1067479020399337619),(685,4685765761137155219481),(686,9002857885317668905129),(687,14647120165776485146642),(693,1098995421161226333),(698,896315288739037236),(703,120960574849172),(707,7859195782094451409044),(709,633902377437140876657354604700),(714,127008022913171),(717,12215083159),(733,604185469892033728732838142157),(734,1148520721666203798),(735,517249968732870609721648218416342255255558),(736,124826092304153396034289690),(747,14020088492707092594733),(749,73751264213544409575727165),(750,6913040439),(753,117660629598233),(754,619026846056096037842839535750),(766,15385147558008749203476),(769,134155788370125),(771,1062977070777917636),(772,9076667381809868628134),(773,12913153249393756520478),(774,12913288357382577635358),(782,77380661420849020523757727),(784,8412444961024397615207),(785,1144037465621479582),(786,1144036915530088606),(795,85770296107069),(798,73751411787513495148535941),(808,33551602663466231138893870),(815,2398355985748178935833),(820,92367299199077),(823,8449568151997353631878),(825,107598382910851808959569961),(826,852055),(827,1148545463832297638),(828,93696104699460626340290579),(831,1062977070777794724),(834,1835093),(836,1040453574143393942),(839,108207679151342560238952546),(841,14362869824),(842,126458065109017),(846,109412682227752),(850,1071984270166769830),(852,1071983719336976550),(853,1026937274548273236),(856,13134568225872583958569),(859,8486529183691675041897),(861,1062977070777671843),(862,1040457421293019305),(873,959366237305085976),(874,40545774544665063296724337208832335932),(881,9408852909017017884806),(882,117659018788889),(890,1387144423317872676),(892,9408708775686597656730),(893,269902968788186869195566759980),(901,1148544913740472486),(903,14093884496543895527471),(904,1648378493627318318),(905,1031425481348817032),(908,1153061707440644309),(913,77380661420849021597499567),(914,633902378359527602342855835782),(915,1144045712696983726),(926,9482693894969058492552),(927,1148520721598955670),(935,70730425507637967457575008),(936,14362673192),(937,14362820666),(942,14056968488198980911154),(968,1144031967324332116),(970,139653413257335),(971,9076761955202818711715),(991,42207978898540510334971110010352074915),(1001,1277980),(1002,14352044320389790793794),(1003,77379960363488534003458206),(1004,1753212),(1005,954865381221572661),(1012,1153061708313116862),(1013,9445777922363506688176),(1020,2028404381750012634529708617285636),(1021,631420754960805335683195863174),(1022,14499438098204019703812),(1023,2398355982999265452057),(1024,14647012050793696116740),(1025,77380661420840771300737158),(1026,2150173130585465956269840052797468),(1027,14610172612439680614406),(1028,15089733908562725355524),(1029,15089787958356128956422),(1030,106114751643782),(1031,765084727195193116863389728804),(1032,3481897),(1033,14351918195407746891782),(1034,1098999269653364941),(1035,3547417),(1036,8449478081654275063981),(1038,15052948535398095282194),(1039,529870376669163829950157144080),(1040,3514711),(1041,14794640053176776130566),(1042,3416379),(1043,71333523232275341860118673),(1044,3547437),(1045,797232802361991302),(1047,6778429481),(1050,3449113),(1051,127008962420909),(1052,3186971),(1053,869294245496037524),(1054,579417600612967842296559280261),(1055,309512817513552190943843844116),(1056,3350811),(1057,9003042532902391062676),(1058,9039949558238112309417),(1059,1062978720045375657),(1060,3547421),(1061,130307497607292),(1062,108312365498509),(1064,9039773894212406599853),(1065,1098999270056042644),(1066,8154420250116200046739),(1067,2587200894013676983432052961376831869559308312),(1069,995408225913012252),(1070,3547433),(1071,14499618272979467206722),(1072,9408681751889541742758),(1073,11363577188362316300313),(1074,114852638899392178383454245),(1075,64986773391292577327947926),(1076,1099007517265797316),(1077,74355948497810652570968233),(1078,1112518865903722660),(1079,71333560125763489614766213),(1082,11543420972),(1083,1153052361860186317),(1086,9445881518899032973502),(1087,869299743725060230),(1089,3449143),(1091,3547447),(1092,3383611),(1093,89070240825423),(1095,3547451),(1096,774708206148550700),(1101,3547457),(1102,1908863),(1104,756693807639068712),(1105,116556755902488),(1106,9076766462650938220691),(1107,8117382639083049926789),(1108,14610298737421724516418),(1109,4685765761137155350569),(1110,1144003375592931454),(1111,15053020595190753755202),(1112,13135149190224514818089),(1114,73751411787513495148585108),(1115,1026909785281298532),(1116,729668911339962396),(1117,3121463),(1118,74357498236005667434709129),(1119,9445881521098324631742),(1120,77078097856988695796269234),(1121,1035916984536039526),(1123,963859390498111574),(1125,9076653869361651851427),(1128,959355791609077784),(1129,954852191243370580),(1131,1031430429688012966),(1132,3514721),(1133,810737003167514676),(1136,3121467),(1137,11806488200064943972400),(1138,1099004217455689876),(1140,1153052360249286801),(1142,3449191),(1143,8523386671081097863192),(1144,13134568226422339821604),(1145,9224227824150619988131),(1147,12482945082),(1148,314458296055159587314488638981314185502744),(1149,8781668110807354646629),(1150,869292046472691846),(1151,9445804952208547520681),(1152,1053962173263904832),(1153,1098995421160906885),(1154,89070240825368),(1155,126456052408487),(1156,89070240825468),(1158,8560320698775009304709),(1159,14362312729),(1161,309521885896220999688657412137),(1164,9371986444117972787334),(1165,609140251736462921507773382838),(1172,386269332112014665571836854288),(1173,1053962173800874068),(1175,8523427185882806362136),(1176,65894279507321682803384404),(1177,8080516166485946712196),(1179,631420754960805335682658869382),(1180,1396149973036736534),(1181,1067479020399337635),(1182,1020100980378085062910801256498),(1183,63477735956564657585717054817606221854),(1184,124826276911202971054170162),(1185,7859155233203050152083),(1187,8486317514509389709340),(1193,8707894651364685938852),(1196,65969186582489334403057685925934080006),(1207,1112493574183149722),(1209,3914933431841384573769679532195893),(1220,5192928283521803664847668568522886),(1221,604172774547402602715880464532),(1222,1153061708850094302),(1223,1031427131153162388),(1224,69218862314674768766468230),(1225,8154447273364238590130),(1227,41542837463913403016873262407637696646),(1229,15436791927),(1241,11806353092076257058845),(1253,125908847075538),(1255,11363442076524667445268),(1266,986391134744920196),(1268,9113493306615820222627),(1276,102266795630643),(1278,2150158270771006118226433197432850),(1280,11806208974139200823344),(1289,17046683733),(1291,1053962173263855674),(1297,14647174186978827886626),(1299,1148520721598988442),(1301,11806488200064876847136),(1309,75566940582470409327886514),(1310,8191345281055680061594),(1314,1835222),(1316,123156175143044),(1318,9076667381809801404573),(1320,12214607926),(1323,117658617004164),(1325,954868679756455989),(1327,11363464594522804396052),(1329,11363649245956354187284),(1331,1053963817161752604),(1333,6912663593),(1335,125908847075476),(1337,8264979114614571147327),(1359,9039760383413524512922),(1360,9003042553245571104865),(1361,15034138836),(1362,1753185),(1363,8523224525002375504008),(1364,105564659490869),(1365,37783433282875301464145940),(1366,1013405584475791494),(1367,7748454942596971497850931870908534),(1369,193133457167108237248782532614),(1370,3416373),(1371,2023528),(1372,7919689829),(1373,5192871330722992648130628290838672),(1374,1711436585125773371),(1375,3449141),(1376,9445881484811621900447),(1377,2150158270771006118228631549427716),(1378,1387141674270367764),(1379,3481957),(1381,37178453918299658996064292),(1382,106179065807071620372715647736749119029252),(1384,2629913),(1386,1026915284316102803),(1387,3383607),(1389,3383655),(1390,75566940623001157109244051),(1391,77378373754336014509670569),(1392,852071),(1393,9445746397716004733073),(1394,3416445),(1395,4612122903329330618397),(1396,37783433354935644885319712),(1397,127008962683044),(1398,1387177408666705940),(1399,563000534916046868),(1400,11437373172956055117849),(1401,1044961022799421613),(1402,117659287257113),(1403,1013416030708703366),(1404,1035953266540462121),(1405,11363649245956354228269),(1406,11363757354887399489581),(1407,11363464594523139973161),(1408,1711489362825150524),(1409,117661971939353),(1410,129208119943341),(1411,15237560108916392214578),(1412,123708347064456),(1413,1004400035360940166),(1414,129208187396309),(1415,148568824826174063128862687240),(1416,1108007568553976006),(1417,3547445),(1418,959370087072440467),(1419,77379812776014148785176721),(1420,1724914395572043808),(1421,40878466961410820043467013833714229301),(1422,1108007568553975958),(1423,9002880405515030405284),(1424,8634107671771648549077),(1425,1044962120432017571),(1426,121506639339669),(1427,995382389537726610),(1428,9076870067985375895718),(1429,234973840395912376422046390803157348393671558875545618),(1430,1144045712361414830),(1431,3383679),(1433,1108003720128938134),(1434,37782916774043986845630496),(1435,73752776990707729179058310),(1436,11843341154166113714198),(1437,4259615216634865379300079022350520556188090398),(1438,2150158270771006118235229424582662),(1439,115457101795695840444506167),(1442,127558449938568),(1443,14020097521898190503981),(1444,9445804950007913652393),(1445,3449189),(1446,134702322122836),(1447,9003074085041173471428),(1448,7859114700806403817619),(1449,1908854),(1450,140752589652128),(1452,1099003118413848772),(1453,127558181560518),(1454,11363757328498919055396),(1455,1031427681110368419),(1456,11400380600668360351776),(1457,74357940935343790536409266),(1458,97318121750662),(1459,7859128224799693914259),(1460,97318120980524),(1461,10293688548984243838994),(1462,465518653890705178656339263620),(1463,105565599014965),(1464,28683330126454147512456834814838543505086860197911),(1465,114852565098906732856778781),(1466,11363577188362316185625),(1467,102258675392541),(1468,1044952225498579077),(1469,9002857885867424686243),(1470,4706083584322330994628697533776004),(1471,3416421),(1472,869292046204256390),(1474,7121294495598011400220),(1475,619039539629533453917983555628),(1476,8301994199407341633693),(1477,1098999269653364869),(1478,11363757329598632009764),(1479,1103508916728684713),(1481,105015240040582),(1482,1396149973036736550),(1483,314474553411886577410468462652),(1484,8560018913614342701188),(1485,4949487365123709569252557483049116),(1486,11437445230550093021225),(1487,127008962699430),(1488,1044961022799683748),(1489,1387141124380270633),(1490,7708197100478522779962659396091940),(1491,852023),(1492,843877),(1493,1148522920622030982),(1494,9003056068993060470917),(1496,128655344099495),(1497,127008023134358),(1498,9408902456312050704557),(1499,57430913249740898260172950),(1500,140202833797280),(1501,1148553159608295574),(1502,1148522920890466438),(1503,11806479192865353621549),(1504,2398342471100536193044),(1505,19647258416743740181053460),(1506,8302034749398522790045),(1507,138003474981069),(1508,14093884498192558989367),(1509,1603340847884836900),(1512,8707705475438841536675),(1513,117659958427673),(1514,9076667381809868628118),(1515,8560118009301034098824),(1516,1148524020670529670),(1517,14130777986340447854637),(1520,71334187369106840803901597),(1521,9224227823600461521050),(1522,1153051260939010217),(1523,73753182900152593737392292),(1524,1040434329870999715),(1525,1130533264211386532),(1526,17047535735),(1527,32644797613767974040444964),(1528,11806208975238779346969),(1529,17047142519),(1530,11806208975238712238105),(1531,968375087236694163),(1532,1099008066954502308),(1533,574470677007600956211587235973),(1534,8523251547150365376681),(1535,1153051262549860528),(1537,4612235504314728464413),(1538,881479806750249127858311807012),(1539,9445602261634255159359),(1540,1873533183275270176),(1541,1153051258791469201),(1542,309521886043808464729033637924),(1543,309517654655852345188011106340),(1544,9261121310098747441318),(1545,1711436585125814331),(1546,9003024534998502252701),(1547,73752924564648225502560390),(1549,1098999269787607188),(1550,1112523263144796356),(1551,11437512780696078565398),(1552,1387144423317872660),(1553,1711498158918041660),(1554,9002853380617992962196),(1555,9445800448059164459184),(1556,139652339056665),(1557,7121289988698977632404),(1558,14020097521897922068509),(1559,574459795199453369606232850566),(1560,148569429399764337084931948552),(1561,77078245471474781429055651),(1562,1148545463832297670),(1563,9445881521098995540151),(1564,14093884498194169839678),(1565,8560118009301034123409),(1566,101166412513425),(1567,631421359829687645951894233222),(1569,340323245631296215656538201988285179773090),(1570,56826413396899792099238028),(1572,75566866754954021060403378),(1573,1040488),(1574,1108003719927218271),(1575,8377244297794979301006968348926005),(1576,7932955736791659724959),(1577,9445602264933326987424),(1578,140203236565190),(1579,1108007568553951255),(1580,1071984270166999255),(1581,1026943871617933408),(1582,1148547113166889158),(1583,12885598272),(1584,77378373745326065670398086),(1585,9445881512850846253229),(1586,1711437685778513980),(1587,851212218900250648),(1588,69218567184781239748165772),(1589,11363464595622852927529),(1591,1108007019066613958),(1592,14094388937636923261046),(1593,1026913077574344741),(1594,37783433282875301598502932),(1595,309517654655852345188011122724),(1596,1753173),(1597,1053962173263740972),(1598,995415378645057565),(1599,77380661308240884541923462),(1600,1153061707843240112),(1601,1071986468787331217),(1602,1445724207111176252),(1603,9445777922363506565265),(1604,1044961020786090153),(1605,9408902454662783312048),(1606,1148544911861538985),(1607,75566940623001156505100451),(1608,1044961020786090148),(1609,1035933474257084469),(1610,1153052361323290800),(1611,128657491853336),(1612,1153061708850094270),(1613,8670825501388973645981),(1614,8670825501389309190301),(1615,14228570166),(1616,97318390186118),(1617,309517654655852327595355291684),(1619,127008962683053),(1620,7919673385),(1621,3144083010451462239192467322085426),(1622,71939609518613187676946601),(1623,6778445865),(1624,1026937274548166740),(1625,77378373745326066475729030),(1626,869290396399935622),(1629,631414406587574302241830600838),(1630,77077322904561674620371104),(1631,633883637574137179581516587142),(1632,1071984270166966487),(1633,815240603533221972),(1634,9002857885867424719011),(1635,8523359636839957029022),(1636,274854729019061305799199555590),(1637,2398355981899552628777),(1638,1053962173263806516),(1641,8412679162495584509989),(1643,1053962173263822902),(1644,74356833941526190629372053),(1645,633902378359595158536289648774),(1646,119688341966159519812812806),(1647,4685765761137155244052),(1648,8560320691625230835845),(1649,11806488200064876650521),(1650,1099008066954502349),(1651,532372554352735999789439778950),(1652,1103508359388889140),(1653,1053962173263708200),(1654,8117414155484147122321),(1655,14093884496544901898271),(1656,1153052360450637993),(1657,1044961019779457187),(1658,11806208974139200626713),(1659,619044377583409274917980520580),(1660,73751559392992931148497044),(1661,9002880406064719110292),(1663,1040434330542137494),(1664,1071984270166646947),(1665,77378373727307819138678941),(1666,9002880406064719110308),(1667,9408663734191960432790),(1668,123709823656096),(1669,1044961020786155693),(1670,792376530320781445275872280607),(1671,128657491853436),(1672,12214665240),(1673,6936800029964013740180),(1674,123315045777652445849600045),(1675,14228095001),(1676,1736828),(1677,9003074083389556687011),(1678,119686534126683053747281926),(1679,564532698138107373520033136656),(1680,633883637795520632512018882694),(1681,8264956585624875040796),(1683,1157550457016320096),(1684,130857387352227),(1685,554629177676250378731163729936),(1686,115457101795695841518247991),(1687,15772475607),(1689,71333560125764589394886819),(1690,609136625549358428175966994597),(1691,13134644787066249257001),(1692,9445602261634590810272),(1693,8744815141316914987162),(1694,77077581321130277935513686),(1695,38552257109175075691612413278441349170),(1697,1040454672580345942),(1698,124808865546388),(1699,14094388902452215595102),(1701,1044961021926867092),(1702,1153061708313116735),(1703,1950140556294660132),(1704,9445804952208547569861),(1705,8154415749262129758261),(1707,119989614136321549866778630),(1708,1387141124380139545),(1709,138003005153428),(1710,1053967671761666148),(1711,1031448024156119197),(1712,127558449922184),(1713,100066363891858),(1714,9002853382267797348521),(1717,11363649242107861958661),(1718,1062970472097415308),(1719,1445724208050831420),(1720,11806353092076122857503),(1721,102266796204086),(1723,1098999269653110932),(1724,66498779337635443300679812),(1725,8707908163812835106949),(1726,25691961333322227715874838),(1728,106389051217826614904102941),(1730,1098999269787607236),(1731,100066162565269),(1732,9076766473646994014357),(1733,63473212966842433501781209536843579458),(1734,74356870952116174965629074),(1735,11806479192865823391789),(1736,38388006945207401595723808),(1737,1711489362825265212),(1738,465521676315952699018382164108),(1740,21103644591356310488466182758950109190),(1741,887299847174111366),(1742,1711436583984922653),(1744,8052879221495280078494403244793862),(1745,948335822426856595646787330108),(1746,63144577386120550896776992256707436594),(1747,3568263527607189239452275158109090302256349190),(1748,9445881521098727104687),(1749,1711436584387829820),(1750,314474552747727231760135004205),(1751,8264983616569360810080),(1752,2150173131190039546541596897460252),(1753,1387141674270367780),(1754,1711436585058664493),(1755,7919689769),(1756,843817),(1757,1153061709118496927),(1759,1711436585059000380),(1760,633902378359356468307539976326),(1761,8523427204578195865762),(1762,1071984269764075696),(1764,7564011842069960360093),(1765,1108014716520554662),(1766,8560158544446459527332),(1767,9408668240540568248489),(1768,125908511531101),(1769,8782597818727640525625098340900870),(1770,93091641996845834123518002),(1771,1148541614467727558),(1772,10883930309550351187974),(1775,7859128224800969097373),(1776,819750800968704165),(1777,1441256888481579040),(1778,9445881521099733975103),(1779,7010591510958125113494),(1780,138002401026172),(1781,116551789551637),(1782,5172623585253829603194682287136902),(1783,1153061708313092311),(1784,1026937276964839561),(1788,6789185538380017156230),(1789,8634085154322931490912),(1790,1144045712898310318),(1794,1148555360443310255),(1795,77378373745328265700499632),(1796,8707894651364685750405),(1797,114910240514180),(1799,982944340424173133789904551940),(1801,14020097521898190544941),(1802,9371761233896812986494),(1803,9445777915215808602288),(1804,1031425481550143621),(1806,8560118009301034123397),(1807,116559507161113),(1809,1607853793696514108),(1810,6789163017082942587014),(1811,64383085249239957564981382),(1812,633902378359595186578265948374),(1813,9445881518900173562039),(1814,77380624446287282980651182),(1815,105565196361752),(1816,9076626847213796245663),(1817,66497819940297229112336524),(1818,9076870068535265927331),(1819,64079451742694310860136532),(1820,66196547783655892404306060),(1821,9076640358562769789097),(1822,75566940623001156505264311),(1823,633902377953672231466661314705),(1824,73751264213560905203613829),(1825,75564874335441879278411949),(1826,130306759041148),(1827,9445881513402212679855),(1828,9445777922363506663600),(1829,14020088505352818630716),(1830,8412535022569436749887),(1831,9371972910221762240575),(1832,25994783057009696403808272),(1833,9408938480159858057399),(1834,8080529691580627828893),(1835,56826413392396192471875724),(1836,1099007517265797284),(1838,8375632551966338752644),(1839,140203236540614),(1840,9408870918461617520724),(1841,123159530176537),(1842,1153061708178972880),(1845,123156577443936),(1846,810733704968315012),(1847,1153061707842977937),(1848,119686534126683053747314694),(1849,1053968771273293926),(1851,1148555359436677303),(1852,8634058123378244501636),(1853,1053968221517553861),(1855,126458870415385),(1856,579421832369809290518511001762),(1857,8560298178028429164700),(1860,1053965472738410592),(1861,1053962173935091798),(1862,15302344762),(1863,11806208974138261184544),(1864,1012658528587207463445446500358),(1865,4237577169921246848400250581401117624841248774),(1866,40545997596711317330201726901575368800),(1868,9003069581441411424420),(1869,435577381976939552254095751695084300730374),(1870,8264956589474239889504),(1872,73752998414692509457752198),(1873,125908376912020),(1874,125908377288852),(1875,125355600699432),(1876,1031448573777313897),(1877,11806208965891655467037),(1878,98967321632820),(1879,116559507677268),(1880,954855487898968148),(1881,117661972045908),(1882,125908377272518),(1883,1703885830812074789711195846787076),(1884,837769594772398143),(1885,11806479192865823367209),(1886,93696104951668803683893295),(1887,8486533697737938059366),(1888,66499000599488434414002324),(1889,6899897530218219479124),(1890,619035913036677177452637946002),(1891,1062977070777532549),(1892,340323245631296217470554183760229428584610),(1893,4686035998006323953693),(1894,11806479210458210877469),(1895,1026943871618039904),(1896,815242252061605928),(1897,11806353092076256993309),(1898,4706086070781728003655163123613830),(1899,4612235504314862706717),(1901,38388006913682203868504096),(1902,34714232175998011382568290275386300969195655241734),(1903,64878501732389),(1904,1736801),(1907,815244452360765464),(1908,1144045712696983723),(1909,1603406818917769252),(1910,9224227824150620053674),(1911,9002857885317668872340),(1912,66800715545551981398753420),(1913,1724947384947802204),(1915,122060220588179),(1918,959369537316626589),(1919,1603411766384828452),(1922,70124486763723117422739619),(1924,73752592523266992083542150),(1925,9002853380617992831109),(1926,968374536876777616),(1927,1387141674135879699),(1929,8523677751),(1930,73752592523266993358651526),(1932,9002853380617993003156),(1933,126459139874987),(1934,69520134439794206617665638),(1935,8523251546600475345065),(1937,8265100700813488201824),(1938,66797837569685926455951396),(1939,66498779238544706290942085),(1940,8449451058406706356308),(1942,2211045119104011747347490360803356),(1943,517250301749798462151743692890155155562524),(1944,1010196855010560369844457848877),(1947,2576059157957259742355770350632966),(1948,6973684503756694421532),(1950,1044961021927145640),(1951,11363649245956354154516)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2459456 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe4c1a18a231ce1 0x11e42c68941177e 0x2cbc44d897700aa 0x242c48b8d2f15ae) (w 0x17cc3e28c9712be 0x24942e985ed0bea 0xb2434388a312e2 0x295a02ac7ab086e)) (q (w 0x15fc2b085650992 0x1545cb43438b02 0x215c36983430ba6 0x228c3c184370f0e) (w 0x8845c440558f56 0x100c202896312be 0x25ec35a896100aa 0xf144b2897f125e))) (q (q (w 0x1e1c45187a70d5a 0x3c5202ac9670592 0x1e7c2b0877d069e 0x23bc1d88e26878b) (w 0x16363c189270b02 0xb8c05981bb1991 0x1b3444d847708f2 0x17cc3e28c97122e)) (q (w 0x1b4c2c685d30bda 0x25c4492870d1a02 0x1e9c35687ab00aa 0xb243c38687080a) (w 0x40476848579146 0x9941d882550502 0x17a4477858d0b7e 0x319418181bb0ba6)))) (q (q (q (w 0x2b9423b84791b3a 0x1f3c491891d1136 0x24943d386ad10ae 0x228c3c3897112da) (w 0x215e20287ab00aa 0xd2c78f88ef0f4d 0x1e1c02a88570852 0x1bf45a7492f9146)) (q (w 0x1e9c4bd85770d5a 0x19643dd84ad0efa 0x24bc2f685f3192e 0x10c478f896912c2) (w 0xb243c388570852 0xd2c45187830f42 0x16343d3485780aa 0x215c4af81070bea))) (q (q (w 0x15445182c90f0e 0x228c49385088b1b 0x28f45f4893290af 0x1f34218860512d2) (w 0x2fec59781cd0e1a 0xc944398b130e8e 0x384c333896301ce 0x25b4492847d0dd6)) (q (w 0x1eac3c3892712e2 0x325c2b185531c5e 0x104237815d050e 0x954356885712f6) (w 0x259462588ef00aa 0x228c164897f0b1a 0x1bc407988a881cf 0x3012079c6670dda))))) (q (q (q (q (w 0xdb41b280e30eb2 0xf0c45e857e925f 0x33fc0aa80a4917b 0x42c57680d512d2) (w 0xa0c03188bd01c6 0x83c4b1832517f6 0x2d2c079892f03fa 0x16c448b89111626)) (q (w 0x1041438c9701ce 0x24940ae885712f6 0x1e84493897112da 0x25fc2c68e2f12ca) (w 0x23bc12a86ad08de 0x15445182c91896 0x2b94432836c8083 0x1f34491891d1626))) (q (q (w 0x154c5568bc50c0a 0x249c284897b0e3a 0x38bc4b287ab0f0e 0x38c237897f0b1a) (w 0x257c4688e350e1a 0x1ab402a87a10082 0x228c1648c4b11de 0x60c165828281cf)) (q (w 0x258c2e78733030a 0x2ab403e8bc516aa 0x25ec38a871d192e 0x142445e84c109be) (w 0xf0c2bf86a70d46 0x954020895f01ce 0x249c62586ad11de 0x1543d082c91146)))) (q (q (q (w 0x25fc2c68e2f12ca 0x95447c404188de 0x245c6e989610f4e 0x174c2fa87c512be) (w 0x16344b28e2f0082 0x25b4492897f0f56 0xb243c3846f12e2 0x258a020c0551146)) (q (w 0x1eec3be40558132 0x39e2ab874a80fb 0x3ce3d686ed0f81 0x22d20aac0d707b9) (w 0x155c7164183869e 0xf8a060c0c1012e 0x26a143c3dd0586 0x2632164cb7f15ca))) (q (q (w 0x38aa165c6150fde 0x1ec458345098e36 0x1cce3d98d2c8b1b 0x328c56587591819) (w 0x12cc25b857c8f5b 0x144c00d80110032 0x3745a981508a27 0x275c55c89d890af)) (q (w 0x1c8e3da872290cb 0x22d626484c11cf1 0x307245ec0d51ac5 0x2e0460348ef8ebe) (w 0x192430286170fa2 0x2f6471f8c828fa3 0x79c00448f98fe6 0x14540b487cf019e)))))) (q (q (q (q (q (w 0xb9c015844100b6 0x106020897c8013 0xe641ca819d0235 0xb1e37982c68237) (w 0x5a409e813f1599 0x34da09ec7b30792 0xd745fe413f858e 0x14a426a42c78d82)) (q (w 0x1b24763403d807a 0x53c3b0843e89ab 0x159459b825f0832 0x3743d3425f86b6) (w 0x175c27f88a8887f 0x37476f45299b6a 0x24ce3298be68d83 0x3c3a4a0c5b5160d))) (q (q (w 0x16b44b540e581ca 0xd6c0a7899692bb 0x14fe362853e930b 0x265e5bf8ae51749) (w 0x2a124d7cd571b41 0x16ac53d85a51abe 0x174c0958a849423 0x16ac53d883f0b4a)) (q (w 0x2e6a41fc1c101d6 0xcfc2f98a238bda 0x1e8c2b0812b098e 0xd4c3bf85a5150a) (w 0x20fc21b8a0b147b 0x28444ce855b1442 0x20fe2d58a7b06be 0x1ad4508c43f13e5)))) (q (q (q (w 0x266c3d34a419526 0x162a529c99d022a 0x2be45f6899b0fde 0x1ad42378a5302ba) (w 0x22522c5ca411526 0x1ad41038eab0592 0xb2c2a742c9880a 0x1e145f6899b0c2a)) (q (w 0x2a4c35a858b0f4e 0x16b454685ab14f6 0x81c04d42cb92fa 0x1222a7cae516fe) (w 0x9ac137819305d2 0x64e42e889b08ee 0xba63e28f310f85 0x422c5c93b1a35))) (q (q (w 0x2a4a49dc6fd0e06 0x1eec7394a41905e 0x16ac02e4a538f7a 0xcd2556c56d00bb) (w 0x2a6c5568a3503b6 0x2ac62b685ef0f6e 0x1d0c55687f51469 0x1ed437e86e11536)) (q (w 0x2a342a98ab11ce6 0x1ea460185a7133a 0x294c510833b0d5a 0x1dc452087610c06) (w 0x34fc5d046e1887e 0xcec1f986e114f6 0x1ab43018a531442 0x1d843b88a41087e))))) (q (q (q (q (w 0x1ed473946e18f52 0x3745a94a418f6e 0x24442b587c4955b 0x1ea43b98761157e) (w 0x4e40558e508ad7 0xb8421b817102d6 0x160c23f847901c6 0x25f42c485610382)) (q (w 0x3584274805909ba 0x12ca558c55314d2 0x1e8c77b877d0cba 0x282c529863306a6) (w 0x10dc51084c90fd6 0x11e46718ab10606 0x226c40b884908fe 0x39cc4ce89170382))) (q (q (w 0x17cc2f685f50f8a 0x29ec2b089570ba6 0x1b2c2a987ab0b56 0x1eac2058c748c67) (w 0x17d44ce8a9901d6 0x25044024ab18ba6 0x31943d386f10cc6 0x2afc4888dbf0f86)) (q (w 0xce43c68ac510e6 0x1fbc38c46638f56 0x6840cf83969283 0x36743788d8b1676) (w 0x2cbc4888dbf08fa 0x198c4398abf15ae 0x1e345348a4f158a 0x34220d0c7ab0672)))) (q (q (q (w 0x324c4ce81db0bea 0x2a6c0d08ac98816 0x2a642b685891282 0x250631389f31526) (w 0x2a62565c0791e4d 0x23843e14ac99592 0x86c46148e18792 0x16ac4be4acd845a)) (q (w 0x12c2569ca7b159f 0xb7c05982671bb2 0x11e41ca83c71a1a 0x226c443888f1402) (w 0x12c621583410f1a 0x2acc0e78d9d0b7d 0x2cc09881910c5a 0x280423c82df04ce))) (q (q (w 0xfb43e187c50a32 0x1e341ca83970f62 0x2da56cc42b0682 0x412482670a8a) (w 0x57c0b2884f1166 0x2b0c42f8b3d15ce 0xb940f486d11656 0xf1c0cb80d30b6e)) (q (w 0x224c44c88890792 0xd041cb839515b2 0x1f0c3e285190856 0x1e343d384b1122e) (w 0x201205bc7b107da 0x16dc368862d02be 0x224c1e483c708f2 0x2dc4408ad7104a))))))) (q (q (q (q (q (q (w 0x245c3e287c30a32 0xd043c687a70962 0x5963d883ed0856 0x29a45278955159e) (w 0x1fbc0e68a9a83d3 0x11fa124cb550aa6 0x289a133c1c707fa 0x16f472980db1e36)) (q (w 0x230c58a85650846 0x8a41108217044e 0xb961d880750f06 0x101416586331379) (w 0x16042c1899d098e 0x16945428561022a 0x1e0c54d817d151a 0x15164be8a99146a))) (q (q (w 0x16f65f68ebf15f1 0x213e2d285971509 0x195c44ccea90f4d 0x2fb44de85bd0596) (w 0x28d42a281091186 0x47c3d18e308b7b 0x85c12685a5150a 0x230c4be85bd0762)) (q (w 0xd2c4ab85450212 0x18cc542454595a6 0x1e0c54c85a50686 0xf9451a85ab14f6) (w 0x2a3457c89bd1dde 0x5c54d8bed02fa 0x16ac53d81010f06 0x1594472854512fa)))) (q (q (q (w 0x16ac53d87830202 0x39ea2a2c54512fa 0x16f62c085830bda 0x266c44c46339182) (w 0x1ddc2b2856102de 0x15f42668a4082df 0x230c32b82c10efa 0x230431981090202)) (q (w 0x2a341a5895702de 0x1e0c2a2879d02fa 0x18c1ce842282df 0x93465d88611c62) (w 0x42408088c30f2e 0x373c1728381070a 0x5bc16589bd0762 0xd2c4ab878300ea))) (q (q (w 0x2b4c2a2879d146a 0x137c27180ca82df 0x2ccc43f8483090a 0x32a2065c7a3074e) (w 0x15444de82e597da 0x3afc6cd8a93042e 0x149404180cb0246 0x160c2c0841b0086)) (q (w 0xd2c4ab8cfb070a 0x142c3c187a3075e 0x26f2021c56102de 0x2a4c62586b505d6) (w 0xdf40928957098e 0x7dc3be40838086 0x2a6c2298a4103f2 0x1e8c0b7834b0106))))) (q (q (q (q (w 0x40446185610f06 0x20e26080430212 0x2a4c065c2070385 0x14ac2f98953151a) (w 0x7dc4de877d1482 0x255422981f91196 0xebc1a58a69149e 0x15843c1897d0f46)) (q (w 0x38c0b7850b133a 0x42408088c303ca 0x120e65489bc8387 0x1df437381fb049a) (w 0x16b454682c10cba 0x171c36d8e72899b 0x195c68d877d0a56 0x70c5f684cd1526))) (q (q (w 0x2a644ec80831b0a 0x103c20d837d1442 0x1e0c4be87a30696 0x404461816f0ac2) (w 0xb92041c0430212 0x7bc4de8a9308a6 0xd2c1c08b7b16be 0x5bc3c187a3075e)) (q (w 0x10c08481011186 0x173415586228387 0x12140fb8a9b0efa 0x1144229887f090e) (w 0xea42cb87b10852 0x20c5108a99074e 0x230c0e183e5081e 0x255c02181090202)))) (q (q (q (w 0x1e8c0b783af0696 0x230a021c5610f06 0x10c34a40838212 0xc7c57b404392fa) (w 0x25f20b7c49f0942 0x10e0218a850b4a 0x129c25084511701 0x2a4c10b84828387)) (q (w 0xe0c01f8ebf1186 0x1e543ba87610702 0x2b4a0f7c0430f72 0x213a0f7c1ef162a) (w 0xaae3b487730c76 0x29ec15585a91519 0x10c45e8b1512fa 0xaae3ba87610706))) (q (q (w 0x267405185a914f5 0x29a452789550196 0x38c3fa8a8d12fa 0x85c051c9bd1532) (w 0x230c54989d903ca 0x127c1558ebf159a 0x7bc5108381007e 0xaae3ba87610706)) (q (w 0x2a4c4ec81e50579 0x2c5475f8acd1186 0x2a342f085a914f6 0x25540e881d5133a) (w 0x6e40fe8a69149e 0x255c19789bd101a 0xe041c1803f01c6 0x2a644be87610eea)))))) (q (q (q (q (q (w 0xaae0f78a210556 0x85c4ec80a31525 0x251c0f2821b043e 0x1dd43b083830702) (w 0x1fd454640a39442 0x2a6415ec0cb0437 0x25f454989d903ca 0x2c5475f8acd1186)) (q (w 0x29a4527895515a6 0xe041c1803f01c6 0x28c51087750ec2 0x28c19789bc8147) (w 0x7bc15584a1093a 0x7be084837e8147 0x1e0c5bd88c3044e 0x255415e42ab962a))) (q (q (w 0x2a640f28a69149e 0x32c0b78a8c857b 0xf6c51082bd1532 0xe0454989d903da) (w 0x7941a78b5f198a 0x41c461899d12fa 0x255c4aa80e30212 0x1e0c0518a69149e)) (q (w 0x28e15589bd162a 0x1dec1a78d9b0b05 0x2c54051837f0706 0x127a051c9570f06) (w 0x28c34a40cb863e 0xaac24140a392fa 0x113454d416f94f6 0x7963d887ab1442)))) (q (q (q (w 0x371425382ff15ed 0xcbc2d38a8d0fea 0x28c3d389570d5a 0x120c0218a0b0f1a) (w 0x28e0218a0b0f1a 0x5ba041c08306fd 0x10c505878d0146 0x2c5475f80828147)) (q (w 0x2a4c569808396be 0x169454240a38146 0x2ee4371834882df 0x2444858b468557) (w 0x1ec422087a70d6a 0xaac54d42bd8f1a 0xf944ab816f057a 0x288454c841b13b2))) (q (q (w 0x10c50580a3081e 0x30fc15487e88557 0x1da437e87170dd2 0x35e431985bd0ed6) (w 0x3afc10f82330aca 0x106c4ab899106e2 0x39ca154c7f50146 0x2b8c38186fd0c22)) (q (w 0x255c2428bd911f2 0x1cb449b42e58fea 0x191432087e9092e 0x1bf473943718fea) (w 0x186440687fb0e06 0x255c17283710c22 0xb0437e868285cb 0x230c32b82e50af6))))) (q (q (q (q (w 0xaa41be81090202 0x33a454986950146 0xaa61af8a8d0556 0xcc1b9866f00c9) (w 0x131c6b085830182 0x2a1453d85610d8a 0x33a415485a50b56 0x2a343fa82ab1526)) (q (w 0x16b4051835f12ae 0x1fcc45f40a392fa 0x1ea43d581e51536 0x17cc2f68e7283cb) (w 0x23cc1ed8f150542 0xaa61a6878312ae 0xaae52985f3178d 0x39ca154c5610552))) (q (q (w 0xde42f985ed1cb2 0x1ad45498c170256 0xed44de8ba70d5a 0x16ac53d89570f06) (w 0x282c4be85a5150a 0x1faa172c0a30086 0x34245d385ed0d5a 0x154c17284930922)) (q (w 0x10c50585ab14f6 0x28e3fa80a312fa 0x39fa172c5531d69 0x2cfa051c97d0146) (w 0xd445b343718f66 0x120e362815086e7 0x282c51081e91531 0x7a60518a350086)))) (q (q (q (w 0xac476d804f1535 0x28c51a80431416 0xb04124448584ca 0xa7c44d8b6d0176) (w 0xaa42148479188a 0x10140ae817d151a 0x169454287a70d5a 0x424461829d064a)) (q (w 0x88420b8783184a 0x2a4c0e0848513b2 0x255c0f4834d0cde 0x28d40218a0b0f1a) (w 0x12144ec84150146 0xd343378a930382 0x28c51a895703d2 0x39620f4cad312fa))) (q (q (w 0x17b42c18e7306fa 0x272c36284c70be6 0x20c2d28a850ac2 0x25f41dd85ab14f6) (w 0x7a44de82cb0f02 0x2a340518a350086 0x4540b7404382fa 0x2a344be85ab14f6)) (q (w 0x2a64021899d02fa 0x2acc0ff88068087 0x28e19d83cc8107 0x123414c817305a9) (w 0x37f46054115996a 0x155c04b86cb0e96 0x7a642a818482e7 0x7fe06e893d0f4d)))))))) (q (q (q (q (q (q (q (w 0x2622048c4410121 0x2bfa124c79b17b2 0x112a154cc0f101e 0xb0625084a70666) (w 0x75c65a844b0195 0xd92065c4130582 0x3c72165c33b07e6 0xf3604c81851596)) (q (w 0x22e08280ff0115 0x129c25083270895 0xc261848528864f 0xf32040c1530101) (w 0x5f410d43cd8832 0x38ec3d1816e8437 0x5f4546895715ee 0x288419c8a0b12fa))) (q (q (w 0x314c02189f30676 0xcec5058a21088e 0x86c02189f30672 0x38ec57b8c52890b) (w 0x5f45468957088e 0x169454287a30436 0x1ecc3e8449192fa 0x32f443f8a9b0aaa)) (q (w 0x27cc06e8957094a 0x125e0be8a8d0086 0x2a340928617109d 0x169454287a302fa) (w 0x387446144cd92fa 0x113c12888a51196 0x13345c0849715ee 0x255c3d184911442)))) (q (q (q (w 0x158410d817d151a 0x2b4c4be85a5150a 0x364c09544918d5a 0x282c54c894103ca) (w 0x244454287a70922 0x21cc55f85a5165e 0x2a3406e848506ce 0x10c4f9897d02fa)) (q (w 0x2e045be41e595a6 0x132427284e70c2e 0x192c3228a85098e 0x10c4ab85a50afe) (w 0x2b4c4be817d151a 0x26740ed85f50436 0x2a340f280e301d6 0x10c4f9897d02fa))) (q (q (w 0x76c68141e595a6 0x25046e88aee890b 0x1e9c2488a0b1532 0x21cc2d28b2f150a) (w 0x3ac56980dd1ab2 0x7941908485133a 0x25f40be8a8d0436 0x112a242c04313e6)) (q (w 0x1044253849f03ba 0x79419084851442 0x86c0be8a8d12ae 0x2a3402189f31592) (w 0xb9a0f2cad302fa 0x7245598889165e 0x33d45158477127a 0x66c21887a71526))))) (q (q (q (q (w 0x3745348955107e 0xcec4be817d151a 0x66e3d8804313e6 0x1fbc0b7c71902dd) (w 0x66c54d897d0437 0x2b4c0be8a8d1592 0x28d454c804313e6 0x2a6a173c26503ca)) (q (w 0x121641f821b8436 0x27cc4be817d151a 0xdac54944918086 0xcec3d882e70922) (w 0x2b4c0be8a8d1592 0x28d454c804313e6 0x17d44ce42e783ca 0x2a341b6892f01d6))) (q (q (w 0x10c4f9897d02fa 0x4e40ce811c86d7 0x3ac0e08ac508f2 0x97c461449781ca) (w 0x125c4ce808b0132 0xc94144805900c2 0x83c3fe89d9105a 0xdac0fe82110406)) (q (w 0x205c5a580e50b4a 0x2444356889b1626 0x25543e187a7122e 0x25f406e8a4f12ae) (w 0x2b4c0be8a8d1592 0x28d454c804313e6 0x1861738a2103ca 0x38cc4c2807b14a5)))) (q (q (q (w 0x10641e6886f1186 0x255c2fa808b0132 0xdb212fc17d151a 0xa2607580dd1dbe) (w 0xd240428b3b1535 0x16944388a850626 0x367417085d310be 0x244423c847f0f8a)) (q (w 0x21cc55f8b2f112e 0x97c4ce81c10512 0x1bcc37689d9064a 0x293c03086eb0de2) (w 0x9944be80dd14d2 0x2b4c0be8a8d1592 0x28d454c804313e6 0x1861738a2103ca))) (q (q (w 0x25f403087ab0435 0x2a64569817d151a 0x1842428a9280c3 0x2a640f28a3512fa) (w 0x2b4c0be8a8d1592 0x2842030c04313e6 0x2a4c35a80858086 0x39ca030c061137a)) (q (w 0x36142f985ed161a 0x1ab417284c709ba 0x1840be8a8d010a 0x25f434a80610efe) (w 0x5f46848a8c80c3 0x29ec0b7897c83cb 0x5f454687f5159e 0x86e17f872682df)))))) (q (q (q (q (q (w 0x21451e86b51525 0xecc57789bd1442 0x2a644ce8a0b01d6 0x27cc2e985f51562) (w 0x25f40be8a8d0086 0x2a6c5678a7b00c2 0x144ec42e782de 0x35641b68a21040a)) (q (w 0x10c4f9897d01d6 0x1bac3568390800b 0x2afc48887c3010a 0x2b243d586e1000a) (w 0x27cc1d989bd1532 0x2a6c5678a7b0086 0x255c57b849302de 0x76c4ce80610932))) (q (q (w 0x5f454682e703ca 0x15844e58a92800b 0x102c2d28a850342 0x3ac5678a7b02fa) (w 0x2a6402189f312fa 0x76c4ce80051416 0x5bc54d82e703ca 0x2e1a002c17d151a)) (q (w 0x97c0ec870714a6 0xef41588325079a 0x1840218005076e 0x29ec0be8a8d0bea) (w 0x31fa042c3bf159e 0xb5c0b7ca9b0fde 0x29a4527895712aa 0x29ec4be817d151a)))) (q (q (q (w 0x28d403083bd159e 0x68602189f3000a 0x2a344ab819b02dd 0x9945678a7b02fa) (w 0x28d41ff8061077a 0x68402189f3000a 0x2884045808482df 0x29ec0d089d902de)) (q (w 0x12445494085959e 0xffc5678a7b010a 0x10c4f98005146a 0x2b3c2488a7a810b) (w 0x27cc0028a3507fe 0x5cc55d408b8086 0x13345b285530d96 0xedc1de89570e32))) (q (q (w 0x15840be8a8d00c2 0x1404285a5150a 0x2b3c53d804312fa 0x2c9c151864282df) (w 0xa641d683e30246 0x77c052825108b2 0x30220cdc3530f46 0xdb46ab821319ba)) (q (w 0x70407583ff01ca 0x73479b847e8343 0x68455f8b13112e 0x1b2c155819b014e) (w 0x13344ec8b650aa6 0x2a6c66f82d71442 0x2a142b0816f0fde 0x7040458a930b4a))))) (q (q (q (q (w 0xffc042899d01d6 0x29a4527895712aa 0x25f40be8a8d01ba 0x28d45678a7b13e6) (w 0x141de8265076e 0x1654c804300c2 0xaa2021c3191c8d 0x83c22140618de6)) (q (w 0x22e0748308810b 0x5be4a585a5124d 0x14c599417d8f46 0x16ac469419b80ae) (w 0x54009800b0336 0x24d40be816f124e 0x169c5a2894e82df 0x5f6356805700a2))) (q (q (w 0x14602b80511611 0x4c469817d0f4d 0x5bc3c680150016 0x14479e86b682fb) (w 0x5400580130d5a 0x15845d987a700ae 0x2c029801314ae 0x5f40b7878d002a)) (q (w 0x5400580131492 0x4e0778d6a8017 0xf4200ac6fd0e85 0x14619c8afb041e) (w 0x14e1a6840f0df1 0x1202bc6870f49 0x2a9c002416f8d72 0x66e343826082fb)))) (q (q (q (w 0x13720d0c6870e4d 0x194c00241e58d0e 0x97e32c80048427 0x12130c6990009) (w 0x1c6c00242a98d36 0xb9e35080048557 0x12184c6a70009 0x1a9400243138d46)) (q (w 0x98e34382628693 0x121b5c687120d 0x1e8400243918d7e 0xef63618004875b) (w 0x121e6c79f0009 0x1a7c00243d18f32 0x95612a800487c7 0x12221c65b0009))) (q (q (w 0x1c5400244598d2e 0x12463908004890b 0x1224bc71d0009 0x964002449989b6) (w 0x93e127800484b3 0x12129c2530009 0x2ecc002425b84b6 0x136e5cf8004899b)) (q (w 0x1215dc2bb0009 0x30d400244dd95d6 0x139e422800489cb 0x12285cc330009) (w 0x32b400245459902 0x15ee62e80048aa3 0x122d4cd010009 0x322c00246339a52))))))) (q (q (q (q (q (q (w 0x194e5fc80048c77 0x1232ccce50009 0x1654002465b9a86 0x197662a80048b2b) (w 0x12341cdbb0009 0x34bc00246959b96 0x1a666e180048d2f 0x121efc3df0009)) (q (w 0x200c002469b98b2 0x1a8658d80048d3f 0x12179c68705e5 0x36a400246a3906e) (w 0x1a9e35480048d4b 0x12354caaf0009 0x1a2400246b797d2 0x1ae658280048d13))) (q (q (w 0x1218dc31b0009 0x331c00246bf994e 0x1b865c780048d87 0x12371cb230009) (w 0x397c00246e79cee 0x1c5673280048df3 0x1238ccb4f0009 0xd74002471b9cde)) (q (w 0x1c765da800486bb 0x12390cb290009 0x1a1c0f947279a6a 0x14ee29d800483e7) (w 0x1235ec6bd0009 0x3c7c002476997fa 0x1e5e71a80048f2b 0x123ccccc10009)))) (q (q (q (w 0x3234002479f9d42 0x1e966f680048f43 0x12392c7250009 0x1a1c43246778cee) (w 0x1c2e38580048fa3 0x12188c3110009 0xb1c00245478a8e 0xf161e28004858f)) (q (w 0x123fdc9190009 0x142400247fd9266 0x30634380c0800b 0x5ca284c6871dd1) (w 0x1a1c10d41738d0e 0x1c7c22a87e88437 0x200e6c685988d0f 0x1d7c59b810b0b05))) (q (q (w 0x12cc25b84b51006 0x102c562480f8016 0x42a41bc0eb105b 0x12dc3bf85bd166e) (w 0x295a2dec00b0a1e 0x12dc25a8a491bae 0x1b84407483f8016 0x292452b86af0a26)) (q (w 0x140c286850f0f4e 0x3741af85ab11a6 0x57479648458016 0x15fc456810b08fa) (w 0x12a425985ad107e 0x2c2e988d31116 0xc8c2aa847a909f 0x228400f814103b2))))) (q (q (q (q (w 0x143c6108f3f142e 0x2c3b085030a1a 0x211435a88a08283 0x29242de88b70f4e) (w 0xd7c2d588d30ba6 0x1884354447b81ba 0x20fc35685bd115a 0x2cbc3d38a4914ae)) (q (w 0x12e423d87c51216 0xd7c2d588d3096e 0x2c3d783ff01ba 0x24446df884e88f7) (w 0xb5c4488141157e 0x22b4071810b116e 0x144c2bf8b21101e 0x174c5248a57107e))) (q (q (w 0x12a4259850d0a1e 0x234c281888b008e 0x11ec1ff835f0b56 0x188434d40478016) (w 0x1f343d3870d0d5a 0x2c444858605165e 0x22b43d187ab18ca 0x295c41f85bd101e)) (q (w 0x234c25c84b51492 0xffc06e835f0b56 0x4e2023c00b008e 0x1ab47288b9900b2) (w 0x1e9c17084370156 0x11fc23c816b02e2 0x245c44d88171092 0x1eac0e084050f8a)))) (q (q (q (w 0x174c07188b90f0e 0x35e42c18c15115a 0x12cc2d28a49107e 0x236c3c184b71116) (w 0x2c2d588d3008e 0x9c4fd40479212 0x12e0258494804f 0x4f20a0c40714bd)) (q (w 0xbbc12e413d87ea 0x29600580a482d7 0x7a225c00b0895 0x2c2f2401f8016) (w 0x12560058b0a88f7 0x3282254c00b1019 0x2c5ec45bd8016 0x18860058bbc8bcb))) (q (q (w 0x2e4a406c00b1755 0x2c43f480f8016 0x43e005810e908b 0x12da281c00b0a05) (w 0x2c28744b78016 0x1436005850c8a1f 0x12ca25cc00b0971 0x2c47e44b38016)) (q (w 0x218600589e4909f 0x33da432c00b1965 0x2c5b248718016 0x22660058cb490ff) (w 0x32fa34fc00b0d3d 0x2c63048a18016 0x22e60058ce69167 0x20aa45fc00b1a41)))))) (q (q (q (q (q (w 0x2c104482b8016 0x23060058b808413 0x370218dc00b0635 0x2c71348c38016) (w 0x23960058c1691b7 0x47a29dc00b0a75 0x2c78a411f8016 0x23f60058df891f3)) (q (w 0x1e7a483c00b1c49 0x2c175479f8016 0x24660058f0885d7 0x1e92337c00b0cdd) (w 0x2c39247a58016 0x249e0058ed48e4b 0x336a497c00b185d 0x2c03849338016))) (q (q (w 0x24d6005897280e3 0x22d249bc00b1b35 0x2c1e248b58016 0x1236005848c878b) (w 0x4523fdc00b0ff5 0x2c12441158016 0xb0600582c08493 0xc9a065c00b0195)) (q (w 0x2c0e143278016 0x294050849c8017 0x4bc56240a18896 0x245c56b8b131272) (w 0x70e204847d1216 0x5c14e80991d89 0x69406280a49283 0x30b2062c4a105de)))) (q (q (q (w 0x94c05242ef8816 0x16a463883a484a7 0xa64052494784b2 0xd646d7494b87b6) (w 0x254e2038a62929f 0x1884178880d08cd 0x1f8c3a280c9036a 0xaac1de80c98fca)) (q (w 0x10bc0dd847885e3 0x2556371801c88cf 0x255e548855b12f1 0x38aa4b9c0dd1571) (w 0xfc41b2497d8f3a 0x7dc1d243f18676 0x187405241f78ed6 0x3a740f743a58bca))) (q (q (w 0x47a30ecb15003a 0x9343b5c7a31c62 0x1e9c35787fa930b 0x1f8a4c4c78d0f96) (w 0xfac50049918556 0x151c080853a9337 0xd3c1a8801c8a77 0x267649b85828a8f)) (q (w 0x15024dec3f31579 0x3a6c6ce88af1a2a 0x2cc0c881311016 0x11dc23c8bbf1b6a) (w 0x12f401841318812 0x2b0c44f81630002 0xadc3ea8b711a56 0x26f42db85190de6))))) (q (q (q (q (w 0x2984523894d08ea 0xf1c148828d051e 0x10241e4819701a6 0xf1a000ca8f0f62) (w 0x2b9441287b10712 0xce44408ab516ba 0x58e54789d50812 0x25340458a6f14ed)) (q (w 0x2a3c2048a61148e 0xf4415587e4851b 0x2d74106828c851f 0x2bec545836701c6) (w 0x2a3c4ea84090672 0x17e4037428d8ba6 0x1be7448e7b0e06 0x1bc28285f10101))) (q (q (w 0x1b1c3bf8e5919c2 0x1bc0788a7680df 0x25e407589990826 0x2bec545836701c6) (w 0x2bfc4dc8b5d03fa 0x27542048881156a 0x58c50e8339151e 0xae414687c880df)) (q (w 0x2d74572840908ee 0x28c419c8881156a 0x224c4ea8a8f00de 0x1464328406f95ae) (w 0x36d4632847d0b66 0x3743d58c390f9e 0x84c33b40818812 0x2a44767816382de)))) (q (q (q (w 0x2afc59789110102 0x31ac5ce823f10e6 0x102406e8a471372 0x8f419c8a8f13aa) (w 0x1a7a11fc06f172a 0x28c419787f11c0a 0x2afc44b89110262 0x1c2c545877115fa)) (q (w 0x291c4a683d102c6 0xa3619c8a8f14c2 0x244448f82a50101 0x25e2148c7ab01ba) (w 0xa4455f8367025e 0x1024523828d1522 0xa3611e8339151e 0x1fc40bb8c0b0491))) (q (q (w 0x31943e48a910dd6 0x131c50e85d30ad6 0x1a1453b80010256 0x222443d8409148a) (w 0xcbc55f891110e6 0x312c5484001951e 0x2a44792812a82ef 0x2914342879b14ee)) (q (w 0x654784090002 0x14620486f300a1 0x1c8c38f80b91d11 0xa9638f8def0523) (w 0x244409880011461 0x25345c68abf112e 0x1445458a61148e 0xe5c5ca823f051a))))))))) (q (q (q (q (q (q (q (q (w 0x275406e833900de 0x187c2cb4001951e 0x1e6c12480a50ee6 0x1fc43cd85e5054a) (w 0x16643b28e588263 0x16c426184e31d12 0x1bac68a886d0cfe 0x29c0988a910386)) (q (w 0x44c1228a811012 0x1b1c141897915e2 0x2984523894d065e 0x2a2c121823d0222) (w 0xe5c5ca828d00a2 0x44e54780dd0672 0x22c0718d4b14ed 0x225455a8ae506ce))) (q (q (w 0x10245308a47129a 0xedc140408b951e 0x22c23b83030263 0x83436381131462) (w 0x144545800103fa 0x2e5411e823f051a 0x3741af806f072e 0xe2c54789d50812)) (q (w 0x195c25c40018672 0x13b42c481e480df 0x22e53b84c70b5e 0x167c02f80030235) (w 0x206c46288310116 0x67409988131046 0xe64186830500b2 0x1acc120827904da)))) (q (q (q (w 0xce406e8a61129a 0x20444398ad7040a 0x2a3c2048c6b10f2 0x175c27f8b3a8007) (w 0x2a443d584451b6a 0x374523859f1a7a 0x2afc4888873165e 0xc547840918d6)) (q (w 0x2c044e5405f955a 0x1bac37e8e890ac6 0x2afc48884830c06 0x84c547840918d6) (w 0x29dc3bf8aad0006 0xe4ea800100be 0xc02fcc5b087d 0x3a4423f400384ca))) (q (q (w 0x28c421a84330b7e 0x15bc3f888af100a 0x2a44338828f0a2e 0xb143d487550f5e) (w 0x25346da87c30a46 0x21e45638a61148e 0x14455f8911112e 0x1bcc107833915fa)) (q (w 0x2a2c54784090852 0x29da045c9d50002 0x1ed474441138d0a 0x1fac64382490a96) (w 0xcbc3f8887d0522 0x2a443cd804f1462 0x2a3c20485d318ca 0x275400084290716))))) (q (q (q (q (w 0xc4dc808b0d8e 0x2b1455f89110256 0x29142b0858301c6 0x2a3c20484c712f2) (w 0x6045877f13aa 0xe292851f09e1 0xb1a000c0010225 0xecc1978c3d108a)) (q (w 0xe7c141408b84aa 0x494019887f023e 0x170c77b85970216 0x1dc438183691d12) (w 0x7f419f8ba10cfe 0x2bb41b68337143a 0x1dfc2c180e306ce 0x2a3c1af84c70256))) (q (q (w 0xce36585610f46 0x2ea454884990f41 0x26645268a3105ae 0xfbc1b68a1d01d6) (w 0x25340198a8b041e 0x2a3c2048a61148e 0x2a42019c7a312f2 0x126451887a105ae)) (q (w 0x1bcc1078bcb0116 0x2a3c5308a47129a 0x6765808a8e8237 0x3a2405280630005) (w 0x3bdc5dd8d070c3e 0x1de40f8883f01aa 0x120c33f88471af6 0x160c09586cb0f46)))) (q (q (q (w 0x29142b0877f098e 0x2a44611868514ee 0x2a2c09585d318ca 0x25e454784090236) (w 0x2afc4888879158e 0x29143428a770066 0x316c37987ac8067 0x26e410284091516)) (q (w 0x35ec72e40d5951e 0x67437584830cfe 0x38c1b68abf1222 0x131c095877f0b06) (w 0x26e410280d50d8a 0x291453b85610066 0x2754204835f0d0a 0x60008a07151e))) (q (q (w 0x3a4a019c6b3087d 0x3a3c4de80490dee 0x204444b891104d2 0x21e455f842d085e) (w 0x102419d8ba31996 0x36b2024c30b040a 0x35620486af0c9e 0x2a8a08dc3bd0d51)) (q (w 0xaac272869b0a76 0x36e43568c5b0426 0x1a7a0cec9b9174e 0xd042c641c38952) (w 0x90e3648bac847f 0x195c4bc8ba11cc5 0xe043c1810c848b 0xd3c00780171856)))))) (q (q (q (q (q (w 0x12bc1c2410d876a 0x12041c342698f06 0x158c7144279870a 0x1c2a146c7730ac2) (w 0x3732152c443049e 0xade10b824f077a 0x120a15cc6c51741 0xebc1c243058426)) (q (w 0xeb430443698696 0x29dc3e587fa8713 0x44f789790b56 0x1e7c5ad8e8887df) (w 0x1a6c24c86970c36 0x29dc3c18a450f32 0x44f789790b56 0xfbc54883910556))) (q (q (w 0x87c12243ef9752 0x131c3628583095e 0x29142b083ef1516 0x25e42d58a770f06) (w 0xe12000c00113de 0xe72122c34b0762 0xe76718880d00c6 0xec412a879504d2)) (q (w 0xf4400082210696 0xfbc0b28a0687df 0x25341e887a5143a 0x29dc0008a61148e) (w 0x1bea1f7ca8f0b56 0x1e9c36885e90d5e 0x2b941e387c51b3a 0x2fd444988951112)))) (q (q (q (w 0x29cc3d8834115d2 0xac45308a47143a 0x266420281cb0002 0x10be5038789151e) (w 0xb3c123806702cd 0x4ec23c8323112a 0x23cc1f084290c42 0x1ee407184af053a)) (q (w 0x72c1a68415184a 0x8845478999080a 0x16ac53b87830002 0x9341ce88ca80cf) (w 0xd2c1d8879d04d2 0x29dc1f78067085e 0x19e00082210b56 0xec413489851489))) (q (q (w 0x29dc00082210696 0x9f45e8439d8b56 0x30943758a8b095e 0x10bc6c889891aca) (w 0x10140e5839d140e 0x41108a8f1332 0x2a442d58a770f06 0x1ff4545427d80ce)) (q (w 0x36444c486eb073b 0x2a3c4cc84050396 0x29dc3c180010442 0x9f40338a910b56) (w 0x359422187be87df 0xec41d6825504d2 0x9f41f78a070696 0x4110878300ce))))) (q (q (q (q (w 0x19e2d58a7708de 0x2fec2ca82a50039 0x174c1818a450d5a 0x255c5778bc1087e) (w 0x72c2d58a770002 0x19c4f780eb151e 0xe72134c2551332 0x2b943e186eb0512)) (q (w 0x4e43ab8833156a 0x2a3c20281cb161e 0x266403389ef01d6 0xc547868a4484fb) (w 0x1641de82830646 0x954000811104fa 0x291435682ba84fb 0xe7639f8a911896))) (q (q (w 0xef427385a50cb5 0x48c2d28a8087df 0xfbc13e8223003a 0x9a450e86b7073a) (w 0x30c2134c00104aa 0x11fc0888ab3015e 0x2afc2b08897099a 0x2b1452284350866)) (q (w 0x25341348a070ffe 0x99400082b114c2 0x10140e585ab14ee 0x19c4f780eb151e) (w 0xe3454541cb9332 0x27bc0e5897304d3 0x16ac53b800100ce 0x72e1c6800080cf)))) (q (q (q (w 0x195c6fd8f230b09 0x1b243408e990eee 0x1dfc0008225098e 0x16ac0e58a7684fb) (w 0xb3c36e8dfa873b 0x151c03c83cf10de 0x10843c181071bbe 0x5340f143cf8002)) (q (w 0x3a2456581891c72 0x21bc16786dd1bf6 0x5360008079020a 0xd540fa86ad0261) (w 0xf3c4f78f23087e 0xd5c53983c68263 0xb4400e88890516 0x11d437f829f1216))) (q (q (w 0x4c46bb85d31bf6 0xcdc4a78a1d0f62 0x2a3c1e789ef07fe 0x41928dc9029a) (w 0x11bc2d58a7700ce 0x29cc56b89388263 0x11d4070890b140e 0x2d4450e80a50222)) (q (w 0xa6c039817b0aca 0xb64791801d0542 0x37ec37f829f05a2 0x3860008a8f0ba6) (w 0x2a3c1ff8a730cbd 0x11cc00e417b940e 0x24620f1c0010132 0x1abc2b084990dc6))))))) (q (q (q (q (q (q (w 0x5ec3d38a450d5a 0x53409880e103c6 0x3741ce8a8b1b92 0x419283cf13de) (w 0x11bc2d58a7700ce 0x240c2ca895481c3 0x1ab435785610932 0x10640bd87a7148a)) (q (w 0x3741ce8a8b01c2 0x419283cf13de 0x11bc2d58a7700ce 0x291435786e081c3) (w 0xe74545817b0f4e 0xc941e789ef01ba 0x16ac53b80670002 0x532070c0e108de))) (q (q (w 0x38420c81e31b92 0x29dc2378001064a 0x1652070c0670b56 0x5ec3d38a450d5e) (w 0x744f781e301ba 0x38410a82210446 0x29dc033839d1516 0x19e23780010b56)) (q (w 0x98a070cad90f4d 0x15c4576413185fa 0x245c44087c5156a 0x1ec425880b702ca) (w 0x19e0338978829b 0x596676847b0309 0x62c0c085d31955 0x5ee19d83f30f62)))) (q (q (q (w 0x2b5c4448b2f0011 0x11d457783631216 0xcec1f987b101ba 0xb440fe82ca8013) (w 0x1bac44682f7157e 0x6b447083c9014a 0x242e981850276 0x17944228a91140e)) (q (w 0x291c4a6817b00e6 0x10a4000841f0562 0xcec54783f30f62 0x35f44228a0682f7) (w 0xb544028b7100e6 0xf2414586d10b6e 0x29845238429078e 0x1ec4000841f02ba))) (q (q (w 0x1bac19d8a8f07e6 0xa9454841ad8a32 0x3c8c54586630d5e 0x1e9c5228a770256) (w 0x12741d98a07021e 0x5741908a61148e 0x40338a31083e 0x78e0718a8f01ba)) (q (w 0x1bb40cc85b713f9 0x2a2c1e380a3019a 0x854112828b003a 0x78c0bf82d905aa) (w 0x1bac28c886f035a 0x2afc2e98911137a 0x291c0718aed15de 0x107c0ae832114c2))))) (q (q (q (q (w 0x25e400080671462 0xcec54783f30f62 0x198c14a8a068147 0x291c3f88a910b56) (w 0x336547897914c2 0xb4417a86c90501 0x8546994199844a 0x66454580cd003a)) (q (w 0x21bc0ae88990936 0x28c420f83210dd6 0x2a42066c00100ce 0xf2422081998fe2) (w 0x6141d9813b140e 0x2bbc2e980cd093a 0x19c518841f0642 0x2a3c1f987b10002))) (q (q (w 0xdc2066c0a30676 0x4ee06e80091b62 0x281c1d98ab9058d 0x2a440ff8b2f0276) (w 0x253437886ed0fe2 0xc841588a61148e 0x57400080671462 0xcec54783f301ba)) (q (w 0x4ec0e58a8a8277 0x3340788a770277 0x16c440e40cd92f2 0x1a5c5838dc91d12) (w 0x1abc3328a450b4a 0x2a2c10188090f4e 0x29dc07781fd04fa 0x218c0728aed0596)))) (q (q (q (w 0x26f448589171626 0x107c523894d019a 0x25e400080671462 0x2a3c1f980dd0f62) (w 0x123c0bd40cd8676 0xc8405180cd01e3 0x28e00080671462 0x29dc07180f10275)) (q (w 0x242c4318aed137a 0x28c4468889157e 0xc8454783f30676 0x25e400080671462) (w 0x22640bf82968147 0x3c4c54840cd883e 0x9342f286af140e 0xb3c0fd8073049e))) (q (q (w 0x33143b181030a8e 0x33424e8b5f1516 0x88441d815d1a46 0x28c420f8321076a) (w 0x398a066c00100ce 0x28c4f7883b020e 0x25e400080671462 0x2bb4071817a8147)) (q (w 0xfcc1e3888d157e 0x226425383b513de 0x1ec4190828b05ee 0x22cc5038341151e) (w 0x28c4000841f0146 0x242078c42900ce 0x1ec43d381ff0d5e 0xfcc06e83410123)))))) (q (q (q (q (q (w 0xe5c0978aec8207 0x242c48b8ad71626 0xc8416886eb137a 0x22cc503834112f2) (w 0x28c4000841f0146 0x27bc06e842900ce 0x4be54780f1019a 0x1d14548870d0e65)) (q (w 0x403982cd0bca 0x1a2430d8a908277 0x1bfc5e581031d12 0x4ec16a86eb0e0e) (w 0x2a2c19082650d96 0x21e45638b2f044a 0x15a406e83970222 0x21cc56b81171502))) (q (q (w 0x3344f781fd0596 0xd042148a8f01e2 0x107c05188b3140e 0x744bc80671462) (w 0x40978223042a 0xb4417c8744819b 0x3c611287050d8e 0x99407881031515)) (q (w 0x281c19084a31132 0x22fc1da89ef1166 0x28c000841f019a 0x40e54780671462) (w 0x1bfc540861b1d11 0xe646e482d10b1e 0x8f41388b070d22 0x154418086af0c9e)))) (q (q (q (w 0x1e3454783410f62 0x1a1c4598a07117e 0x2a2c0818a910e3e 0x334251889901e2) (w 0x28c4190841f0146 0x2b6c56b800100ce 0xa4413d8dc881e3 0x43cd861b1d12)) (q (w 0x22fc078829b148a 0x33425188990d0e 0x28c4000841f0642 0x28c0818a9100ce) (w 0x1d1437589bc81e3 0x1c7c078890b0d96 0x2a3c19084a31132 0x33445f83b513de))) (q (q (w 0x28c4000841f0146 0x28e0818a9100ce 0x123438386ff0e9d 0x336000841f022a) (w 0x1bfc7448dfb1d81 0x404c8f230e0e 0x740a781e881e3 0x29dc79180f110de)) (q (w 0xc8454780cd021e 0x404c8a31083e 0x4691883a819b 0x3c406689ee81e3) (w 0x5740518a1d0132 0x28e00080671462 0x2c4c35685570399 0x25e40758ac5087e))))) (q (q (q (q (w 0x281c547840b01ba 0x1134223844b1522 0x19c51883210852 0x33605189990002) (w 0x3c61e684991b11 0x40e00086af04d1 0x8f41ee87710611 0x166c401839906b6)) (q (w 0xf3426684990222 0x2b5c2b086ad0206 0xce44398a45087e 0xecc0758a07158a) (w 0x29dc066849d12f2 0x42088321021e 0x102c06e80671462 0x33654780a31332))) (q (q (w 0x2c3c0f080590a61 0x133424c8111034a 0x1ab453b85610206 0x6e421f85ab148a) (w 0x102c4bc80eb0672 0x281c54780a31332 0x3d45454103819a 0x2fc0cc80010e26)) (q (w 0x111c24f83530ed2 0x420883b30642 0x2eda087c0671462 0x78408ac1a50346) (w 0x40c22383b3021e 0x420880a3019a 0x23f2066c0671462 0x1d8442880a1012a)))) (q (q (q (w 0x8841a683b5163e 0x104419080cd13de 0x2860338a310002 0x28c462586af0115) (w 0x1872066ca9100ce 0x1a1453b878316f6 0x28c4000841b076a 0xfe4048410380ce)) (q (w 0x33450387930682 0x2a3c0508a1d04ca 0x27bc54880a31332 0xe3453b40918206) (w 0x24419d8a8b1806 0x1ec4000810313de 0x266454780a1143a 0x1edc1d240918146))) (q (q (w 0xb4c5d88282819b 0x33405ec0bd0186 0x21b428e87171d12 0x32441c780430e8a) (w 0xc8411287050d8e 0x28c43f880a10002 0x3a22061c09100ce 0x1c5c05e80cd0a96)) (q (w 0xc8402187450e9a 0x28c43f880a10002 0x2b7a05ec09100ce 0x2f2066c3210836) (w 0x1e6c52240bd8d96 0x92205ec091017a 0x29dc52288ef1c0a 0x1f1c5b984bb0ba6)))))))) (q (q (q (q (q (w 0x2afc56389110cd6 0x1ec44bc8d5910f2 0x1abc3758a8f07f2 0x1fc42f2828f0c9e) (w 0x1bfc3838e890f6e 0x3344f781038002 0x287405189990bca 0x19c51887f10142)) (q (w 0x405e80c31516 0x2ec6ca40bd8122 0x25404b88fc821f 0x193c3474117817a) (w 0x1c6c3a582830d5e 0x2b6c36580630aae 0x25e406e8d5910e6 0x2f408b83b513de))) (q (q (w 0x28c4cc80010642 0x28c43f880a1143a 0x30c545809100ce 0x302c77f871a817b) (w 0x3a243cd8bba822f 0x1c5c2a58a450242 0x10c3a2874d014a 0xc8436581170206)) (q (w 0x28c43f880a31332 0x30c545809100ce 0x2b1c10a8223003a 0x8844f782cb10f2) (w 0x287405e81fd0002 0x292021ca8f0142 0x312a033c323062a 0x10c735409198b6)))) (q (q (q (w 0xffc0a6843e8143 0x2f6021819c8147 0x22644278449093d 0x30e208832703a2) (w 0x40e3c181091e15 0xdfc1c1822d0a8d 0x45e08987830002 0x4be00b800f0215)) (q (w 0x28408986bf0001 0x4ec021805e8277 0x5ee2a58714829b 0x246021813b0121) (w 0xaac05e8633140d 0x27bc25780911522 0x2460508113029a 0x22d205ec4df0b05))) (q (q (w 0x2a042c186971bde 0xf4414687a70f16 0x44c6258a910556 0x4ec62d80910142) (w 0xbec15741998086 0x21343f682d50c42 0x16042c18dfb0b86 0xaac04881130002)) (q (w 0x1dc474480a107a2 0x2f437c857b0692 0x44c39d85570a96 0x60c05083910556) (w 0x2440cc814d13de 0x16427740bd8002 0x19b4473885d04da 0x1de411e838703fa))))) (q (q (w 0xaac37c83490c9a 0x19d432d41ad8722 0x1d1c37581ad0397 0x24454589b9017a) (w 0xaac021813b18b6 0x5344f780a10722 0x4ec62d81ca817b 0xdca0d6c0a10086)) (q (w 0x13ac3f6801d035e 0x9741c3880d073e 0x1be41a487710ef2 0xc642de8741035a) (w 0x44c02180bd0656 0x2841c883d10556 0x5344f78183022e 0x7600080910332))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,15033794656),(1,127558181560456),(2,9445881518896750977126),(3,9224218816401340883101),(4,2576175532481312576006844515188742),(5,77378373745326616365834400),(8,128657491853445),(9,11363649242107861999621),(10,9445804951658792001744),(12,128657491853459),(13,128657491853475),(14,9408938479060346437728),(15,9224214310602019152016),(16,995364242830393397),(17,1711436584052031539),(19,846776789799190556),(20,1026937271796375576),(24,129659803073003585993244677),(25,6912647209),(30,125358554259597),(32,69825834000408),(33,15033770080),(34,71636086715060426458071173),(35,729663412841750553),(36,1393927256298373345602761817446183605631123462),(37,212945636025510547506212257796),(38,13208400238713586335751),(39,631404432506777544242952994841),(40,4612149944718035689517),(41,1148524020402397338),(42,842262751052398616),(43,1144050109400924263),(45,1396185707433091094),(46,116556756066369),(47,1026943871617859637),(48,2535558722513401578514652368019492),(50,92368641532036),(51,97318390276254),(55,125909316288644),(56,41542533232721410962531291272490033276),(58,1148535015250239645),(62,74357940975877835846017202),(64,63478344428853673239700496770534850605),(65,28135300421373855268153165861266239352507086274566),(66,38388006913683853471555629),(67,125898443956248),(69,106115154387046),(72,15033606240),(73,77076843194631911740080153),(76,102815948365981),(77,940942028866989159237881798692),(78,13288939665),(80,15033229408),(81,2535553763800961766038899463200774),(82,11678236816),(84,8523669545),(86,7748464846418852977324119278141534),(88,9445881511201578803369),(91,6287856492972325566014228819009542),(92,1153052362061488304),(96,9445877007597723263079),(97,9445602263284059578525),(98,633883637795520632512555835543),(100,633902378359595186579071369408),(101,1153027620029792413),(102,9445602264933125693609),(106,4686036001307274682413),(110,974901),(112,517282373127514358907274400051444413030406),(114,1387141674135920659),(115,1153052362061250705),(116,1387155418501259283),(120,968389380820607078),(121,1711436585059000412),(122,8523669605),(124,65969186582495076837594343561932980230),(125,1703885825068828578298268649308164),(126,574473397127638121263025979420),(129,959369537115234437),(134,58337607587422024764776604),(135,3813553572380284510358586688544913),(137,15034122336),(138,57430913249740898260230303),(140,1607818055877279780),(141,7748440082480206291807544749768806),(142,10256777044239291965458),(143,828762948092854430),(147,100066162565266),(148,117658348609682),(149,125908847091925),(150,117659959279767),(151,98966986522773),(152,1076460377708183655),(157,15369764960),(158,28683385836118142332270315980964047803659843584004),(159,309521885859327508242703425577),(160,11363433064927097757716),(161,127558718431396),(162,85232590962505042110939163),(164,98960409075741),(166,15033172021),(168,1062977070778040533),(170,75564874335441879278198931),(177,140203101831270),(178,619036517499586984766352867476),(180,94905362591999278646181930),(181,819752450236145826),(183,15638241382),(185,9445876976813008363623),(186,1144042962843959422),(187,139653009965152),(189,1153061708178759782),(190,6789226074625289551974),(193,9002857884217620324500),(201,4828252908898837158861699840469568119355179032),(202,66498963701488990584733843),(205,819747502366670951),(206,9408848383425479704631),(208,1144045712696524903),(223,123616244075262640916799494),(225,77380661420819880445460582),(226,8670816494189718904986),(230,8762575415826386485493308668231740),(231,1947304454500553425822304321011718),(242,14362927207),(247,7859159753297432445061),(249,5071211524843159262822410688315495),(251,8375677594560688963747),(252,9076667383459068944550),(255,124524045456307010006327346),(260,628947897897728354711359340676),(265,15369789542),(269,1144045712696664167),(284,539798683283568282616250826892),(287,124826203092707527279206455),(289,9003042556541085712517),(290,9002835366219215044756),(291,3416349),(295,92919941062758),(297,761200156850913382),(298,100616656707686),(300,100616522457190),(301,100617059360870),(302,819750800968704162),(303,15772442726),(304,131406874599526),(305,819750800901554279),(307,11806353092075653038109),(313,14362091544),(315,1067481769849749549),(316,73751596299991878120800404),(323,75564874330933331781591194),(324,93091309955431066404888601),(327,1153061709118160998),(329,74357571982443518782259332),(337,122606016749714),(338,140199075274854),(339,14362705964),(340,135805726679142),(341,17114718310),(347,869294245227552870),(348,125909249728676),(349,1044953322191241318),(350,314474552673940234574508777517),(352,9445602263834016809120),(354,4612140932570844381229),(355,7010591510958192271462),(356,37782658398018768581427229),(357,1387177408666705956),(363,21104029984373460365543212132409221126),(370,125909182619846),(371,9076870068534930620518),(372,8276163990503171727382597937365037),(373,824258248953856158),(375,14020097521897922011165),(376,633902378359595185476606435430),(377,77380624464303882124263527),(386,129757741752422),(388,9076843043636752203878),(392,1148542162075721830),(393,9076870068534930358374),(395,32644797613770723155132457),(397,968380035039043686),(403,77378373745328265700417696),(406,7010591510958326464667),(410,990908478737612841),(415,74357608907455764484284594),(417,1098999269652971668),(419,94905362591999278646140963),(420,1071984267951915110),(430,70124486763724767159984230),(433,38388006873147058308923428),(436,9002880403315805683860),(437,100067035111527),(440,14093884494344268242999),(447,846777897163456660),(452,7121285486749557244006),(454,125908376985769),(456,1908838),(457,1396149973036613654),(461,14020097521898660306997),(464,1157565306194624596),(465,855785096552431766),(469,1026919682362122292),(470,16577388646),(478,15637749862),(480,12483076154),(481,124809335447700),(482,619043772456605861275753685094),(486,16577650790),(488,17114783846),(490,11437512780695071825939),(492,855787295844155546),(495,77380661339757836468813926),(497,135803042062438),(500,4612235513111291207721),(504,1387141124380196893),(523,7859155248048000762003),(530,75566940623001156505215139),(542,119686534117683002794442758),(543,852021),(545,15235047526),(549,106115691405456),(556,131406874861670),(557,7859182273494726910100),(563,11806208974139200626717),(564,5152341175044940268721173840601251),(565,9371810785588483047585),(568,4237311745022750506392440503135045280143114246),(570,1711436584052023349),(573,75564800543957035869487248),(574,1711437685778645052),(577,129757741859029),(578,16040943718),(584,140203773485158),(586,122607426191521),(587,16040452198),(588,14430036070),(596,12953460894),(597,1603340847951945795),(598,8523653161),(600,71946939985828455861025151938879479814),(601,108312768168068),(602,109412279795844),(603,116009349562500),(604,124805442584708),(607,25390246427773483714920452),(610,92366896406552),(614,118211594076262),(616,210015244697679),(617,130307430506668),(618,1062975417483559045),(619,14362787959),(620,117658549936274),(621,125908511146086),(622,125908376911974),(640,1022576860345975360118189383733),(641,112710814679172),(643,1062975420302172324),(644,1144045712696500327),(645,77078245471463234409357414),(646,120407396073604),(647,129203489095812),(649,9003065071243976417484),(650,1396185707433091110),(653,63144090313632826490722271018652770324),(656,9445881518898898723006),(660,980563363678953434772801028141),(663,1058449279075770522),(665,32039854998555396720312336),(669,1031441426012348518),(670,7859159751647963676829),(671,1031427680908976276),(672,14020088505351476314141),(674,1153061706299474022),(678,9445777926760882086064),(679,126035128849273409461657641),(684,1067479020399337619),(685,4685765761137155219481),(686,9002857885317668905129),(687,14647120165776485146642),(698,896315288739037236),(703,120960574849172),(707,7859195782094451409044),(709,73752924587170621149184163),(714,118209782112358),(717,12215083159),(724,1071984266945257574),(733,604185469892033728732838142157),(734,11879686302),(735,517249968732870609721648218416342255255558),(736,124826092304153396034289690),(749,73751264213544409575727165),(750,6913040439),(753,117660629598233),(754,140200686117008),(766,15385147558008749203476),(769,134155788370125),(771,1062977070777917636),(772,9076667381809868628134),(773,12913153249393756520478),(774,12913288357382577635358),(784,140200551866512),(785,1144037465621479582),(786,1144036915530088606),(793,130854165962854),(795,85770296107069),(797,9408902454660233035878),(798,73751411787513495148535941),(809,1099008066819752038),(812,1099008066820087910),(813,1008915724783845462),(814,140203102093414),(815,2398355985748178935833),(820,92367299199077),(823,1031441424804364457),(825,107598382910851808959569961),(826,852055),(827,1148545463496261734),(828,93696104699460626340290579),(831,1062977070777794724),(833,1153061709117907046),(835,1153061707239137455),(841,14362869824),(842,1108014716520022118),(843,15772344422),(844,8449577159745693040742),(845,1071984269831364710),(846,109412682227752),(847,9445881521095035961446),(848,40878466949022954550415721220490584117),(849,125906229502054),(850,9445881521096176820326),(851,1071974920156921958),(852,7748454941085408372399395587407974),(853,1026937274548273236),(856,13134568225872583958569),(859,842268249416818790),(860,129205167038566),(861,1062977070777671843),(862,1031433178601300070),(863,125908376985702),(864,59930162143269),(865,7896062248093142466662),(873,959366237305085976),(874,40545774544665063296724337208832335932),(880,1103500118488064102),(882,117659018788889),(883,1148555356886458470),(890,1387144423317872676),(893,269902968788186869195566759980),(903,14093884496543895527471),(904,1648378493627318318),(906,1153061708178784358),(908,9003074085041038983270),(910,9408902456309097799782),(912,9076870066881837711462),(914,77380661420814381813465190),(915,609136625364764877852272533606),(926,9482693894969058492552),(927,1148520721598955670),(936,14362673192),(937,14362820666),(942,14056968488198980911154),(949,64986552030362042941882532),(968,1144031967324332116),(970,7010587006259187490918),(971,9076870068531105128550),(972,1071984269562929254),(975,9003033546046249017446),(1000,1026915280960151596),(1001,1277980),(1003,77379960363488534003458206),(1004,1753212),(1005,954865381221572661),(1012,1153061708313116862),(1013,9445777922363506688176),(1020,2028404381750012634529708617285636),(1022,9003074083387744747622),(1024,14647012050793696116740),(1025,9076766473646994014354),(1026,2150173130585465956269840052797468),(1027,14610172612439680614406),(1028,15089733908562725355524),(1029,15089787958356128956422),(1030,140200551833744),(1031,12819243169),(1032,3481897),(1034,1098999269653364941),(1035,3547417),(1036,8449478081654275063981),(1038,15052948535398095282194),(1039,529870376669163829950157144080),(1040,3514711),(1042,3416379),(1043,71333523232275341860118673),(1044,3547437),(1045,97318457319579),(1046,11363757329598631878676),(1047,6778429481),(1050,3449113),(1051,11363757329598631878681),(1052,3186971),(1053,869294245496037524),(1054,579417600612967842296559280261),(1056,3350811),(1057,9003042532902391062676),(1058,106115691372688),(1060,3547421),(1061,130307497607292),(1062,108312365498509),(1063,106114751766686),(1065,1098999270056042644),(1066,8154420250116200046739),(1067,1062975421309165621),(1069,995408225913012252),(1070,3547433),(1071,14499618272979467206722),(1072,120409074065540),(1074,9445602263833748349088),(1075,64986773391292577327947926),(1076,1099007517265797316),(1077,74355948497810652570968233),(1078,1112518865903722660),(1080,75566940622974765004636292),(1082,11543420972),(1083,1153052361860186317),(1087,11879653534),(1089,3449143),(1091,3547447),(1092,3383611),(1093,89070240825423),(1095,3547451),(1096,774708206148550700),(1101,3547457),(1102,1908863),(1104,77378373727311667429384349),(1105,116556755902488),(1106,9076766462650938220691),(1107,8117382639083049926789),(1108,14610298737421724516418),(1109,4685765761137155350569),(1110,1144003375592931454),(1111,15053020595190753755202),(1112,13135149190224514818089),(1114,128657491927237),(1115,1026909785281298532),(1116,64986884076261718724296848),(1117,3121463),(1118,100066363891861),(1120,106114751733918),(1121,77380661420819881385197751),(1123,963859390498111574),(1125,9076653869361651851427),(1128,959355791609077784),(1129,954852191243370580),(1131,1031430429688012966),(1132,3514721),(1133,7859263336088862007444),(1137,11806488200064943972400),(1138,9003042549395535339668),(1140,1153052360249286801),(1142,3449191),(1144,13134568226422339821604),(1145,9224227824150619988131),(1147,12482945082),(1148,9003002017000365400226),(1149,8781668110807354646629),(1150,828758000290529438),(1151,9445804952208547520681),(1152,1053962173263904832),(1154,89070240825368),(1155,828755251108757640),(1156,89070240825468),(1158,8560320698775009304709),(1159,14362312729),(1161,309521885896220999688657412137),(1164,9003002017000365244573),(1165,609140251736462921507773382838),(1171,574473397312222656696186904738),(1172,386269332112014665571836854288),(1173,1053962173800874068),(1175,70124486718683272657010846),(1176,65894279507321682803384404),(1177,77380661420849018376011920),(1178,477897147441575260402257231925),(1179,108312969625746),(1180,1396149973036736534),(1181,130307497607301),(1182,1020100980378085062910801256498),(1183,63477735956564657585717054817606221854),(1184,75565907353110007013286051),(1185,7859155233203050152083),(1187,519992335122039003631696772935862404956262),(1189,619027450555939875048616345744),(1193,11363649242107526488084),(1196,65969186582489334403057685925934080006),(1198,12885696576),(1207,1112493574183149722),(1209,6913040437),(1214,1153061708312830135),(1221,604172774547402602715880464532),(1222,1153061708850094302),(1223,1031427131153162388),(1224,9445881521099733975142),(1225,8154447273364238590130),(1227,1032479775680835256241600561188),(1229,11806208973589176516637),(1230,73752334255314422256009362),(1239,65969186582499912540895320075426480134),(1241,11806353092076257058845),(1246,1711436585125765173),(1253,125908847075538),(1255,11363442076524667445268),(1268,9113493306615820222627),(1276,102266795630643),(1280,11806208974139200823344),(1289,17046683733),(1297,40546200512427007303658994447217492124),(1301,11806488200064876847136),(1309,75566940582470409327886514),(1320,12214607926),(1323,117658617004164),(1325,954868679756455989),(1331,1053963817161752604),(1333,6912663593),(1335,125908847075476),(1359,9039760383413524512922),(1360,9003042553245571104865),(1362,1753185),(1364,105564659490869),(1365,37783433282875301464145940),(1369,193133457167108237248782532614),(1370,3416373),(1371,2023528),(1372,7919689829),(1374,1711436585125773371),(1375,3449141),(1376,9445881484811621900447),(1377,2150158270771006118228631549427716),(1378,1387141674270367764),(1379,3481957),(1381,66498779238551853317988485),(1384,2629913),(1386,1026915284316102803),(1387,3383607),(1389,3383655),(1390,75566940623001157109244051),(1392,852071),(1394,3416445),(1395,4612122903329330618397),(1396,37783433354935644885319712),(1398,1387177408666705940),(1399,563000534916046868),(1401,1044961022799421613),(1402,117659287257113),(1406,11363757354887399489581),(1407,11363464594523139973161),(1409,117661971939353),(1411,15237560108916392214578),(1416,1108007568553976006),(1417,3547445),(1418,959370087072440467),(1419,77379812776014148785176721),(1420,1724914395572043808),(1422,1108007568553975958),(1423,9002880405515030405284),(1426,121506639339669),(1429,234973840395912376422046390803157348393671558875545618),(1430,1144045712361414830),(1431,3383679),(1434,37782916774043986845630496),(1436,11843341154166113714198),(1437,4259615216634865379300079022350520556188090398),(1438,2150158270771006118235229424582662),(1443,14020097521898190503981),(1444,9445804950007913652393),(1445,3449189),(1446,134702322122836),(1449,1908854),(1452,1099003118413848772),(1453,127558181560518),(1456,11400380600668360351776),(1457,74357940935343790536409266),(1460,97318120980524),(1461,10293688548984243838994),(1463,105565599014965),(1464,28683330126454147512456834814838543505086860197911),(1466,11363577188362316185625),(1467,102258675392541),(1468,1044952225498579077),(1469,9002857885867424686243),(1471,3416421),(1474,7121294495598011400220),(1477,1098999269653364869),(1478,11363757329598632009764),(1482,1396149973036736550),(1486,11437445230550093021225),(1488,1044961022799683748),(1489,1387141124380270633),(1491,852023),(1492,843877),(1494,9003056068993060470917),(1503,11806479192865353621549),(1505,19647258416743740181053460),(1507,138003474981069),(1508,14093884498192558989367),(1509,1603340847884836900),(1512,8707705475438841536675),(1513,117659958427673),(1514,9076667381809868628118),(1515,8560118009301034098824),(1517,14130777986340447854637),(1520,71334187369106840803901597),(1521,9224227823600461521050),(1522,1153051260939010217),(1525,1130533264211386532),(1527,32644797613767974040444964),(1528,11806208975238779346969),(1529,17047142519),(1530,11806208975238712238105),(1531,968375087236694163),(1533,574470677007600956211587235973),(1535,1153051262549860528),(1541,1153051258791469201),(1544,9261121310098747441318),(1545,1711436585125814331),(1549,1098999269787607188),(1551,11437512780696078565398),(1552,1387144423317872660),(1554,9002853380617992962196),(1555,9445800448059164459184),(1556,139652339056665),(1557,7121289988698977632404),(1558,14020097521897922068509),(1563,9445881521098995540151),(1564,14093884498194169839678),(1565,8560118009301034123409),(1569,340323245631296215656538201988285179773090),(1572,75566866754954021060403378),(1573,1040488),(1574,1108003719927218271),(1575,8377244297794979301006968348926005),(1576,7932955736791659724959),(1579,1108007568553951255),(1581,1026943871617933408),(1583,12885598272),(1585,9445881512850846253229),(1586,1711437685778513980),(1587,851212218900250648),(1588,69218567184781239748165772),(1589,11363464595622852927529),(1591,1108007019066613958),(1593,1026913077574344741),(1595,309517654655852345188011122724),(1596,1753173),(1597,1053962173263740972),(1598,995415378645057565),(1602,1445724207111176252),(1603,9445777922363506565265),(1604,1044961020786090153),(1607,75566940623001156505100451),(1610,1153052361323290800),(1611,128657491853336),(1612,1153061708850094270),(1613,8670825501388973645981),(1614,8670825501389309190301),(1615,14228570166),(1620,7919673385),(1623,6778445865),(1624,1026937274548166740),(1633,815240603533221972),(1634,9002857885867424719011),(1637,2398355981899552628777),(1638,1053962173263806516),(1641,8412679162495584509989),(1643,1053962173263822902),(1644,74356833941526190629372053),(1646,119688341966159519812812806),(1649,11806488200064876650521),(1653,1053962173263708200),(1655,14093884496544901898271),(1656,1153052360450637993),(1657,1044961019779457187),(1658,11806208974139200626713),(1660,73751559392992931148497044),(1666,9002880406064719110308),(1669,1044961020786155693),(1670,792376530320781445275872280607),(1671,128657491853436),(1672,12214665240),(1673,6936800029964013740180),(1674,123315045777652445849600045),(1675,14228095001),(1676,1736828),(1678,119686534126683053747281926),(1679,564532698138107373520033136656),(1683,1157550457016320096),(1691,13134644787066249257001),(1692,9445602261634590810272),(1693,8744815141316914987162),(1698,124808865546388),(1699,14094388902452215595102),(1702,1153061708313116735),(1703,1950140556294660132),(1704,9445804952208547569861),(1705,8154415749262129758261),(1708,1387141124380139545),(1709,138003005153428),(1710,1053967671761666148),(1711,1031448024156119197),(1718,1062970472097415308),(1719,1445724208050831420),(1720,11806353092076122857503),(1721,102266796204086),(1723,1098999269653110932),(1728,106389051217826614904102941),(1730,1098999269787607236),(1731,100066162565269),(1733,63473212966842433501781209536843579458),(1735,11806479192865823391789),(1736,38388006945207401595723808),(1738,465521676315952699018382164108),(1740,21103644591356310488466182758950109190),(1742,1711436583984922653),(1745,948335822426856595646787330108),(1746,63144577386120550896776992256707436594),(1747,3568263527607189239452275158109090302256349190),(1749,1711436584387829820),(1753,1387141674270367780),(1754,1711436585058664493),(1755,7919689769),(1756,843817),(1764,7564011842069960360093),(1766,8560158544446459527332),(1770,93091641996845834123518002),(1776,819750800968704165),(1777,1441256888481579040),(1778,9445881521099733975103),(1779,7010591510958125113494),(1780,138002401026172),(1781,116551789551637),(1783,1153061708313092311),(1784,1026937276964839561),(1794,1148555360443310255),(1795,77378373745328265700499632),(1796,8707894651364685750405),(1797,114910240514180),(1799,982944340424173133789904551940),(1801,14020097521898190544941),(1802,9371761233896812986494),(1803,9445777915215808602288),(1804,1031425481550143621),(1807,116559507161113),(1809,1607853793696514108),(1816,9076626847213796245663),(1819,64079451742694310860136532),(1820,66196547783655892404306060),(1821,9076640358562769789097),(1822,75566940623001156505264311),(1824,73751264213560905203613829),(1825,75564874335441879278411949),(1826,130306759041148),(1828,9445777922363506663600),(1829,14020088505352818630716),(1830,8412535022569436749887),(1831,9371972910221762240575),(1834,8080529691580627828893),(1835,56826413392396192471875724),(1836,1099007517265797284),(1840,9408870918461617520724),(1846,810733704968315012),(1856,579421832369809290518511001762),(1857,8560298178028429164700),(1861,1053962173935091798),(1862,15302344762),(1863,11806208974138261184544),(1866,40545997596711317330201726901575368800),(1868,9003069581441411424420),(1869,435577381976939552254095751695084300730374),(1873,125908376912020),(1874,125908377288852),(1875,125355600699432),(1878,98967321632820),(1879,116559507677268),(1880,954855487898968148),(1881,117661972045908),(1882,125908377272518),(1883,1703885830812074789711195846787076),(1884,837769594772398143),(1885,11806479192865823367209),(1886,93696104951668803683893295),(1889,6899897530218219479124),(1892,340323245631296217470554183760229428584610),(1893,4686035998006323953693),(1894,11806479210458210877469),(1897,11806353092076256993309),(1899,4612235504314862706717),(1902,34714232175998011382568290275386300969195655241734),(1904,1736801),(1907,815244452360765464),(1909,1603406818917769252),(1910,9224227824150620053674),(1911,9002857885317668872340),(1912,66800715545551981398753420),(1913,1724947384947802204),(1915,122060220588179),(1918,959369537316626589),(1922,70124486763723117422739619),(1926,968374536876777616),(1932,9002853380617993003156),(1940,8449451058406706356308),(1943,517250301749798462151743692890155155562524),(1948,6973684503756694421532),(1950,1044961021927145640)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2459456 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x743bd85651d29 0x24408980010306 0x3a0a00ec14d13de 0x15842c983430c36) (w 0x281c540865b0b52 0x10843d3819d0f16 0xe440a689ef003a 0x316c04881130002)) (q (w 0xf4415580430276 0x4ec62d81770142 0x17c4f740018086 0x4ec08980010f06) (w 0x195442b40018086 0x17e42678584803b 0x10e08287731bd2 0x17e29a85390d19))) (q (q (w 0x15840958d5f1445 0x131c172886903ca 0x16ac52c40918efe 0x17cc6c281e48143) (w 0x1dfc04884c705ca 0x246363835f0142 0x25c404885ad0001 0x2992048c0331362)) (q (w 0x24606e80911572 0x2861e684990611 0x6c00c80111115 0x44e0ed8000817b) (w 0x208bc7f30001 0x764000413b8fea 0x5de2fa8000829b 0x20ccc7ef0001)))) (q (q (q (w 0x17dc000419d8a92 0x72e2f98000835b 0x20ecc6150001 0x184c00041db8c22) (w 0x7a630c800083c7 0x20fac6170001 0x18d400041fb8c62 0x9a62a980008493)) (q (w 0x2138c5550001 0x18fc000427b8c72 0xa362f6800084fb 0x2148c5ef0001) (w 0x75400042958c1e 0x74e0e9800083ab 0x20eec1dd0001 0x190400042978c96))) (q (q (w 0xa7e32280008537 0x2157c6470001 0x192400042cd8c86 0xb9631386228003) (w 0x17fa17ac6270bf5 0x189c0f042f98c4e 0xc2631387f683c3 0x1a1a18ac6c71911)) (q (w 0x152c43b43198fe2 0x2e1d9800a8647 0x452195c79306e1 0xfac2334115834e) (w 0xd5e28285ba8687 0x13a1b8c46f1269 0x1024042404f84ca 0x1861028060810b))))) (q (q (q (q (w 0x29425484970e95 0xa5c0d481dd06e7 0xebc461438f8536 0xe760ec881e8733) (w 0x26321cfc2690e99 0xa6a1d2c79b03b2 0x164a063c29f018e 0x8cc70543cf8932)) (q (w 0x137427684e90452 0xfae0b7853b098e 0xfbe0ce81cb0535 0x29c43d58ef309a1) (w 0x1d0c3f4878b0dd6 0x1a5c242880f14ba 0x174c14680bd0fd6 0xe44134829b0002))) (q (q (w 0x26c2217ca6d07de 0x1d2c4e686cb1a6e 0x1c5c3f4880f18c6 0xa6c000828d017a) (w 0x2dfc1f78a6d04d2 0x247c2688a7111d6 0x1abc327805f11da 0x17e217878914ca)) (q (w 0x2f2217c6b307d5 0x1b1414d8869051a 0x1dfc1f78269098e 0xe74538405f80be) (w 0x23404487870f16 0x13ec27c84f3011e 0x170c2e5857c873b 0x72c5ac8602888b)))) (q (q (q (w 0x1b144348445017a 0x112602f877f098e 0x119e02f839d0f4d 0x126434b88b509d1) (w 0xd22239c269052a 0x2f213ac74b04ea 0x125c24280a503c6 0x13a427784c104ea)) (q (w 0x276134805f013a 0x6a405e81cb052d 0x18c27180a5088a 0xdbc48340bd80be) (w 0x78c429877d11f2 0x22d42e685c30b96 0x125c22c80bd09e2 0x9a43c1805f0552))) (q (q (w 0x22d427842a9813a 0x21fc18e81e3017a 0x1e0c02f82a90e96 0x134204ec09d04d2) (w 0x7a44e68a7117b6 0xcbc43f83251452 0x9a404e84850e96 0x1ab435a86af1362)) (q (w 0x11245328a6d08ce 0x25c204ec05f073a 0xe442398a5d0b4a 0x17c04e89e70122) (w 0x1e0c2ed8da280bf 0x1abc16389fe813b 0x299421484370606 0x1014337847908fe)))))) (q (q (q (q (q (w 0x222c494834f0382 0x2740848101020e 0x158462589231136 0x29b44b885a5103e) (w 0x13cc27c878709a2 0x13ec044808f011a 0x19bc3578a64813b 0xec42b0836f01e2)) (q (w 0x5dc2028928817b 0x27405e85811b46 0x25c42d2881f0ac2 0x13cc047808d0112) (w 0x1e0c62584fb09f2 0x2763c384d114da 0x26c435a842f1a3d 0x23c0468089013a))) (q (q (w 0x312c27d84f909e6 0x250c08885908113 0x22d4050815714ba 0x15fc1e18bfb1116) (w 0x38c12a86b70d72 0xdb419289ff142a 0x26c43ad83390676 0x1ad449e8667139a)) (q (w 0x174c1828a651c26 0xffc1cd8c650dd6 0x14d404489e70122 0x2c4c5978a6d0a6e) (w 0x208448e8ae51246 0x1ab43c384d11242 0x29c2044ca291896 0x4ec02f80890332)))) (q (q (q (w 0x16b44b8405f80be 0x12143cb405f80be 0x15942b184b7116a 0x22d2044c4c90eda) (w 0xf3424c869718de 0x25c2046c7630f3e 0x17e02f8a590b56 0x13a2047c26909d1)) (q (w 0x9a400040918932 0x2304031827e813b 0x9344658e31108a 0x2f61d8834b042e) (w 0x55e13881dd0001 0x33ca154c1d50149 0x16f416c43058d8e 0xdbe2e58b628693))) (q (q (w 0x12842538451109d 0x3a02217c8a1073b 0x57408544498036 0x11660ee88448217) (w 0x8d2233c2550e41 0xa5a11ac00d002e 0x17c403448d833a 0x12be02f88a88937)) (q (w 0x22ba25ec05f1015 0x17c42f44cf80be 0x139602f880489a3 0x2cf2273c05f0df5) (w 0x17c66e44eb80be 0x10f602f843c89db 0x2dc2279c05f1655 0x17c23844f980be))))) (q (q (q (q (w 0x13ee02f8da688e3 0x6fa0e7c05f039d 0x17c74d41bf80be 0x141602f8edc89ff) (w 0x16fa28bc05f1565 0x17c68e451d80be 0x148e02f8d988a3f 0x2b0a298c05f1e5d)) (q (w 0x17c68a453580be 0xb5e02f82d68a6f 0x4f2299c05f0a65 0x17c294413d80be) (w 0x2de02f80b68a53 0x12c20c9c05f0325 0x17c04144b180be 0xba602f82e88107))) (q (q (w 0x382024c05f0091 0x17c05140e180be 0x8a402e89b480bf 0x28c02e89ea8147) (w 0x14e6400849a8147 0x39822a3ccb1174d 0xa3466b45498b46 0x1e7c1e245518396)) (q (w 0x11dc0f48d4c878b 0x154e0cc83030b7a 0xf3e1e68561079d 0x522aac3d11321) (w 0xeb43be4015890a 0xe4423945578696 0x15841e684990b26 0x2a0a2b5ca8908e7)))) (q (q (q (w 0x312c35a857188e6 0x15ee2d285ad0ad6 0x29fc2c6ccb11895 0x163c6dc857a8b1f) (w 0x5d22bdc5ab04ca 0x4ac43481cb051a 0xa344e54175898e 0x21a422485918ac6)) (q (w 0xfac26e86bf0c06 0x1666109877f098e 0x15ac62585a98d5a 0x16942d682651b72) (w 0xa542c945af8af6 0x244261892b0ace 0xf3424c82690d2e 0x29d46258db90d5a))) (q (q (w 0x16942bd85af14fe 0xdca2bdc5ad0b56 0xdce09d81dd03aa 0xa5c2778b5b1be1) (w 0xe4424c83730122 0x3f450d45af84d2 0xffc20283ed13da 0x7b449b40fd8806)) (q (w 0x1eec37486b9046a 0x121472c88690dfa 0x15ec45141ed8426 0x1eec3de892a846b) (w 0x27ac35189d08b77 0x15ea2dfc3ff0806 0x1f2c11a45cb8f96 0x5922e6ca2d046b))))))) (q (q (q (q (q (q (w 0x139a0b2c7bd02a6 0x9a22ebc5190d9e 0xc943a387450612 0x1e9c35685cd136a) (w 0x1c3406e87cb0e0a 0xa5449545db88de 0x1d1c3cc86970e0e 0x16b42d2826914ea)) (q (w 0x1ab43578cb1064a 0x176c0148a790e1a 0x38da2edc0dd0f4e 0x2640c2818b029e) (w 0x326c40782ce829f 0x62e20c892b1262 0x17b64078e431055 0xa6402280bf0149))) (q (q (w 0x17b416c82cf0a4e 0x1e43b0814b0316 0x234c116863d114e 0x330c0b2814f032a) (w 0x11604c8419069a 0x112a05fc3ad08cd 0x1044193849f03ba 0x1fb40d782868317)) (q (w 0x24aa143c06708c2 0x25d2233c6fd0e06 0x332c4da45ed8126 0x17be2de887f13a2) (w 0x1f9a2f9c0630505 0xe7a2fac79b03b2 0xbdc05245f78d96 0x23a43db892a8bf7)))) (q (q (q (w 0x1e7440687e3131a 0x1bfc49545ff8fd2 0x312c53f460f8e0e 0x184e5d48a788c23) (w 0x2e3215ecba90579 0x2e9c5014615841e 0x18662d682908c2f 0x2cc17185cd0a2d)) (q (w 0x1f3c23c847719de 0x242c48b8b2f1136 0x1eac3c38a2d128a 0xf1c0c781448c3b) (w 0x232436888390796 0x223c31685eb09ca 0x13aa0a2c5191246 0x1f3c67786cf05c6))) (q (q (w 0x11e423b80b3028a 0x1eac3c38945147e 0x18a427241458a32 0x2cbc61c87cf0d9e) (w 0x1f1428c81451126 0x28b451f861d08fa 0x17320a2c7ab0f0e 0x10dc32f418f88de)) (q (w 0x13ae14a829a8797 0x16942d68a7504d2 0x188e75981da8bd7 0x1edc15585551bde) (w 0x263c06b82a28c4f 0xa1c34f42a39e52 0x1ee45d38cb10d5e 0xa8c3ef828794f2))))) (q (q (q (q (w 0x25f45018097069a 0xf6c47489308c63 0x10543dc834d0c62 0x9843be46318b9e) (w 0x7cc1d3873f06f6 0x32c430b87b9069a 0xd220f9c4150442 0xa6405280770c1e)) (q (w 0x6bc1ed82a11256 0x1ee41a683dd0b9e 0x36c0f94077882a 0x1dc11688d301be) (w 0xf7415188f30fba 0x1de20a87b9069a 0xe8406fc5ad12e9 0x1de3f0807683e7))) (q (q (w 0x1dc31886211295 0xd3420a87b903e6 0x8842c741f3835e 0x1140ac42618546) (w 0x309206bcb2501ae 0xa641ed876104c2 0x6bc06b834d082a 0x5cc26641598b9e)) (q (w 0x344c1c3859b0eca 0x10542c6822100ce 0x5640528a7f069a 0x173c31280d70546) (w 0x183c16840d7835e 0xf4c2c6822100ce 0x6bc20a8a7f01ae 0x25d206bc5cf0546)))) (q (q (q (w 0x9864da81598af6 0x26d206bc1f301ad 0xed413041f38af6 0x18bc37885328547) (w 0x2b9446c87c101e6 0x16c448e89210bc2 0x29e41728c39132a 0x20640c580c30372)) (q (w 0x28fc3d582a3064e 0x10a4302834d082a 0x112c05381b5109e 0x29fc2238a030f26) (w 0x292061c0d700a6 0x982079c1d503ba 0x14c53e80c3019a 0x16f43a4405381ae))) (q (q (w 0x29fc3c88c388187 0x98630281db052a 0x280a151c7871871 0x29fc03b845d050e) (w 0x11e44498b2f0546 0xf845f182990852 0x10543af87610f02 0x6e406b8605069a)) (q (w 0x9240228995080a 0x29f40298a2d1dc2 0xc9e1178c68850f 0x76c23d88e91255) (w 0x35c0e287b900ee 0xd26770834d082a 0xd2453f8b190545 0x265420281b90c0a)))))) (q (q (q (q (q (w 0x28b47708249008a 0x16321a4ca7d00a6 0x2ec501855d064e 0x29fc0528495086e) (w 0xf643dc85bb0532 0xa1c1a4842907ba 0x35c1a684150352 0x3bc2143c053145a)) (q (w 0x19c0ce82970a5a 0x29d414a81f51256 0x10540e289750b4a 0x26d41108287069a) (w 0x14c06b8ee10b9a 0x23a4310405394fe 0x1dc0ed8be31256 0x71477080530f72))) (q (q (w 0x14e1a6841501ae 0x1ab43578b1714f1 0x36e44da82210f4e 0x14c2aa87890c42) (w 0x25d203bc4150f72 0x1e6c06bca750b4a 0x14c3dc80770fce 0x29f4202847c80a7)) (q (w 0x63c4da40778dd6 0x1dc19285f6831f 0x26542028ecb0c3a 0x30945018ec3086e) (w 0xac40c782210aba 0x14c53f846f082a 0x63e2028bf080ef 0x1dc3c080f514f1)))) (q (q (q (w 0x1de53e805314fe 0x364421487951405 0x16b42fb86eb15d2 0x7163d584050382) (w 0x1146e486191255 0x88419281c5132a 0xa41a684151962 0x14c53f86a30d72)) (q (w 0x14c53f8c4b00ee 0x16b40c5404594fa 0xca42bd89b5076a 0x14c0228a2d12ea) (w 0xf3424c8c6e808b 0x17ac3578a7500a7 0x1e3453c87a70b4a 0x10ba03bc9750c1e))) (q (q (w 0x5120c5c421075e 0x62c51683ed0862 0x11450c82b1132a 0x2114227810e828b) (w 0x106c43280cd021a 0x63a086c3250442 0x43451680290862 0x245c44d84ad136a)) (q (w 0x5140ae83f908fa 0x43e53c80451432 0x16b40c781db1bc9 0x2b841de41458f6e) (w 0x5144ba41c58d5a 0x29d20a2c60f0f3a 0x1e9c155878b1bde 0x226c0a242879b72))))) (q (q (q (q (w 0x29fc3d887c3122e 0x16c403b8a03021e 0x11450c83f90c1e 0xa6620d8398828b) (w 0xa92143c6b5050d 0x26d46898cc31752 0x5144ca8421050e 0x29fc3db8299145a)) (q (w 0x183c2d88a79021e 0x76203bc0771406 0x90c469410f9dc2 0x1e043bc8351069e) (w 0x29f43828076828b 0x32c41928bfe80ef 0x130c68542878cc2 0x154a143c28714f2))) (q (q (w 0x226c53f82ab1dc2 0x1f0c3d389170f0e 0x26d451683ed1b72 0xa663d883250652) (w 0x2b8435682ab0c21 0x1dc14c874d0e92 0xa660228a1914fa 0x152c14c86ad050d)) (q (w 0x69c2fd429980ee 0xd261d78616864f 0xa2c53c88f1078d 0xb6416a81fd045e) (w 0x2ec0bf807e8517 0x20ec16c8d390072 0xca420d8221076a 0xb4405d83268073)))) (q (q (q (w 0x2ec03f417f85b2 0x8b41178cb10516 0x32c203fc42902fe 0x127c1a48db90d46) (w 0x24444448b4b00fe 0x26541fc87c31216 0x29f40228a190f62 0xe44da83290836)) (q (w 0x44a03fc0770532 0x18ea03fc07f1dc2 0x2e741a4857b0d5a 0xd043e0890b15ae) (w 0x280c21485d312ea 0x129c43284a3066a 0x11450c87b100fe 0x26d4194841b14fa))) (q (q (w 0x1fe03b82990072 0x17fc3c5810f14e9 0x32c450182ab0f4e 0x173435180b714fe) (w 0x251451f82651b72 0xfb43e1890b15ae 0x29f43d8807f145a 0x17da03fc0451432)) (q (w 0x43e19280bb9dc2 0x28b41f684310c39 0x26d403b810e82ff 0x213c24f407780fe) (w 0x164a03fc4531582 0x57c272410f83b2 0x14642db86d10c5a 0x1f141e383c908f2)))))))) (q (q (q (q (q (q (q (w 0x2b5c48b88251126 0x1e9c05b84b11102 0xd043d883ed0856 0xe4658415f8f1a) (w 0x1bac35686a3050e 0x57c51687a700ee 0x1e3451f894500ee 0x151a01cc0451432)) (q (w 0x2132143c22f0442 0xc5418282d91986 0x29e41928c0b0a7e 0x2e9c35986af136a) (w 0xa1c01c80770dd6 0xa2e1fc8d9c850f 0x139a143c2871405 0x2e9c36885190d5e))) (q (q (w 0x2b941e3828b0f8a 0x1ec444988951112 0xe7a14cc42b0682 0x266c1818ba70d5a) (w 0x26545168ae70532 0xa1c1f284210836 0xac451f8a030072 0x1dc37580451432)) (q (w 0xa1e1928be48073 0xb5623281e90fcd 0x1dc37582871d61 0x37c13442878f12) (w 0xa02143c287060b 0xec412a83bd064a 0x149430043278442 0x1e0411786528693)))) (q (q (q (w 0x1edc3da892a845f 0xaac1c8817b0192 0xeb4193858f0193 0x1dc37582870072) (w 0x1dc3758287045e 0x1fc086858e80ef 0x62c1d78819073a 0xe41a580770836)) (q (w 0x2a01cca7d008a 0x129a005c84503ba 0xfdc55e404583ba 0x1b2c19787ea80ef) (w 0x436198817280ff 0x55c18c82a90001 0x20b9c26903b2 0x62e0ea817b83ea))) (q (q (w 0x29f437984031669 0x414d81b90ba6 0x2862143c26903b2 0x10341fb89950196) (w 0x16b42d78b028197 0xa6a154c61312ea 0x1c345ad87cd0c0a 0x24427782751be2)) (q (w 0x9a42d28a750932 0x1ab46588b2f0b5a 0x384c3d587a71216 0x9d653c87870052) (w 0x29d21bdc2650125 0xc2c77085a5050e 0x29fc4ba837b136a 0x29f41548a2d04ea))))) (q (q (q (q (w 0xe44e88a790c26 0x1bf4313892a850f 0x84c3c080c90c06 0x15ec1e8846f050e) (w 0x5bc6a887188193 0x70a154c2ab0cba 0x24ac3db86830d4a 0x1e0430182a90dfa)) (q (w 0x7cc0e1c2870426 0x3264da80c9145a 0x17ac53a85c50235 0x11f44858b2f0b4a) (w 0x1eac3c382130b7e 0x11f445d85148237 0x2c7c0658a031432 0x235c1da823d04aa))) (q (q (w 0xe44e8811b145a 0x8a43fe84670dd6 0xa1c0648a7d0f02 0xdec0e18a2c8237) (w 0x32401c811b14fe 0x46e0ed85548193 0x280a064c0c912e9 0x6940d38d9110ce)) (q (w 0x265400081c103be 0x9a453a82910b86 0x25d477085a50bd6 0x5143e5810d08ce) (w 0x1bac6dc89b50452 0x274453e84030192 0x5161438a2d0072 0x28c72c830505e5)))) (q (q (q (w 0x3243e5878106be 0x28b40a282870d8a 0xbf459640a38b9a 0x29d20a2c67d0e8a) (w 0x169417582690316 0x14544ba8a031dc2 0x2b5c58f8a19047a 0x514375847d1216)) (q (w 0x8a436388d7065e 0xed406587810f96 0x28c53e803913a2 0x2a44da40a3850e) (w 0x12a2051c0c90146 0x103c4328e07022a 0x174c15740cb875e 0x51677081dc822b))) (q (q (w 0x2c20e1cdb90191 0x754052831904f6 0x70c4da86c71dc2 0xa1c0518a7f028a) (w 0x115422b88fc8163 0x516114832f094a 0x3aba0e1c7350001 0x28c53f80b1028a)) (q (w 0x3aba058c2870192 0x2c606480b1076a 0x24aa0a2c5371c95 0x2b840644287835a) (w 0x1acc2f689b48553 0x29fc06480390552 0xe60588a2d0146 0x3082051c14d0149)))))) (q (q (q (q (q (w 0xe44f580b19bd6 0xa5c2e184668193 0x71c13485f70002 0x17a428e42a98372) (w 0x145c53e84750516 0xc0c1548479085a 0x27ac1f38945147e 0x26d450c83430072)) (q (w 0x29fc0f4887e8517 0x10c40dc82a90002 0x99c23b847f04d2 0x99e01c89eb07ce) (w 0xc3c4e887050175 0x29e413383030516 0x1e9c6dc86af136a 0x3740648abf1222))) (q (q (w 0x2ee01c89eb1432 0x2ec44a8ab50161 0x2c601c89eb1432 0x9a40e9817b14e9) (w 0x21fc4ba8ee10b4a 0x119c14885ea8177 0x2ec4ba8ee10bee 0x2ae453c40bb932a)) (q (w 0x27ac06e89b50176 0x2c66dc80b10072 0x23a05dc1e90185 0xacc28b408f8d96) (w 0x34344de80b305ba 0x2b9423b8a2b02d2 0x248c48e889b111e 0x10c43d883e70676)))) (q (q (q (w 0x2fc13a89d08193 0x3243e7870d0bb6 0x10c44da805f1406 0x3744a28a3f0b9a) (w 0x1ec401c89eb08de 0x183c04940bf94fa 0x1dc44ba82f10c4e 0xf4423789b50622)) (q (w 0x274430787488127 0x10a41388ccb0bde 0x27ac341828f0e4a 0x17fa064c2ab0072) (w 0x32c205dc60f0176 0x3743d385a51cc2 0x17c501809304ca 0x29fc51f894514fa))) (q (q (w 0x5a601c89eb017e 0x12411e81630d55 0x99406e8945147e 0x58e0ce892a8093) (w 0x76c06480bb0f6a 0x5a402489d10bfe 0xaac02f8a030126 0x28fc53e80bf14fe)) (q (w 0xe44f5833b128a 0x12650c80b11dc2 0x26544e88f291431 0x17e202840307da) (w 0xdb2049c0e901f1 0x1a52016c02f005a 0x34e2017c3bd04aa 0x1abc54b40b18276))))) (q (q (q (q (w 0x1e9c2d2856b0cde 0x16b45f98a1314fe 0x174c4e540bb9302 0x1bcc3e28561152e) (w 0x57c14c8ae51512 0x2fd457488950b4a 0x29fc52a895b0382 0x2fe3d8842b1302)) (q (w 0x268205dc34d0175 0x29fc2d68177017e 0x289454e83ed1302 0x28e45078a130176) (w 0x2fe1f680be8193 0x16942c085611511 0x2fc4d0810701d3 0x2a744c08a7f0f06))) (q (q (w 0x2ee05d8a2481f3 0x283c51c80c901f2 0x7bc45640c99426 0x1e0c58a8b7b1c2a) (w 0x62c12588fc81f3 0x2a2436582691b9a 0xdf44c085ad0b4a 0x42445683b501f2)) (q (w 0x284c53f80c90202 0x9a4146807e82d3 0x5ee4c085ad01d2 0x5ea0f7c2291cb1) (w 0x29fc3c180c902d2 0x2fc05d40c99426 0x2a745098a0f1342 0x41c0bb80e88177)))) (q (q (q (w 0x284c53f87831302 0x2ec064846f0612 0x26042d6813a8177 0x2ee06480bb1472) (w 0x47a05fc5ad1301 0x3e40c5817b06fa 0x29fc1348a890f06 0xec44c085ab0b4a)) (q (w 0x22e2064c13b0176 0x3a63d1884510d6 0x2fe51c80bf0191 0xd2c2d2876b1511) (w 0x404023824d0762 0x29fc3c182450212 0x2ec05f89810b56 0x9545fb8c28817f))) (q (q (w 0x260405d83b11752 0x2fc1148a971c2a 0x2fe3648ba08177 0xe22064c0dd183d) (w 0x23fa07cc3b304aa 0x4ec00541698276 0x2c09d849e8017 0x140a005c3b3065e)) (q (w 0x90a0bdc1010212 0xed44b042438456 0x3640aa424b92d6 0x5562d6897e81b3) (w 0x26a44c18efd1369 0x257c02a88d084cf 0x9a43a1405592d2 0xa2e0b7870504eb))))))) (q (q (q (q (q (q (w 0x282154c269052d 0x126a127c443049e 0x14a2178c30f060e 0x12da049cae50126) (w 0x72c4e542f38aca 0x15843cd810e860b 0x4f61a3813c821f 0xa1612682170509)) (q (w 0x27c218cc05d14e9 0x1acc33b43439572 0x230461d43478d5a 0xe261d98451108a) (w 0x47a0d5c1ab0ba1 0x69400680170476 0xecc1d184a509b2 0x1d3436b821a801b))) (q (q (w 0xcb44b7411f8e96 0x2e2c73685808437 0x158426c83a68477 0xcb63bd876d0aca) (w 0xe6642284870219 0xe7e09d80f30949 0x1ac03483410279 0x2c54084889080d3)) (q (w 0x32612080c880d7 0x1f209ec7890fa1 0x664147407d84be 0xfac0f28eb48743) (w 0x36e423943a384d2 0x72c63d43db8b5a 0xcfe2c8812b067e 0x258c2d283db13a5)))) (q (q (q (w 0xf6e4d1887513a2 0x1e0c5bd806b1ddd 0x5dc48c43e78762 0x91446d82170b5a) (w 0xec44b18423020e 0x27441ed83e70f06 0x1f21fcc9c310ea 0xa3445a813d075a)) (q (w 0x1e0c46d85810b06 0x1f61a5866f0762 0x274c3d18e3105d5 0xdf4023824d0b4a) (w 0x16b403e81090202 0xf6c1d883e707f2 0x27444b189c30696 0x2fa03ec9c910ea))) (q (q (w 0xef412740bf8cae 0x110c1c880a0827b 0x1b844e9424f84b2 0x3743d386af0b4a) (w 0x9663bf89d700fa 0x1abc2d2847313a5 0x2bba1edc0dd0f4e 0x4ac2c185d301c6)) (q (w 0x2bd41fcc4c70ac2 0x16b44e383db13ae 0x1f44d189db04b2 0x21d44e8425992c6) (w 0xcfa12cc25907b7 0x16944e985610f46 0x258c12c83530b5a 0x11ca12cc87513a2))))) (q (q (q (q (w 0x27442d6833f92e6 0x275c03e85a513a6 0x9664b1887504b2 0xb8e17682e308ed) (w 0x1512176c2690e8d 0x1ee41d0442d8332 0x1f44178258885f 0x1e9c6dc85a888cf)) (q (w 0x274413280dd0b5a 0x119c4eb82590b56 0x274a03ec96300fa 0x1f9c0ed861b0b46) (w 0x1fc43ce84530f6e 0x72c154425980fa 0x11ee3f880f308cf 0x1d843bf87d1051d))) (q (q (w 0x1f43f8845301ba 0x1fc43da8c36851f 0xc4441789a2892b 0x1f44b986e70ee2) (w 0x1dc45a983568623 0x16b44b144d981ba 0x1e74702847b0a2b 0xc444eb84d900fa)) (q (w 0x1f424a8c7b051e 0xc4607982ae851f 0x9664e88259051d 0xa3e12c8c4b13b9) (w 0x2e03e85150015 0x11ee4d1857b12c5 0xe7c4e987a31c75 0xecc4b185ad0b4a)))) (q (q (q (w 0x1f4237847b16d2 0x16b4128839e892b 0x2da41d989630502 0x7f423d807d08de) (w 0x26f448b8b130596 0xa3c3568495138e 0x96423d428f84b2 0x125609d85f68597)) (q (w 0x2da44b186eb0b5a 0xa3c165807d08de 0xef41c4428f93b6 0xe6400542cb84aa) (w 0xa3c23d807d0596 0xf9c23d400b84b2 0x96600589c313a2 0x2114229810d0595))) (q (q (w 0x114c12c848708f6 0x3144153410d80fa 0xd2c03e83af0952 0x966086800b1386) (w 0x116c68281eb00d5 0x270c3c1807d075e 0xe7a035c9d10016 0x258c44885ad04ae)) (q (w 0xebc1b481090202 0x96408689d10f06 0x96603e800b1386 0x15843d188a51339) (w 0x9640f5837d054e 0x1e0c03e83af00d6 0x4344e8800b1386 0x7e43d182a680d7)))))) (q (q (q (q (q (w 0x270c03e810d00d6 0x754254400b8016 0x1f6062849e80d7 0x127a005c8750015) (w 0x1ae09d84a100d6 0x19e2062c4a90945 0x1d9c6bb410d868a 0x84c0b7868084b3)) (q (w 0xb2e2d58028851f 0xa642db851909e5 0x1f0c3e2819701a6 0x1ec41f680b70792) (w 0xe5c44a8ae51112 0x10ac1a0889315ae 0x10cc75e40d38f1a 0x21d42c889d0832f))) (q (q (w 0x1bf463d42998a2a 0x120c14c85150396 0xa640e58c7b0caa 0x6641d242998a2a) (w 0xa640958af4868b 0xa6643a89d112c6 0x1e341becab908e5 0x2c4e2829913ae)) (q (w 0x2e28a83db054e 0xa662b083cd189d 0x1e0c26481090b05 0xe266378c1a854f) (w 0x164409586c50fd5 0x55c2f2439984d2 0x2fa1d2c1d90bea 0x74c05142198432)))) (q (q (q (w 0x1de37980768147 0x3a320e9c0eb12a5 0xe4404843c99ab2 0x18ac0b843db84d2) (w 0x17840e38b3487cf 0x8e62de82388867 0x2a22dc5e11b01 0xca4005447b8822)) (q (w 0x121e2d589648907 0x27b42d68ba908e5 0x12862d589eb0b4a 0x13263dc86210fd9) (w 0xd0e3c4812b0685 0xa340e583451999 0x76458885750686 0x16944f685ad0f36))) (q (q (w 0x27c21a1c5ab13d6 0x1eec25087a31476 0x10dc4f089df06a6 0x245c44d818f19c6) (w 0xa340e58c65199a 0x27b42b085ad0ba6 0x27d42d589eb0b4a 0x5260a4834313ee)) (q (w 0x52409584a113e1 0x16ac4f585a513da 0x128635784728293 0x5dc095837d13e1) (w 0x16ac4f58149130e 0x1e1c2d685a513da 0x312a0a4c34313ee 0x16944f685ad0942))))) (q (q (q (q (w 0x21a21a1c5ab13d6 0x33342bd89a50d92 0x131c2c889cb0396 0x1f2c1a189f10efe) (w 0x16944f685610b5a 0x2f1a1a1c5ab13d6 0x1ed43db8ccd0396 0xd0c4fb8117074a)) (q (w 0x27b42d6814913c6 0xd0e2d589eb0b4a 0x66414d43a592ca 0x150426744d984d2) (w 0x13fc25e8d9d0a6e 0x363c18784031b6a 0x13fe42d8d0e89e7 0x140e281850d05f1))) (q (q (w 0x29d2112c2250015 0x13ea286c9770b56 0x36d417487af028a 0x2bcc00541458806) (w 0x13ee2d5897a85d3 0x6c00880190969 0x87610e800a8a2b 0x13e2117c22f0015)) (q (w 0x11d44de805b0bbe 0xce43d5844107e6 0x2444439888915ae 0x2a0a02dc5d5157e) (w 0x13fa1f9c6b50932 0x13fe4cf84f98522 0xca619484110945 0x32c2208c5a512f5)))) (q (q (q (w 0x3fc45b451d8596 0x1c140054525820a 0x794552808e8a53 0x3d607a8040811f) (w 0x1b4a296c4c70cfd 0x325c2b18ea5017e 0x8a40f7852d0e06 0x181a05fc6c70efe)) (q (w 0x11f46d284c70dd6 0xce428088731216 0x10405f8965087e 0x1b1c451877f0f56) (w 0x2aaa05fc0f512f6 0x36140fe80e30ba6 0x23c33f86070b06 0x310a280c6c70efe))) (q (q (w 0x25a44d989270852 0x2bbc4af8427025e 0x325c14685f10b8e 0x11bc4b285010e06) (w 0x1e8c3638869062a 0x226c2b0858301c6 0x36142e987c5122e 0x259c263808f0efe)) (q (w 0x21c02088a3017e 0x25fc3d580f512f6 0xec42348b7a825f 0x1e8c2c1812f0da6) (w 0x259c263808f0ac2 0x25ec3bf8087017e 0x228c3e5846f01ea 0x2582043c97f0082))))))))) (q (q (q (q (q (q (q (q (w 0x1e1c043808f9b6e 0x9c43a340418082 0x5bc5d640878662 0xe4434d40bf8466) (w 0xaac3c5897701eb 0x4be3c487871302 0x306c09182a70a05 0x15843c184cd08e6)) (q (w 0x1d409784430da6 0x1e2c4bb87871302 0x1d63c480dd12ca 0x48e0cc81d90aa9) (w 0x1e2c4bb87711dc2 0x1d43c487871302 0x4be474800a80eb 0x2604155807501e9))) (q (q (w 0x1e243c589770f0e 0x220c48580e080eb 0x3863c6888d1112 0xf1c68682dd0a2d) (w 0x11e450080b301c2 0x10ac1f687b101a6 0xe441b940d38682 0x211424f40e184d2)) (q (w 0xb76020896a8467 0x9b2198c6c51e79 0x162c00541338266 0x11a601c89ea84db) (w 0x127e13486c50e99 0x9aa058c0b10015 0xf1c3e382b50566 0x22144128ae51022)))) (q (q (q (w 0xd041208b9d1102 0x22da135c3f70f62 0xb3c00542b3854e 0xb3e1b8800a856b) (w 0x1f21b8cbd10015 0x111c3048bd5081e 0x109e1588426878f 0x2a20dc41b0015)) (q (w 0x106400544218842 0x107e20f800a8833 0x2a110c2210015 0x8c40054325864a) (w 0x8b6116800a8463 0x2a10ac2150015 0x105400542238446 0x1406383800a882b))) (q (q (w 0x108a281c6ff0015 0xb6400544238562 0xb46168800a85b3 0x2a156c2b10559) (w 0x1ec005452d8e12 0xb4e169800a80f7 0x2a11bc2b1046d 0xa7400543218642)) (q (w 0x1e603c800a853b 0x2a299c7010015 0xb0c00542a18542 0x1ce039800a8587) (w 0x2a00fc01f0015 0x3274005453f97c2 0x1516413800a8a83 0x334a2a3c84f0015))))) (q (q (q (q (w 0x365400545538562 0x162e479800a8ad7 0x2a2c6ce450015 0x264005458f9076) (w 0x166e1588aa88133 0x2a1c6c38d0015 0x3a640054315862a 0x16de497800a8b53)) (q (w 0x2a2aec55d0015 0x395c00545bd90aa 0x1c6038800a8b7f 0x2a2e8c98b0015) (w 0x105c00541838306 0x13e158804e882f 0x2b522acc5590015 0xac426945db8562))) (q (q (w 0x1796565800a89a7 0x2a2f5c6bf0015 0x1c7400545ed8d72 0x17d635b800a8bdf) (w 0x2a2fdccc50015 0xac422445ff9936 0x336066800a8893 0x2a1cec39d0015)) (q (w 0x2504005406780ce 0x40e081800a8c03 0x2a1bdc2b106f5 0xc9c005428b8516) (w 0x6560ca800a864f 0x2a303ce090015 0x183c005414f829e 0x30e061800a8c13)))) (q (q (q (w 0x32307cf190015 0x8e4005400d8562 0x2e194800a8473 0xac6293852b0af9) (w 0xbca0b2c1650329 0x11c4824195845a 0x184600c80110653 0x6560c18195070d)) (q (w 0x1054081860105e5 0x40410442f38ee6 0x13ec53c42098212 0xc9e35783268c27) (w 0xe7a308c01b0c21 0x33aa08fc13b023e 0x6fc0a246178a02 0x6fe2018958828b))) (q (q (w 0xb0622581dd0581 0xce44fc8b85004d 0x3954308444b88de 0x5d22a0c5410832) (w 0x25cc54b41758efe 0x11cc4e086cb02ea 0x16ac53f85a51512 0x15320bac57b0b5a)) (q (w 0x15ec4e0454d833a 0x2ee0ba89f70176 0x18320bac4031d1d 0x874136419f833e) (w 0x18663b38a9e84db 0xb522a7c4030a9d 0xc942fb42d58f3a 0x13362b084cc8c3b)))))) (q (q (q (q (q (w 0x40408480470da5 0x1e0c30785f5008f 0x189e29486528beb 0x73e0e781bf0935) (w 0x175a041c1bd0105 0x1eac3e782a30b66 0x158c179449b88fa 0x4ec160806a85e7)) (q (w 0x18ae0e582ae8583 0x2a290c79b0a41 0xaaa005c13b01e6 0x2ec4c0462d8d5e) (w 0x44e08987d28177 0x11a317c0e10551 0x1e0c2e883bb0bf6 0x2efc18581448ba3))) (q (q (w 0x5dc3e9414582ea 0x107e20f87d28bf7 0x2ea07bc0f712a5 0x6ec279411b8236) (w 0x224c5df8479031e 0x10144408ad715ca 0x13ce2d289608377 0x1abc35682bb0ea1)) (q (w 0x9a421642bb8222 0xe5c11e82ba885b 0x1f0c3d38757072a 0x224c44a8ad715ca) (w 0xaee20186f30f1a 0xaf416b82671349 0x70421683bb0176 0x363c4b083030b56)))) (q (q (q (w 0x24b44d682bb08f2 0x100c4d386af08de 0x10bc4d44267937e 0x10a421b842b0176) (w 0x99e35789a704ce 0x198428e84730ea1 0x14ac14b42bb8d5e 0x6e42148c9904ee)) (q (w 0x26fc201847f1b1e 0x1dc48b889b0332 0x1c5421689a90606 0xaec05d8199000a) (w 0x9a413383ad137e 0x7e203bc6610d5e 0x47c3a5884505fa 0x62c25483db0182))) (q (q (w 0x1e8c09d826909e2 0x47e2d589608183 0x5dc133c5ad12c1 0x1f4c08387830b02) (w 0xaee08f89b50ac2 0x29bc4dd80770f4d 0x26dc3c585a302ee 0x107408389ab0576)) (q (w 0x47c4da87d31e72 0x3a9425089ba8577 0x47c4da87a70ac2 0x131c2c8826c85af) (w 0x9b41be89ba84db 0x13cc4db82d7008e 0x108c08f89b50f06 0xefc23782bb02ba))))) (q (q (q (q (w 0x26dc34e810e85af 0x1e1c3c5810f8176 0x47c4da826705ae 0xe562b08ea485af) (w 0x4ac43481cb19d5 0x131c2c88f3d03ca 0x1ab403b89bb07d6 0x43a1cbc9b50f06)) (q (w 0xe5c62587a70b4a 0x47c4da89610b5a 0x43e16b89a9082a 0x26ac3f881730ea1) (w 0x3020b9c10f04ce 0x3a9c26383a30d8a 0x43c4d5811f136a 0x12a41cc40c182e6))) (q (q (w 0x17744dd83a30316 0x4ec13480c1134e 0x43c4d5811f136a 0xbe413440c184ce) (w 0x15fc2b184f10006 0x8dc49b82a7006a 0x251c10483690bb6 0x26ec5a3890b165e)) (q (w 0x47c4da878307ca 0x1ec420d82bb02ba 0x26ac20789a9137e 0x5cc05d8787021e) (w 0x3041d6834b0722 0x82629d83308007 0x4ec13480e10001 0x18141e789b70b46)))) (q (q (q (w 0x242c2208b2f1872 0x26ec0018b47134e 0x26d41f280c10412 0x26a44df841b023e) (w 0x1e1c08789ab081e 0x26ea001c1730176 0xddc4d382bd1d46 0x2ec00183af06ea)) (q (w 0x47c4da83e502e6 0x103c4d489bf0836 0x592001c10f1356 0x14f43e940c18b7a) (w 0x41e08387d2821f 0x2ea0b2c2230b7d 0x14b449541739896 0xaee5b08afe846f))) (q (q (w 0x88e03382230569 0x354c51b42b58472 0x57427c42d793c6 0x11fc3ab8d6e8663) (w 0x2ad404942bb8576 0x10a429087ea8127 0x6e423f84790606 0x136413486ad0002)) (q (w 0x7643d388950332 0x25fc63c80930b4e 0x2ec06e892512da 0x24e2cd856d00ba) (w 0x28b21b4c59f150d 0x1acc4dd40498092 0xb2c53c43758d5e 0x306c09643979466))))))) (q (q (q (q (q (q (w 0x1d2a096c1a5117a 0x3ac4f541a584d2 0x16ac58140ed81da 0x96c15683008733) (w 0xa5a156c6c3092e 0x1fa20a6c271029a 0x231a1d1c1e908ca 0x9b43bb85650c0e)) (q (w 0x9b63bf89cb0256 0xa6c0ce85131255 0x3a61d980e88777 0x31aa1dfc3ff0795) (w 0x103c16043eb8812 0x10ae24c8f3c8847 0x1acc3568265046a 0x16b44bd42358176))) (q (q (w 0x8d41cb8473085f 0x2ec35986b508de 0x158c4348e8a846b 0x128626387650c06) (w 0x2a8427cc5f10fa5 0x1c0c74585910866 0xc2c250877f10d2 0x131c0a885eb0dd6)) (q (w 0x84c54380fd0632 0x1acc35682351506 0x319207ec0bb0d6a 0x8d62e981770c6e) (w 0xc6605d857b0081 0x25ea250c5c70b09 0x1ec6b645138af6 0x2b941cd407b8bf2)))) (q (q (q (w 0x144e35a85128a3b 0x93c2b085950565 0x4ec2cf8038849f 0x1940298c868567) (w 0x4ec24c84ef052e 0x25da290c26901c2 0x2fc29082b30af6 0x1ab413287810426)) (q (w 0x562159c5130d66 0x15d20acc2b30b4e 0x16b44b242b38b46 0x24ac38683228a77) (w 0x2cbc30285c30f9a 0x174c632890b0002 0x29f43d582690f0e 0x54070840b052e))) (q (q (w 0x14f653e813b04d2 0xa1a2bac13b0c5d 0x14f43e985750522 0x27ac134813b002a) (w 0xd241ed8368850f 0x4ec13480150662 0xcc42e180008663 0x1ab401080e104d2)) (q (w 0xc642ba813b0d66 0x144c0ac8ee1050e 0xa1e35680bb0d66 0x564143857b12c9) (w 0x5642bd896a82b3 0x1b4c25041598632 0x25944b3821f0aae 0x180c4348c970ac6))))) (q (q (q (q (w 0x1374263877f0426 0xf3439342878b5a 0xe2c2d182b313da 0xa1e26e8213050e) (w 0x1f0c48b8d4f1d49 0x11242b182870812 0x1bac26e81fd0f56 0x84c30185eb02a2)) (q (w 0x8243bf84c710d2 0x2ec359851302b2 0x5642cc82650d5a 0x99435686b30a26) (w 0x212c0aa8590850f 0x564143821302a2 0x54635686b30a26 0x1aa03dc4c100f5))) (q (q (w 0xebc09d886508b2 0xa1e14a800082b3 0x652159c13b0b5d 0x6563c1858104b2) (w 0x5120b9c15102e5 0x35120a2c8971222 0x36e4285808d008e 0x1e6c2b087830efa)) (q (w 0x168c2d38a8314f2 0x9661a681730f72 0x349c1ef841107e5 0x9943d38db90d5a) (w 0x5cc3e5878d0716 0x2dc12c8a1e82e7 0x220c6358db913e2 0x100c0b98145157e)))) (q (q (q (w 0x2de4a88a4b152a 0x30420a2c0eb0281 0x126435e41738eea 0x9664da8a751406) (w 0x53a18cc1d90175 0x290a0a7ca190832 0xcc606e8a3f06fa 0x16944db833f1c3d)) (q (w 0xdf617187108693 0x12c33883610271 0x12e19c833d097e 0x844077802d0061) (w 0x2bc05580318096 0x10ec276851f08fe 0x13f41be87cf0872 0x39406e85ab09ea))) (q (q (w 0x13dc018404b91ea 0x2bc05587cd0e22 0x2ec21d84ed0c16 0x2cbc5a585ad085a) (w 0x1f0c4858911122a 0x2ea406e85ab0eae 0x39440b88f5119e 0x11fc18184791626)) (q (w 0xc61ff889b0a3e 0x3743d58b0703fd 0xd863ae87c281df 0xd843d485ad0741) (w 0x202440e80ef0176 0xc41b280130406 0x3945d480dd0b56 0x147c23c84291626)))))) (q (q (q (q (q (w 0x3752009c3ff1136 0x2522018c0dd0eb2 0x13a1b0c94508e6 0x10b4192887f0746) (w 0x3ba1bec62d0332 0x10e400985b90096 0x2ea406e87cf0f9a 0x226c4858b2f122a)) (q (w 0x26bc4888b4b102e 0x245c589803101ca 0x4a025c3ff0f86 0x12c171871109fa) (w 0xc41be88f50176 0x2c4c1a480e5135e 0x1e9c48b86b51136 0xd841ff80dd0f86))) (q (q (w 0x4e2d58ba90b4a 0x10a422e865f1409 0x2ec09183a11436 0x4c3d487ab0f62) (w 0x16b45d483ff0b4a 0xc655c83608027 0x28c03d81ad029d 0x1d1c24284970c22)) (q (w 0x1f4c2d8847f0606 0xa2425780e3026a 0x3944d7836d0dea 0x1bac1ff889b1626) (w 0x9a437686f10de6 0x169400980310d82 0x1abc35685ab0b5a 0x2ea018c0dd0f4e)))) (q (q (q (w 0x9a421687471a8e 0x26dc2398e1e8097 0x10ec2d98b3a80f7 0x1eac0e68c650096) (w 0x1ec1be83250176 0x1abc01889171246 0x9a43d386ad0d6a 0x1bac37986f10dda)) (q (w 0x3742d685a50026 0x1694198401387fe 0x4e2d680130b56 0x14541ab87770609) (w 0x9a43628eb510d2 0xc63bf8591098e 0xf6a025c1990175 0xa84284822f007a))) (q (q (w 0x8843a382d905a2 0x1ab44da8269064a 0x1e1c3d385cd0732 0x11bc23481990176) (w 0x2ec02089eb082a 0x1e6201ec4690332 0x1e9c1cc86af052a 0x14a43048a790052)) (q (w 0x1e1c01e872b0e6e 0xf623481990176 0x11bc375817f1825 0x1d1c59682e881df) (w 0x308413482db13d6 0x2cc09a86ad0a2e 0x11e43d385cd0606 0x226c5898cf508ee))))) (q (q (q (q (w 0x2514330849b1246 0xc242188787147e 0xfb40bf87c50f96 0x11bc0248a190f66) (w 0xc9c3d341238082 0x25144da80d31406 0x27ac50c8787147e 0x29e465480410026)) (q (w 0x14e2091c7870246 0xac0c882df03ce 0x24e45ca80b3019e 0x238c23c8ac51b66) (w 0x10dc44d8b13110e 0x65c34580808057 0x10dc3e78339172a 0x1392040c7ab0f0e))) (q (q (w 0x16cc04086290376 0xa8c28c849b0d9e 0x248c1cd87c50f9e 0x1e1c21b802b122e) (w 0x17c4f5402b8f56 0x1694020405f87fe 0x159c78685968103 0x78c0408a750f46)) (q (w 0x50c04f80951256 0x7bc114830905d6 0x11bc3e584690d8e 0xe62040c9eb0f02) (w 0x84c329872b01ea 0x98414882cc8167 0x6e40e08b2f0fa6 0x1eac3e18ae91216)))) (q (q (q (w 0x33e53e805f0082 0x21fc14181310e8d 0xa4c2c9812109c6 0x234c1348399052a) (w 0x135433f886d0a0e 0x24ac06786eb0d76 0x10dc05982690286 0xc2402080811406)) (q (w 0x11a436381ef0452 0x27ac3c0846f0f96 0xc2401e81228103 0x11bc53e87cb08d2) (w 0x1f2c04081f28167 0x106429f40818082 0x1422067c3530a82 0x1d1c42682d30542))) (q (q (w 0x14a41128325062a 0x146429a41218d8e 0x3941cd8d9d1b6a 0x80455a8ae50bfa) (w 0x11fc5e18895041a 0x9641348121061e 0x1f2c0ae80ed0b4a 0x2042e589b506be)) (q (w 0x7240538945147e 0x3b653e805f0082 0x28c0a581f5036d 0x48618e887f1e1a) (w 0x16cc3e6870d0e8e 0xe6c3e285310dd6 0xe645978ae504d2 0xc3c23f8893112a)))))))) (q (q (q (q (q (q (w 0x26d436387ab0f0e 0x29c51f80810b96 0x29f402f80410392 0xc9406741318fa6) (w 0x1f4c0988529044a 0x10a42188a1901da 0x280c02085cb136a 0x126c0df84ae81db)) (q (w 0x1f1436785b30a32 0x2ad457287cf0546 0x2ba44498895165e 0x25140e480ed08f2) (w 0x19843d58787147e 0x20453e805f0082 0x1f142d984ae81db 0x2ad457282a3037e))) (q (q (w 0x1eac4498895165e 0x732098c6ef0dee 0xc0c589814f84d2 0x11dc0c781bd039e) (w 0x26d4363878708f2 0x17c02080810b96 0x5fe4a28a3f14fa 0x5fc44a81310a39)) (q (w 0x17c0208a3f128a 0x4820bfc08114fa 0x1f4c3868747010e 0xe646ce87cd04d2) (w 0x1f1437585370b66 0x2afc59789110736 0x286425e81bf10e6 0x10a4218843b09da)))) (q (q (q (w 0x1b1c3d5878702fe 0x10404085cb136a 0x251451f8a7d00be 0x3674386893e810f) (w 0x9a45978ae50e8e 0x70423f8893112a 0x145c3e988d50b4a 0x10a421d80cf097a)) (q (w 0x48c36387ab0f0e 0x21c19282250a52 0x312c0158a0301da 0x2042e589b50cc2) (w 0x28fc53e805f0082 0x20c23b40cf928a 0x126c491889b08f2 0x1e1c55a8ae50f8a))) (q (q (w 0x6f428b40838f56 0x20c44a847908ee 0x280c0768087019e 0x172c3308c4b0056) (w 0x29f402f80410102 0x7a041c945147e 0x48c112854517d6 0xc0c18387d30dd6)) (q (w 0x2b9423b818f0736 0x1c3c491891d1136 0xefc2d28a0304b2 0x172c4da87ab0872) (w 0x29f402f80410102 0x1042d68082803f 0x18145e4401f803e 0x15a42ca85931406))))) (q (q (q (q (w 0x4f4277803711a6 0xe641e680910932 0x1ab46588b2f04d2 0x384c3d38ba91216) (w 0x4c23483090f0e 0x1f2c00f802914f2 0x286201bc46f14fa 0xdc01e80b301de)) (q (w 0xa400984690612 0x1f2c53e801f14f2 0x16b40cc401f88de 0x4c234801f0176) (w 0xa64ba8a7d14f2 0xde1b68eb706c9 0x2ec01ec37b12e9 0x180c4954041803e))) (q (q (w 0x2ec3b087b50f6e 0x17e0148213003e 0x7c05d85891cc1 0x16a411b40818052) (w 0x24aa041c16f0ca6 0x234c2ac86590bde 0x20e0418231043a 0xd7c0b7804103d9)) (q (w 0xa9446940878052 0x662059c2130486 0x21841b785551d66 0x180c043892b0102) (w 0xf44014821300be 0x1322067c01f0176 0xaac1e885550e7a 0x1bac15d81b90c46)))) (q (q (q (w 0xa3c33d80350076 0x26d418580cf0996 0x21c4958add0166 0x180c0b7805f07a2) (w 0x20452d8a7d0426 0x11bc00f80bb0052 0x87456e89368077 0x14a431380830e32)) (q (w 0x7c05d83d10076 0xa40b7805f0426 0x20e2d181988077 0x20453a803b0092) (w 0xee00f80bb08de 0x2ec040c5490331 0xec2348029003e 0xf4404180048077))) (q (q (w 0xe842148cca800b 0x145018eb30672 0x2ec73082ab01ea 0x27ac02f8213003e) (w 0x16014803b0f02 0x2ec002803d1369 0x2040244005803e 0x7c05d846f000a)) (q (w 0x66414540058052 0x2ec73082ab0b46 0x36e40028029003e 0xee20c87d2800b) (w 0x104002c0051369 0x664294861c807b 0xa400f80bb007a 0xbc2002cee1000a)))))) (q (q (q (q (q (w 0x169c002401f9c1e 0xf60ce8e168053 0xd2c0fc807d074d 0x17fc41e4041875e) (w 0x3fc484404980e2 0xd6c060405f820a 0x10e3b0804280e3 0x6240d18e390471)) (q (w 0x24242f2835f00f2 0xf9468c805f00e2 0x11bc5b7809907fe 0x1f61fe87d307f6) (w 0x10c1eb83d30091 0x26402f80711212 0x124111807c8093 0x1e42f281890346))) (q (q (w 0x346402f80711212 0x2dbc04c83ff07ca 0xfec1fe87d308de 0x38e41af82b48093) (w 0x17c038890900f2 0xa843e983e50132 0x15b41fe804914ce 0x11bc5b783ff1a32)) (q (w 0x1884235407d87f6 0x52c00383d90302 0xa8403e809f012a 0x1e4021804914ce) (w 0x15b402f80711212 0x2641ff83e51a32 0x1f4c1fd846f16de 0x76c26c400787fa)))) (q (q (q (w 0x76426c4043851a 0x1842024c5a51506 0x184202fc52d0a66 0x2a0c02481cb068a) (w 0x126021805f0b4a 0x10c02480130b19 0xfbc1468d0e8087 0x7641a2819909b2)) (q (w 0x1842024c013150e 0x66426c83ef051a 0x2a0c02fc1d9068a 0x1842024c5a50092) (w 0x9b42c881cb003a 0x762d280430092 0x287c2b087a31c79 0x732021ca831412))) (q (q (w 0x37423c80499136 0x17645b5407d800e 0x4e40b88167023a 0x2c4c40b884901ca) (w 0x77c166408181d6 0x1b340d08605013e 0x175c27387470f9a 0x319411a86eb0a32)) (q (w 0x245c491847d1b3a 0x29c05580af0102 0x37423782e10a2e 0x172c2ad87ab02ba) (w 0x70403e843b000e 0x315c09c40818176 0x1fe43e680250c0a 0x11f46ce833d0bae))))) (q (q (q (w 0x17f441a80e506ce 0x225c5978ab515ca 0x2f0c23f8893112a 0x26ec19286cb0102) (w 0x2ec3d585cb077e 0x374134847300be 0x3ac3b2875f000e 0x16b452589510382)) (q (w 0x2a1a012ca83152a 0x4c2d58005067e 0x2a1a041c5a50b5a 0x1e9c2d686af08e6) (w 0x12043c0dd0b4a 0x83400f405f80be 0x11fc1b680e50876 0x1c44d8b1308f2))) (q (w 0x11fc1878522803f 0x6fc55f889708f2 0x36746328519095e 0x7c48b847d1b6a) (w 0x1694541805f0176 0x16ac0038a950b5a 0x292c4a881c101d6 0x1f8106)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1153043564357484640),(1,103915996905512),(2,14227767361),(3,4362575925),(4,2576175532481312576006844515188742),(5,7121298999197102243884),(6,348487031065834414156223734792736262635565),(8,128657491853445),(9,563005483121025049),(10,9445791439210440949862),(12,128657491853459),(13,128657491853475),(14,77076879745789312069107737),(15,8412008060727412891673),(16,995364242830393397),(17,1711436584052031539),(18,40712232287695364242730857824606461977),(19,846776789799190556),(20,14227873857),(21,172884213713171500531068368022003490660358),(22,1387146622408237061),(23,1108014713231712358),(24,15369674848),(25,6912647209),(27,51176981723552188875593615908777541636),(28,140751716917332),(29,103916398542876),(30,9445777913566004117600),(32,77380329122719726585700533),(33,5071206584569199477237845252849718),(34,77378373745326615895875680),(35,959366237305086017),(36,6511227949821051068435163775483964),(37,17248010336),(38,13208400238713586335751),(39,77075736376452501029101593),(40,4612149944718035689517),(41,121510733471846),(42,7858984043633537417240),(43,1144050109400924263),(45,51344007512726369056915780211176808476),(46,116556756066369),(47,1148536108922601537),(48,309516445619311716127276900393),(50,92368641532036),(51,97318121750572),(52,427415755685924352191426747748844711288838),(53,869299194305118304),(55,125909316288644),(56,64382236712510170258890796),(57,86321394720812),(58,12281896984),(59,50778758694986247628496936),(60,86321126219820),(61,6198565428710730956825),(62,4706034064300952355574217957613600),(63,9445728381117666959529),(64,7012956214426124030200068764961005485133841571610033627702437135683624966),(65,55529699713049),(66,4686036000205548462125),(67,959334897129267225),(68,8560248632933560426598),(69,106115154387046),(70,8375790200495231377510),(71,92366896422936),(72,1044953325010190438),(73,7083932566010479353880),(76,102815277228076),(77,940942028866989159237881798692),(78,140752387833952),(80,1044959372793659494),(81,95668317429856),(82,11678236816),(84,8523669545),(86,7748464846418852977324119278141534),(88,7121271974299863613484),(91,8412165693312111845417),(92,1153052362061488304),(93,2080894),(94,9076667379610643931299),(95,9003042556541890764902),(97,9445804952206936621100),(98,9445602264933595349150),(99,1153043565162668128),(100,11437445226701668032534),(101,1153027620029784245),(102,9445602264933125660716),(105,309504959495711182305943158790),(106,4686036001307274682413),(107,14363033684),(108,9224227824150619791507),(110,974901),(111,14227873876),(112,106113677443168),(115,1153052362061250705),(116,7932969247040450404496),(120,968389380820607078),(121,106114550341728),(122,130857052069990),(123,11363649259700249534493),(124,869297544702009446),(125,1703885825068828578298268649308164),(126,1143972035484459049),(129,959369537114906668),(131,117110136283164),(133,810729856341934109),(134,11437512780695071793171),(135,7859159751647963676700),(137,106113677393948),(138,9445732879216514170973),(139,141304358510688),(140,1607818055877279780),(141,9445858986051112845408),(143,11274985512),(147,100066162565266),(148,117658348609682),(149,125908847091925),(150,9003002016998486188183),(151,1153052360249057324),(152,3579442488577959231169763241164277195710078982),(153,89464347758918368374235159),(157,17248559200),(159,309521885859327508242703425577),(160,11363433064927097757716),(161,127558718431396),(162,11363433064927097757721),(164,98960409002009),(166,1153042461423181920),(167,8762575406153172138646002712690748),(168,17046511657),(170,1015905),(171,1153043563350728800),(172,869298094457921632),(175,2535571102215730766344075073740806),(177,8634058127777096007764),(178,56826413392393991502209068),(180,8781713156154108223584),(181,819752450236145826),(183,15638241382),(185,1130507972424163494),(186,11806479192864682483744),(187,121510330343520),(189,959379432719794325),(190,6789226074625289551974),(193,9002857884216949112876),(197,9445701354021337686112),(199,11806479192865823236121),(201,589386341418282894916238396016171080187928),(202,8117526762519073554476),(205,819747502366670951),(206,14027432032),(207,12913288357382577635351),(208,1144045712696524903),(210,1153052362061250656),(213,75566055071195379098968215),(214,121509793472608),(223,8052879221495280078494403848773638),(225,9445809448107902238816),(226,1908905),(229,121510330736736),(230,8762575415826386485493308668231740),(231,28135300445874185686460734323897903348879397617670),(233,11363649242107526488089),(234,106113677910112),(237,140202699612256),(238,106113677795424),(240,725166411895406689),(242,14362927207),(244,140202699120736),(250,122609976205408),(251,8375677594560688963747),(252,9076667383459068944550),(253,122610379268192),(255,124524045456307010006327346),(260,1031441424804282470),(265,15369789542),(266,92919806844972),(268,125908376952995),(269,611599810320227596698427736230),(272,99517145063468),(278,99516876365868),(281,77378373745326616365891728),(282,114856107283606899226574913),(285,73752592523266993291493527),(287,124826203092707527279206455),(289,1099004218327769221),(290,9002835366219215044756),(291,3416349),(292,122610378874976),(293,833265441161150488),(295,68916704777352896156844132),(297,761200156850913382),(298,100616656707686),(301,100617059360870),(302,819750800968704162),(303,15772442726),(305,819750800901554279),(307,11275083816),(308,1712224),(309,2535558723117864497332465416118313),(312,14026940512),(313,14362091544),(314,1153052362330144864),(315,1067481769849749549),(316,73751596299991878120800404),(317,122609573568608),(318,121510061940832),(322,70124486763725866201800840),(323,9445719372269144506464),(326,121510733455456),(328,121510732996704),(330,122610245099616),(331,1153042464845856864),(332,8377167544905018515577380977172533),(333,1153043565163184224),(334,102815814148140),(335,1153043565162791008),(339,117112082702469),(340,140752253616224),(341,17114718310),(342,38884259782837407471264726673250893869),(343,9445732885816805687392),(344,1099008615502201037),(345,8412683688092625584224),(347,869294245227552870),(348,125909249728676),(350,38388006913679455357952045),(352,869298094726381664),(353,103915728494636),(354,4612140932570844381229),(355,7010591510958192271462),(356,37782658398018768581427229),(357,1026937271796539457),(358,999920077515260000),(359,58336906516547437068722220),(362,9445881521095505600608),(363,995412078767800384),(366,12885942296),(370,1144036915529629793),(371,9076870068534930620518),(373,824258248953856158),(374,1071986469256953952),(375,14020097521897922011165),(377,7859263337738129522732),(378,995415378645057633),(380,995415378107793505),(392,77379443800611274406346848),(393,9076870068534930358374),(395,32644797613770723155132457),(396,122609975935072),(397,968380035039043686),(400,106114751733804),(401,140753462141133),(402,11879653420),(404,89070240825409),(405,1720444882952609847),(406,7859263339387598332065),(410,990908478737612841),(417,12080021529),(419,1148542160934346793),(430,70124486763724767159984230),(433,38388006873147058308923428),(436,14362312789),(437,100067035111527),(440,8707705475438841454636),(441,8560226105037402456160),(442,125355600715879),(447,846777897163456660),(452,74357940903814194695553172),(454,125908376952876),(455,77379812735492748596789344),(456,1908838),(457,1396149973036613654),(458,125908511531156),(459,1026937276158959716),(460,14363033625),(462,77378373745326616365760556),(463,7121298997547969658976),(466,1474612),(469,1026919682362122292),(470,16577388646),(477,633899053223187339702264660052),(478,15637749862),(480,12483076154),(481,124809335447700),(482,75566866727932423497490534),(483,77380329122718077049823413),(484,11364221272378262659097),(485,4685765761687045447705),(486,16577650790),(487,122060220833894),(488,17114783846),(490,11437512780695071825939),(497,135803042062438),(499,703179262270517389058017230860),(500,4612235513111291207721),(501,11363757329598632009769),(503,1153043564693397600),(504,1387141124380196893),(508,73752924573669164893823029),(520,15301640279),(522,103916399665196),(523,7859155248047396642860),(524,103916399468588),(525,106115557138476),(527,106115556016156),(528,103915996815404),(529,869297544769216608),(530,75566940623001156505215139),(531,864795044384833581),(533,8560320692727695343718),(535,15301640289),(537,37782916796561984982482973),(542,14610105065593773359110),(543,852021),(545,15235047526),(546,1099000919323484356),(549,869294787197820956),(557,106390084249006641032732701),(563,1153038616353833056),(564,140751716122676),(568,517249968874817763061610332816706338160646),(569,118211795009632),(570,1711436584052023349),(573,106115557187628),(574,1711437685778645052),(577,12953460780),(578,16040943718),(579,12080291892),(582,1153042464644530272),(584,140203773485158),(586,1062955626744062048),(587,16040452198),(588,14430036070),(591,1153051262348296288),(596,12953460894),(597,1603340847951945795),(598,8523653161),(600,8782585447488825119798252865511430),(601,108312768168068),(602,109412279795844),(603,116009349562500),(604,124805442584708),(610,92366896406552),(614,118211795402854),(615,1837526928123854914),(616,1769972933713297474),(617,130307430506541),(619,14362787959),(621,125908511146086),(629,9445723878068265287776),(630,14610393299268996825094),(633,11275001896),(636,121510733455388),(637,15301640277),(639,1053963817161850908),(640,15906480172),(641,15906725932),(642,4237577169921632248848063414657918930960883718),(646,14363033686),(647,129203489095812),(650,128657491853511),(651,14811038588914364519153670),(653,63144090313632826490722271018652770324),(655,14610114065644726198278),(656,70125630506887283158597728),(658,8412674653403164614756),(660,15906676780),(663,1058449279075770522),(664,63140905975317195086882768413532725276),(669,12080390196),(675,106114751643692),(678,9445777926760680521824),(679,126035128849273409797201961),(680,8634071639123921993782),(681,8412679115213833052197),(683,75566866754951270469378150),(686,9002857885317668872236),(687,14647120165776485146642),(693,465521676315952694070445441068),(696,8412674620413990142038),(698,120959231901792),(703,120960574849172),(707,7859195782094451409044),(709,9224227824150619906092),(710,130306758639660),(711,869294245227429932),(731,70124486700667224745820204),(733,1130520068394278996),(736,124826092304153396034289690),(741,8523161625),(744,4320628671379120338306127639355436),(747,33551713334925124348428332),(753,117660629598233),(754,66498779238544706290884652),(758,129205166456876),(761,8560081976655523119249),(762,64382199792007019057651756),(763,1153051258791469152),(765,121510329843740),(766,15385147558008749203476),(768,75565907353110007013204012),(769,134155788370125),(773,12913153249393756520478),(774,12913288357382577635358),(775,9002853380617724395564),(776,128657491853377),(777,15302557796),(778,11363757354887533731885),(779,8744810653109174239272),(780,1103486374928408730),(782,1153051258321109036),(786,1144036915530088606),(789,77379443769086077819945056),(791,1153042463838748768),(793,130854165962854),(809,1099008066819752038),(820,92367299199077),(825,107598382910851808959569961),(826,852055),(841,14362869824),(843,15772344422),(844,8449577159745693040742),(845,1071984269831364710),(848,40878466949022954550415721220490584117),(851,1071974920156921958),(852,7748454941085408372399395587407974),(856,13134568225872583958569),(873,959366237305085976),(874,40545774544665063296724337208832335932),(882,117659018788889),(936,14362673192),(937,14362820666),(970,7010587006259187490918),(971,9076870068531105128550),(1001,1277980),(1003,77379960363488534003458206),(1004,1753212),(1005,954865381221572661),(1012,1153061708313116862),(1013,9445777922363506688176),(1025,9076766473646994014354),(1031,12819243169),(1032,3481897),(1034,1098999269653364941),(1044,3547437),(1046,11363757329598631878676),(1047,6778429481),(1051,11363757329598631878681),(1056,3350811),(1057,9003042532902391062676),(1058,106115691372688),(1060,3547421),(1061,130307497607292),(1070,3547433),(1076,1099007517265797316),(1080,75566940622974765004636292),(1087,11879653534),(1092,3383611),(1101,3547457),(1102,1908863),(1106,9076766462650938220691),(1109,4685765761137155350569),(1112,13135149190224514818089),(1114,128657491927237),(1115,1026909785281298532),(1125,9076653869361651851427),(1131,1031430429688012966),(1132,3514721),(1138,9003042549395535339668),(1147,12482945082),(1148,9003002017000365400226),(1149,8781668110807354646629),(1150,828758000290529438),(1152,1053962173263904832),(1154,89070240825368),(1158,8560320698775009304709),(1159,14362312729),(1161,309521885896220999688657412137),(1165,609140251736462921507773382838),(1173,1053962173800874068),(1177,77380661420849018376011920),(1181,130307497607301),(1198,12885696576),(1209,6913040437),(1225,8154447273364238590130),(1227,1032479775680835256241600561188),(1255,11363442076524667445268),(1268,9113493306615820222627),(1320,12214607926),(1323,117658617004164),(1333,6912663593),(1362,1753185),(1371,2023528),(1372,7919689829),(1375,3449141),(1378,1387141674270367764),(1379,3481957),(1384,2629913),(1387,3383607),(1389,3383655),(1394,3416445),(1395,4612122903329330618397),(1398,1387177408666705940),(1399,563000534916046868),(1406,11363757354887399489581),(1416,1108007568553976006),(1417,3547445),(1418,959370087072440467),(1422,1108007568553975958),(1423,9002880405515030405284),(1431,3383679),(1436,11843341154166113714198),(1443,14020097521898190503981),(1444,9445804950007913652393),(1445,3449189),(1446,134702322122836),(1466,11363577188362316185625),(1467,102258675392541),(1468,1044952225498579077),(1469,9002857885867424686243),(1478,11363757329598632009764),(1486,11437445230550093021225),(1489,1387141124380270633),(1491,852023),(1492,843877),(1503,11806479192865353621549),(1509,1603340847884836900),(1513,117659958427673),(1515,8560118009301034098824),(1527,32644797613767974040444964),(1530,11806208975238712238105),(1545,1711436585125814331),(1549,1098999269787607188),(1552,1387144423317872660),(1555,9445800448059164459184),(1557,7121289988698977632404),(1558,14020097521897922068509),(1564,14093884498194169839678),(1572,75566866754954021060403378),(1573,1040488),(1574,1108003719927218271),(1583,12885598272),(1586,1711437685778513980),(1587,851212218900250648),(1593,1026913077574344741),(1595,309517654655852345188011122724),(1596,1753173),(1598,995415378645057565),(1602,1445724207111176252),(1603,9445777922363506565265),(1607,75566940623001156505100451),(1610,1153052361323290800),(1611,128657491853336),(1615,14228570166),(1620,7919673385),(1623,6778445865),(1624,1026937274548166740),(1643,1053962173263822902),(1644,74356833941526190629372053),(1649,11806488200064876650521),(1653,1053962173263708200),(1656,1153052360450637993),(1660,73751559392992931148497044),(1671,128657491853436),(1672,12214665240),(1675,14228095001),(1676,1736828),(1683,1157550457016320096),(1691,13134644787066249257001),(1693,8744815141316914987162),(1699,14094388902452215595102),(1709,138003005153428),(1710,1053967671761666148),(1720,11806353092076122857503),(1721,102266796204086),(1730,1098999269787607236),(1731,100066162565269),(1733,63473212966842433501781209536843579458),(1735,11806479192865823391789),(1736,38388006945207401595723808),(1742,1711436583984922653),(1749,1711436584387829820),(1753,1387141674270367780),(1754,1711436585058664493),(1755,7919689769),(1756,843817),(1776,819750800968704165),(1777,1441256888481579040),(1779,7010591510958125113494),(1781,116551789551637),(1804,1031425481550143621),(1807,116559507161113),(1809,1607853793696514108),(1816,9076626847213796245663),(1821,9076640358562769789097),(1824,73751264213560905203613829),(1828,9445777922363506663600),(1830,8412535022569436749887),(1831,9371972910221762240575),(1861,1053962173935091798),(1878,98967321632820),(1884,837769594772398143),(1885,11806479192865823367209),(1892,340323245631296217470554183760229428584610),(1894,11806479210458210877469),(1897,11806353092076256993309),(1899,4612235504314862706717),(1904,1736801),(1907,815244452360765464),(1909,1603406818917769252),(1910,9224227824150620053674),(1915,122060220588179),(1922,70124486763723117422739619)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2459456 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16ac00285ad0039 0x31343e64095803e 0x367411a85d70476 0x2cbc57285fd08fa) (w 0x20423f8893112a 0x9a43658473064a 0x3ac0ae80dd06be 0x158450487a30382)) (q (w 0x1eac2d580051506 0x2ec54a85cb1376 0x944a88a4b000e 0x2ec1e585ad0b4a) (w 0x1c041801f012a 0x28a00fc5ab000a 0x22dc03c85e502ca 0x106404c852500e2))) (q (q (w 0x4d46104025943e 0x9a40e6807d1626 0x37421887a70d5a 0x94038c0bb000e) (w 0x2a542e589bb064a 0x1f4c2d5800502ee 0x20c2d680bb003e 0x16b42d58005003a)) (q (w 0x16b42d5805e803b 0x165a012c5a51506 0x17e3d1812503ea 0x26ec43f80711529) (w 0xf2c504805f1156 0x158400380250176 0x169454185ab000a 0x24ca038c01d0b5a)))) (q (q (q (w 0x1e616a814d0f3a 0x2ec6938a090f72 0x72428f84ed177e 0x140bb895108fe) (w 0x2b203eca950b56 0x17c2d986eb10fe 0x14c423e8c650f56 0x393c4dd82690ac2)) (q (w 0x1ab407e8a830176 0x2063d385a5004a 0x224c44a8b2f15ca 0x16ac002800701ba) (w 0x2a54525801d003e 0x2cbc48880808107 0x1f40df8873157e 0x1400380dd0106))) (q (q (w 0x7400f87d30b56 0x1c450f8a4b12a2 0x4c423e407d952a 0x225457280250176) (w 0x74003807d1b1e 0x1f654a8a4b12a2 0x94356814f0175 0x37444d80258f4e)) (q (w 0x1f41818a95000e 0x73c58980248103 0x3740408479037a 0x292c4a8801f000e) (w 0xc1c1878303152a 0xbb2012c01d00fa 0x16cc37587cd0e1a 0x2444298847d18ca))))) (q (q (q (q (w 0x1ab44398abf165e 0x13b43d58c4b037e 0x7c2d5800701ba 0xc0c54a8a4b12a2) (w 0x9400e807d061e 0x1ee403c804e804b 0x26ec01280bb1a4e 0x7454a807d0616)) (q (w 0x140bb8071143e 0x16b400f87d30b56 0x740098086803b 0xc2009c5ab000a) (w 0x4c2d580050b5a 0x760ed80ba8027 0x28b200fc5e90a35 0x1740024025800a))) (q (q (w 0x1761658004809f 0x2292038c34b0f29 0x1e0442140798f46 0x2061aa81f680fb) (w 0xbca017c3ad005d 0x1b140a14083869a 0x2560038db2810f 0x5204cc78311f1)) (q (w 0xd1c0a8401582de 0x29e19784948147 0x2fa056c3b10509 0xd6430040af8426) (w 0x2fe1d783c68167 0xf12060c78311c9 0xef404440cf8f06 0x1de35a80768113)))) (q (q (q (w 0x182072c4730565 0x101421940618812 0x3be1fb82bc81db 0x1a207ec77f07f1) (w 0x1ee405d406987ea 0x4863ce80ba823b 0x2ea091c79b0175 0x1edc05d41258f6a)) (q (w 0x4d61e880ba8263 0x2ea09ec7f10175 0xaac05d41438fc2 0x53e38b80ba829b) (w 0x2ea0a8c71f0175 0x113405d416588a6 0x5de30f80ba82cf 0x2ea0bfc61b0175))) (q (q (w 0x118c05d418988ca 0x65e22a80ba8323 0x2ea0ccc4570175 0x117c05d41a388c2) (w 0x6ee24880ba836f 0x2ea08bc1170175 0x1fa405d41bd83d2 0x7263f280ba837f)) (q (w 0x2ea0e7c7e70175 0x1fb405d41d98fc6 0x76e3e586248177 0xb920d0c7cb0341) (w 0x1f2c02b41e38f96 0x79e3e5846c80af 0x1f4a0a5c14b0fa5 0x17e43e9415382a6)))))) (q (q (q (q (q (w 0x3fe07f87d283d3 0x1f4a0f6c41d0fa5 0x75c3e941ef8826 0x41608287d283af) (w 0x1f4a0bcc1790fa5 0x7443e9407380e6 0x7ce14887d283a3 0x1f4a0d6c1ad0fa5)) (q (w 0x6143e941f78842 0x61e0c387d2830b 0x77a0c0c1810fa5 0x57417c41df82ba) (w 0x7860ae81e08403 0x22d20aec15d084d 0x6a400e887f184e 0x9a415486cb0536))) (q (q (w 0x8360a881c88353 0x33c210ec5030185 0xf4278422390fe 0x9a4052887f00c6) (w 0x19c2f942258d96 0xbdc1b581a3014a 0x68e08e83e107ba 0x1aa2117c1b303c5)) (q (w 0x54c1f042318ac2 0xee01d829d0166 0x19ca059c5fb0afd 0x28ba08cc20b0232) (w 0x16940b780250856 0x54e132896b0b56 0xf3c11acc4b0631 0x9211bc5a5145e)))) (q (q (q (w 0x1ad411b82398b56 0x25ac4ae81531466 0x8de1c8827482a7 0x2c720c3c073030d) (w 0xb1a11dc1230632 0x39a12cc3b3065e 0x8bc1e740e78722 0x110c647422f899a)) (q (w 0x6ae0d981aa84c3 0x1e0c130857904f1 0x14ac3a141b3869e 0x4c409285150a96) (w 0x66422181c905ce 0x4f409a84a902d6 0x1454173426d829a 0x1dc4098812504eb))) (q (q (w 0x6cc17a4279826a 0x170c0fd8de104ba 0x9e40e481d9032e 0xe441368c950e96) (w 0x6ce09a813d029a 0x80417a81ed021d 0x1d2c1a781eb04d2 0x7b413e84a2821f)) (q (w 0x2a92136cc7d05ea 0x9b4251827d045e 0x804134426d8e96 0x97417d826d03da) (w 0x43e3a581b3021e 0x9dc20d81e10945 0x25c04f82fb0412 0x13e4146826104ba))))) (q (q (q (q (w 0x171428887450f06 0x1d2c1348ee1021e 0x4400c8a56821f 0x31e401c41b38036) (w 0xe4427841e18276 0x7b40ac420984d2 0x4840b281ce84bb 0x9f609081d884db)) (q (w 0xa0e09881251ab9 0x6fa142c6111201 0xe7c124828982a2 0xa2e09d8165094a) (w 0xa3e1de82550501 0x9d213ec04b04f9 0x12c13c811b026a 0x9a409d8b488237))) (q (q (w 0x65c05242758d96 0x7b425342918332 0x9dc11042938226 0x3cc058429d8452) (w 0x42e187ea8543 0xa9614e82808547 0x544155c3751895 0x29ac0a642b3892e)) (q (w 0x16ac02e8961056b 0xa3401c8c9f18be 0x14ac15982a1050a 0xace29486d70e56) (w 0x25a4633834f0345 0x25b40a680d304c6 0x34642d5805d124a 0xa3401c8c9f18be)))) (q (q (q (w 0xbf415082850b92 0xacc132829d054a 0x1cac394835f0a56 0x68e294872f0dae) (w 0x17403a8ab90299 0xe43098c5f0b56 0x1cac2958285051a 0x98e0d185290dae)) (q (w 0x98c152c41b02b1 0xc413b41a38346 0x98e36b852b0346 0xace1428c7d0525) (w 0x54415dc0f30545 0x1cac396872f0e52 0x1cb439482ba857b 0xa15dc72b0e5e))) (q (q (w 0x125c03588d70152 0xaf415d82ff05fa 0x1b5c29581a304ee 0x68e2d582dc8153) (w 0x69c4b0829d11f9 0xa8c09181cf1b72 0x1cb439485ab18f2 0x1cbc15985c70b86)) (q (w 0x5340a8852b0dae 0x98c01c80a90346 0x378c0e740a98e56 0x31e415181230372) (w 0x10143e489171136 0x1cac39486eb0ba6 0x317c0d3c72d0e5e 0x7cc01c81a31a32))))))) (q (q (q (q (q (q (w 0xa142e185c7051a 0x6e636b872b0a56 0x1cac39483730545 0x259a131c72d0e5e) (w 0x98c2d5824b14d6 0x2a40dc83af08de 0x6ca131c72b0072 0x33ac2598a6b0122)) (q (w 0x1544008801b0032 0xebc1da8263051a 0x1b5c39680a90372 0x200a048c52b0e52) (w 0x12dc28a81b3079a 0xa3400d80110032 0x5bc17340a98a56 0x2a415283ad04ee))) (q (q (w 0x145400d80190972 0xa34048852b0022 0x21c401a82088023 0x15dc2b28633070a) (w 0xd2c1d685570af2 0x1b6c3c18091075e 0x43a054c0110db2 0x194104410f82d6)) (q (w 0x321c00782610aee 0xe441898275021e 0xa3409d80910a56 0x4436c86db0f06) (w 0x194277410f8152 0xa3409d8269190e 0x5be1f1800f00cb 0x2440b7816b0349)))) (q (q (q (w 0x312a0b5c0a90276 0x3bc4d440a38146 0x28c4df89a71376 0x12a40da81af1a76) (w 0x9a4070874b0002 0x1bf409d809102d6 0x2a400886d90a06 0x2a608781350ede)) (q (w 0xadc28781091c81 0x2a2077c783076a 0x1dbc09a80ef113a 0x4d2077c011021e) (w 0x1e0c2b2877d113a 0x1b6c07783510db2 0x24413a80a90022 0x84c34d8c788023))) (q (q (w 0x24409d80110072 0x3940f040a98722 0x1d2a008c0110152 0x4ec0c584a9113a) (w 0x1ce41cf40a984d2 0x76c032809f036a 0x9d400880a903ca 0x27e153828d0122)) (q (w 0x15e02b84250335 0x6fa054c34b1891 0x43e09d80ef9896 0x1ab40878c4b0521) (w 0x43e048824903ba 0xa3404f856103b5 0x5ae1358752813f 0x5ac5048d73027d))))) (q (q (q (q (w 0xa2c18c816b8fb2 0xc21481b5013e 0x425384a516ee 0x1ab439c810f0162) (w 0x9a4008813b0ba6 0xc42fd809104ea 0x2de4032409f8846 0x1d2c254818b03ca)) (q (w 0x19613a82690276 0x2a0a058cc4b0379 0x1b544bd810f8b4a 0x1b6c0e4876d0fb2) (w 0xf941bb841b04ee 0x5be3c186eb0946 0x6ca0b5cb7702d5 0x14ac2e9816b0a06))) (q (q (w 0x59c3a885fb051a 0x2c40ed816f0852 0x9a409d852b0002 0x1ab4018828d04ea) (w 0x19404f83af0e72 0xe1a058c0910022 0x15c1a781eb0af2 0x1b6436e83010336)) (q (w 0x122c0df81b30db6 0x2c412480f30926 0xa3413a813b0a56 0x27c1d787390f06) (w 0x15e048801100ca 0x4ec000848b01dd 0x4cc1c940b184d2 0x237c4738ad710ba)))) (q (q (q (w 0x283410386b10482 0x1bac4bf8a950b1a 0x15c11a80b081df 0x4403286ad013e) (w 0x9ac47b40578122 0x174c2698c7d004e 0xde40c040658a56 0x64039856b02b6)) (q (w 0x31e2039cc7d0036 0x140c039809f850e 0x44237852b00ca 0x9a41d780570072) (w 0xa1c1b440738276 0x9a4008807301de 0xebc09d80570072 0x59c1488197023e))) (q (q (w 0x122c2408c4b0332 0xe404882750912 0x1ce02b84290276 0x66414884a90089) (w 0x4ec0018c4b008b 0x7b403280ee8163 0x11bc29584d318fa 0x4ec02b80390022)) (q (w 0x312c0cb40658846 0x2c421480650542 0x196048827500e6 0x134c039cc7d03d9) (w 0x2c629582a502b2 0x44058837500c9 0x19602b809104ea 0x12a440781b50001)))))) (q (q (q (q (q (w 0x24403286c50e96 0x325a032c13b04d2 0x31f2058c1f30b56 0xc7c07980b1013e) (w 0x15c36280390e96 0x1bf409d852b04d2 0xa24079409f8122 0x2c42058c13b0492)) (q (w 0x31da077c3190246 0x3aec5174159841e 0x265c4f688950022 0x10a42a98a8318ee) (w 0x4d40ec81c90632 0x1b6c02586eb0ba6 0x56e29582770dae 0x59e18c812303b1))) (q (q (w 0x6c41428165024d 0xc64091859d037e 0x13a2093c0190a2a 0x145400d80190966) (w 0x1bf436280199276 0xa1200dc2690a56 0x5ae134874b0906 0x5ac0b7c6ad0ce9)) (q (w 0x6c025852b04ee 0x2c403984a282d7 0x12c295806500ae 0x3cc0cb80b080e7) (w 0x4840c881c88163 0x282405b8a328303 0x6fc4078000816f 0x12c2798223037a)))) (q (q (q (w 0x9a4025874b04d2 0x100c6428eba832f 0x1e9c35a8a951466 0x174c09a81c90852) (w 0x12c28186db0dd6 0x66c3c58db68337 0x6fa0cbc78b032e 0xccc2548291037a)) (q (w 0x5ac0b7874b032e 0x5ae00d82690096 0x5be0df81bd0951 0x1844f6806500e6) (w 0x174c13a89b70d6a 0x6c5418a870096 0x14ac0b58e8b0a06 0x11e40e085fa80cb))) (q (q (w 0x6fc21489770a1a 0x56a039c04b037a 0x88c4db80770d62 0x244444d8b4b00e6) (w 0x28bc20187c9122e 0x3a2c541850300ca 0x174c00d816b150e 0x9a4025852b0dd6)) (q (w 0x19605880008037 0x12c2e1807384d2 0x167c012415b8036 0x6c146850d02b6) (w 0x4c409281268037 0x14ac00d81670ee6 0x12c3f5401b8096 0x6c397872904d2))))) (q (q (q (q (w 0x9a403282d6824f 0x49c2e1828d0122 0x3462032c04b0036 0x7cc0328005034e) (w 0x49c2e185c7051a 0x16ac002401b8036 0x9d404f82aa800b 0x844b280910022)) (q (w 0x13c0d185ab12fe 0x3a2032c01b051a 0xd9c4da8a03066e 0x14c5898db9105a) (w 0x11f41cc891702ae 0x29f44ba840b1bd6 0x1bac0328469004a 0x7cc14685c30036))) (q (q (w 0x27e0d1802480cb 0x6c14680650276 0x6637e801880cb 0x240451786af0d2d) (w 0x9a400c805d072e 0x49e012859f0d5a 0x167c010801113d9 0x12a4658837503ea)) (q (w 0x1fac00c807f0002 0x11bc09d811304d2 0x1942958c7d024e 0x4600d8c4b0d5a) (w 0x1d6c30285c11b15 0x1b34000816100da 0xafc1b18eeb06da 0x102c639827701e6)))) (q (q (q (w 0xc0c241831f06ea 0x15c3f5807f0756 0x1943c3852b0276 0x20a4589890b165e) (w 0x312c3568b4b122e 0x174c3d587c11222 0x9a42fd801b0dd6 0x26aa036c0110062)) (q (w 0x1dc281412782a6 0xb720a9c6111376 0x1ad4541815b8b4a 0x5840a989aa82c3) (w 0x28120a9c4730062 0x10140e085a51b22 0x184401782dd02c3 0x28ba0b5c4730dd6))) (q (q (w 0x54c0b5819782b6 0x10a0a9cc4b08e6 0x338c2d28d910f06 0xb7400981c10292) (w 0x28cc36d86d9080a 0x1b40a986af1aba 0x226c032852b0062 0x1eac3e08c4b122e)) (q (w 0x17ec00d86eb0ba6 0x312c00d40118022 0x26fc4258a950d6a 0x19468786d704ea) (w 0x243a021c0110a56 0x17416e8ba908e6 0x212c54a8043146e 0x6e00d80650022)))))))) (q (q (q (q (q (q (q (w 0x1e9c47d815b150d 0xa34687825f090a 0x10e23787870396 0x12b44df83bd02d1) (w 0x121400d8043146e 0x10e0e5828d1a1e 0x19651b813b046d 0x10c036c04b046d)) (q (w 0x72c1468d0f090a 0x6c03640438036 0x1b402e806480db 0x19602186610036) (w 0x17451b80e506d1 0x10c53e8065029a 0x26fc6dc80438cc2 0x170c0ed814280cb))) (q (q (w 0x1b600d80010e92 0x1f620a1c01b014d 0x174357815508e6 0x85c7824149952a) (w 0x5260a48c4a82a7 0x20520adc58b008d 0x17ec0ca41698396 0x8ba0b5c10703ee)) (q (w 0x56c307405380a6 0x306c541415b8f06 0x27d4009897e832b 0x94410d8e3a8337) (w 0x90c25b41a586a6 0x7220d3c7650ad2 0xd0a0d7c14d027a 0x2e9c50441b18026)))) (q (q (q (w 0xd3c15383288367 0x16ac01281b106a2 0x73a0dcc77b08de 0x1dec15341d98632) (w 0x12cc48d8a5683c3 0x1dbc3b381e1096a 0xd2c1a783510ef6 0x47420a815a83c3)) (q (w 0xa4413c81ae82b7 0x7220fac135029a 0xb72104c1650242 0x1a5c0cb421b8026) (w 0x41c309421b8436 0x90e6dc824e846b 0x25ec08786131376 0x9241a885d08493))) (q (q (w 0x93e30981f708de 0x93c45b822d19f1 0x11bc0fb82350306 0x304a0c1c6130f06) (w 0x29ac258815f122e 0x292c4a887b10366 0xd342e8415f9412 0x57c50f841508de)) (q (w 0x26ec1248183080a 0x57e3098a950ada 0x56e214843702b5 0x12c00881a90af9) (w 0xc9413481cd06e2 0x1e9c23c86ad1136 0x28240e085ad02b6 0x1574194878912f6))))) (q (q (q (q (w 0x40c04185f5082e 0x8843098783082a 0x20e54a840502be 0x16dc16189e91c61) (w 0x914023824d02a6 0x1e0c1a583b10aba 0x34c50441038442 0x292c4a886ad0206)) (q (w 0x57c1328613152a 0x38c20adc083143e 0x19e03387a70f0a 0x10a409c8ad117e9) (w 0x2adc1d488cb0222 0x704033827f00b2 0x38c023897b049a 0x6cc1a583b1048a))) (q (q (w 0x1e0c0418a1f02b6 0x1660af82210c26 0x8d41c381b912f5 0x57c110805903ee) (w 0x28a02cc6130f06 0x22da033c1eb03e2 0x652041c227042e 0x8d42d685a50bf6)) (q (w 0x28e309878312f6 0x4464bd8123021d 0x226c3d18e4d031d 0x31942d289171506) (w 0x4464bd84010222 0x1eec3a386df0151 0x287c18186ad1412 0x338c23f87a7086e)))) (q (q (q (w 0x2a0c44d8561031e 0x31942d2891704d2 0x174c3c184010f0e 0x357454a80590036) (w 0x704217828d0396 0x59a09cc0a312f6 0x15843be86df1a4e 0xa0c0dc85a51506)) (q (w 0x28c4bd81110272 0x2a542e9878300b2 0x10bc14681cb1aba 0x16946dc85708223) (w 0x4e64dd897b0b5a 0x182a02fc05f05d5 0x73461c887f031a 0x36d46ce84d1119a))) (q (q (w 0x2cbc1238ae5003e 0x1eac44988951136 0x17c5048437031e 0x70452582690d96) (w 0x1640a480a30802 0x26407182170b12 0x4443c185611836 0x43c2d681390f0e)) (q (w 0x36e4067401f92f6 0x15842be84c10506 0x1e0c4dd84111506 0xb3202cc01f0222) (w 0x138c26f80ad025a 0xc646c2804709c2 0x2a0c60d823b01de 0x4443c185a50b5a)))))) (q (q (q (q (q (w 0x7e02c897b003e 0x349c0e783ef0505 0x7e00f861280b3 0x20c45b81091855) (w 0x29e43c18b1516f6 0x17e00f8a3309f6 0xe04084834f116d 0x20e58a878306fe)) (q (w 0x22dc01f81e10705 0x19c0418b150f06 0x26ec27d8a790106 0x7c519804500be) (w 0xfe00f8a3300d6 0x7440eb85470465 0x16b401f4045873a 0x5940908040807f))) (q (q (w 0x17e359862e8083 0x28242d5824314f1 0x1fa033c5a51506 0x55c1388099052a) (w 0x19c4dd80e9017a 0x29e454187a30ac2 0x28241a585ab0b4a 0x19e2d6801f1466)) (q (w 0xf4309817b0afd 0x1b5c00d84d31aba 0xcbc13a86cb014e 0xa4201ec01f1466) (w 0xa0417e839f0342 0x1b5c5eb821700c6 0x9d436580a7007a 0xcbc2d6803f0836)))) (q (q (q (w 0xaa201ec01f1466 0x28cc05380e10036 0x26ec2d6803d003e 0x28cc072810e807b) (w 0xf401fca6b003e 0x28ca01ec5ad00ce 0x16b401e801f0276 0x52c08980c4807b)) (q (w 0x128c13d874880c7 0x1fe18c81be80cf 0xed44dd85ad007d 0x28cc01e83af1412) (w 0x443a4401f803e 0x1b414b403d855e 0x7e00f897a807f 0xea036c3191505))) (q (q (w 0x1b5c34d403b86b2 0x746ae40838db2 0x2b62fd82a88147 0x127205ec01312f5) (w 0x10fa062c3210766 0xaa2015c0070056 0x174c02f40cf822e 0xd8c625813b01df)) (q (w 0x10244dd8c73016e 0x27c45048339152a 0x15b401540b7803e 0x292c4a88a33072e) (w 0xae00f89f1152a 0x17ec084c13b0551 0x4c51981130c26 0x10bc00f89f112f6))))) (q (q (q (q (w 0x27c405e8a32821f 0x17c6254111803e 0x7c05e89f0825b 0x1404051829a817b) (w 0x120c3a480110a06 0xe3a051c117152a 0x9a41c882370022 0x90409980c88273)) (q (w 0x20444bd81390d66 0xfac439887915ae 0xad413480a318e6 0x2a5400f89f11412) (w 0x28e08881171376 0x29e42d2806d00b1 0x4840b2897b0b56 0xa6a02cc1110146))) (q (q (w 0x7414f406d8022 0x14040a88d5d01e6 0x29c13a80110a06 0x28cc08b8059152a) (w 0x6f415740a3817a 0x54413b80f3044a 0x9d413480110dae 0x28cc08b80a3014e)) (q (w 0x4602c8a95017a 0x9a4146889d0fd5 0x16402f843e80b3 0x13ec53c813b0906) (w 0xac00f89f11376 0x29a02fc0111412 0x2afc488847d0dd6 0x2f64bd88370147)))) (q (q (q (w 0x2a54087840b00be 0x2824015801f13e2 0x2dc008405f8022 0x282401580bd00be) (w 0x7c4f8810f0816 0x4b2015c011152a 0x44409d848300b2 0x26ec4bd85ab14f2)) (q (w 0x3bc62540598022 0x51455f891118ca 0x44409d897b00b2 0x27c4087840b1376) (w 0x1660088a95003e 0x11ec06281a501e5 0xf2202fc3b3088e 0x27c4087840b0146))) (q (q (w 0x25ec54a8011003e 0x32008c0590222 0xe7c17e809701d2 0x17c197813b04ea) (w 0xecc0088353088e 0x7c01580590222 0x39c05c81f4801b 0x832008c13d0722)) (q (w 0x3200fc11d036e 0x64c23f400d885e 0x47401d402b9136 0x166657800c8077) (w 0xac47389170135 0xae20182070616 0x327c02fc0750f4d 0x15b42d58caf00eb))))))) (q (q (q (q (q (q (w 0x20bc1d240978d6a 0x25c012816b001a 0xc642f14097801a 0x8e42fd82690536) (w 0x9ba04dc96b0096 0x225442c8175026e 0x1ad4103802b0a9e 0x306c487402b8616)) (q (w 0x17ec4fa8b4d020e 0x25fc00985ab004a 0x3404b809b0056 0x1e0c60d86e48057) (w 0x387c4d285fb020e 0xac4d589610026 0x6f40fd821c8057 0x14041424097829e))) (q (q (w 0x4c409281890186 0xa1204dc27d037e 0x59a051c21d025e 0x77a05bc125029e) (w 0xa340d5829f018e 0xfbc05b82850262 0x2de18c823b0ac2 0x25ac2d580250d26)) (q (w 0x1d205cc04b0056 0x16ac00686b500b2 0x7404d4059804a 0x62405282710146) (w 0x49430840758322 0x32bc4b3409b8262 0x2dc26b87a68147 0x1ad402f40a58d6a)))) (q (q (q (w 0x123409781de817b 0x6fc04d81bd0396 0x16405c802b0392 0x316654800c8137) (w 0x1e240a680750135 0x1640528121018a 0x17a03ac00d0056 0x29403a82c90382)) (q (w 0x2e402c800d0d6a 0x243a02fc04b0056 0x17c025897f016e 0x1b9202cc02b00b2) (w 0xac4b08e1f016e 0x2582015c04b00b2 0x8f408640599c3e 0x1d611c896a80bf))) (q (q (w 0x1b6134806d0bed 0x9da04dc0d312d1 0x41c2c040a58562 0xa6a05bc7830bf6) (w 0x8dc111801b037a 0x2ea4134804b029a 0x4e2015c00d0056 0x106c02040b9829a)) (q (w 0x103c08e8eec818b 0x36e415a8010818f 0x6fc18c89768193 0x3cc4ba81510b3e) (w 0x120c06440e7822e 0xaa2064c9610056 0x119c00e8ceb012e 0x722074c02b022e))))) (q (q (q (q (w 0x3be09a81250376 0x12a401e8319007d 0x66414882b504e2 0xf60158113022e) (w 0xa7c14b801d02c5 0x3bc2e981190ade 0x14419c80610812 0x5ba030c6b50de6)) (q (w 0x25940f684a3056a 0x186089811700c2 0x1842fd80cf0055 0x3240158113007a) (w 0x6c14b403d801a 0x12a4138874900c3 0x66414881dd056a 0x31e2067c02b022e))) (q (q (w 0x4203fc2b500fe 0x174c154410d80a2 0x44006813f021f 0x128c20789690f62) (w 0x45c0df81bd0952 0x1dcc15841118056 0x4d407781af192e 0x44413d87491752)) (q (w 0x12a408689650f06 0xad40df81bd003a 0x1034067807f12ea 0x3240158117007a) (w 0xf64bf8961001a 0x128a03fc021053d 0x325a064c113083e 0x25d414b8467012e)))) (q (q (q (w 0xc6400e8c7904d2 0x325a067c02b022e 0x53c4ba81310396 0x6fc03f826d053e) (w 0x25940b2846f019e 0x1fe0158117018a 0x15f464b85270185 0x1dcc098812504f6)) (q (w 0x54410481bf0ec2 0x75407980e70162 0x45c4b3816500fe 0x1fe4bf803d0056) (w 0xc6419d83170559 0x6040df8969024a 0x3cc2548151003e 0x31dc2e982a903aa))) (q (q (w 0x1ad437981170812 0x25840b28121040e 0x1cd408a813e819f 0x12a40de81bf029a) (w 0x25d2073c117094a 0x1dcc09f85e70132 0x5440c0825b04ae 0x1ec407380f30162)) (q (w 0x7e40f683e512d2 0x25941d78041017e 0x259c0908165019e 0xac08b800d12c2) (w 0xf64bf807f007a 0xc6401fc269007d 0x6642a3811702ae 0x106015829103ba)))))) (q (q (q (q (q (w 0x1294251841b0771 0x8742808cd680ff 0x9ec65781510186 0x742a3807f01e6) (w 0x1fa058c117037a 0x6fc0a880f30906 0xac08b80410162 0x25c7454041801a)) (q (w 0x16941cc82a908ce 0x25e08b801d0632 0x54407088b10185 0x3ac1b68879158e) (w 0x151c064820b0816 0x3cc08b8165037a 0xf4020809704f6 0x3141d2800d0056))) (q (q (w 0x25e01581170082 0x45c2d580730775 0x9b409281310ec2 0x25c01581170082) (w 0x87430b4041807a 0x3cc13d81510186 0x1ce00e81bd022e 0x1cc2cf80e91369)) (q (w 0x1ce0158319136e 0x25e08b81570521 0x67431540b18056 0x9b40988e1f19d6) (w 0x5440a780f300fe 0x120c03980b1037e 0xf401581170082 0x66408b803e8083)))) (q (q (q (w 0x12a418c829103ba 0x45c14881570332 0x1b740b48e8a807f 0x31c2d2839900ce) (w 0x4d402883a5081e 0xad40e4875f0eda 0xc64006803f022e 0xac0de84a9003a)) (q (w 0x7618c8bd3023a 0xf542da855f0879 0xc3456b823f173a 0x9045f7813f11be) (w 0xfdc3d8864f1a6e 0x286c4a481390682 0x81c37985a50b56 0x745e98117056a))) (q (q (w 0x34015831909ae 0x544079809c803b 0x45c00e8067837e 0x56200ec02b007e) (w 0xe940798409021e 0xac08b80cb003e 0x48400686b50de6 0x1ce08b80b8803f)) (q (w 0x1d2419681250149 0x5441d787830412 0xaa45d180f3074a 0x4fc47385d31626) (w 0xfdc3d880731a6e 0x16941cc8a1b04d2 0x7c0de84a9022e 0xac01f801d0632))))) (q (q (q (q (w 0x19c01e8041001a 0x760158117007e 0x128a00fc3190dc9 0x1444d280030386) (w 0x6fc0a8814d01e6 0xac08b801f0162 0x3cc0004003801a 0x9a400f81bf02a2)) (q (w 0x7400189a702ca 0xf401581170082 0x25c15a81be8007 0xc18c890e803b) (w 0x74506401f807a 0xc4200ec9bf022e 0x343c0328151033a 0x9b40df8131024a))) (q (q (w 0xc00f801d02ca 0xe0158117001a 0xaa200ec15104e9 0x3ca00fc1170286) (w 0xac001801f003a 0x7609181d88007 0x3200fc5a70049 0x258400680bd0146)) (q (w 0xf62d680028057 0x53407a402b8056 0x1064ae8002807f 0x1462f084050f91) (w 0x259436581031a21 0x9e2033c029087e 0x181407180bb1ab6 0x2d4055845b02e2)))) (q (q (q (w 0x10140e385e1026a 0x35c421482e10a2e 0x226c42488d91d9a 0x3b40288917122a) (w 0x3440a34051880a 0x11c4055817102da 0x21247668d7108fe 0x2b9c0e385e11136)) (q (w 0x2ce2039c4051b56 0x18340cf8d71086a 0x233403988dd08b6 0x8c26784d11082) (w 0x1e342d184051b56 0xf0c01f40238bc2 0x1f242e985a312ee 0x17c07d4073800e))) (q (q (w 0x7f410882030502 0x2b5c5898ac5012a 0x1c06e890b122e 0x18440bf83ce800f) (w 0x1d1c2d1854b12ee 0x17b400380730dd6 0x34c1db805512d2 0x15b419282650716)) (q (w 0xd7c492896d029a 0x9543538aa4800f 0x1c039c96700bf 0x1e357814d0d5a) (w 0x40c2fa809b12cd 0x1fe492896d04ca 0x150c55f89110045 0x1bc43338747012a))))))))) (q (q (q (q (q (q (q (w 0x1ab402886eb0dda 0x1c03986af029a 0x25b4492807f12ca 0x534356832504ca) (w 0x3401480670d5e 0x25fc020802b0006 0x2efc2824007807a 0x225c48885df0baa)) (q (w 0x25b44928abf058a 0xe9400986150672 0xf60a6805e8047 0x1464b3801313bd) (w 0x8c0288ba90079 0x3d404685828047 0xf655287830ac2 0xc00680230335))) (q (q (w 0x3b82003c0070056 0x11c01e40238ada 0x2ea409a814d0f2e 0xac3658023004a) (w 0x104001800d000e 0x8e5d4800c800f 0x10342f08e231a6d 0x29ac013402b8de6)) (q (w 0x6fc0bb8aa4804f 0x53400884a90332 0xc0118007027a 0x38c57680548007) (w 0x25d4083858e800f 0x5fc0e7403d92c2 0x612020c1230262 0x12a2023c4f90b9e)))) (q (q (q (w 0x14625183dd0296 0x1abc02fcc4b0005 0x1ce4b9800c80cf 0xc0a48575146d) (w 0x1cc0aa800d0086 0x1ce25680028087 0x11c1e7407f801a 0x16b416e4047845e)) (q (w 0x259a04ac003011b 0x35404a89610116 0x83c48b8b13171a 0x342048b470b5a) (w 0xfa204bc0030086 0x15cc01b409d8812 0x2c4c042836d005a 0x24445a58eeb122e))) (q (q (w 0x83c2048003168e 0x2ca016c00d0de6 0xdb401284bb01c6 0x83c16e8b75010a) (w 0xc5a389171626 0xb201bc00d0812 0x22c4db402d924a 0x112c01685a501ca)) (q (w 0x245c58980d515fa 0x1eac04e8409168e 0x25c01b800d0006 0x3402187ab013a) (w 0x2582016c3a50006 0x354528808d0116 0x2e343d5809d0b5a 0xc17789171626))))) (q (q (q (q (w 0xb40aa800d041e 0xa3414240378a76 0x94071857f0396 0x21407b836d0976) (w 0x2d1c48b8b13041e 0x3406a821b080e 0x2f2c2ba40438006 0x3405386eb0036)) (q (w 0x21e4563820f0cd2 0x34001878703a6 0xc0a48a3712fe 0x259a042c02d006e) (w 0x74c1e0896101f2 0x2e34021820f07e2 0x2d1c04e89171626 0x101c04287ab01aa))) (q (q (w 0xb40068003041e 0x25d2016c3a5006e 0x2c547734037820e 0x7b41da8c2b12ea) (w 0xc3c384c5006e 0xb404a85a7001a 0x1a41f340378b5a 0x54c4b384410656)) (q (w 0x25a407186d30d96 0x7f425d8b1f0b0e 0x2f2c02684ab0cd6 0x1e1c379864f0d5e) (w 0x2cbc56d88890bc2 0x2d2c48b88491216 0x10340018c2d1222 0x1e0c19783b5001a)))) (q (q (q (w 0x8bc24c83888087 0xc3c18977079a 0x10c15b86d30b46 0x10e2d6809512ea) (w 0x25da015c02b12c1 0x168c32683910462 0xac4b086b51226 0x2cbc3c387ab12ea)) (q (w 0x10340018c2d1216 0x5542d68043001a 0xae01680370b4e 0x79a01bc5ab12fd) (w 0x24424b82af036a 0x9d4053808b094a 0xcbc09d826901c2 0x76a021c3b50846))) (q (q (w 0xa6c45a81d51b0a 0x15c26986d70552 0xc1348275014e 0x136015813b005a) (w 0xb401b8b4d14fa 0x15e0018149146e 0x95c09481730151 0x26400b8de70102)) (q (w 0x28341d7844f065a 0xaa40ea80f314d6 0x26fc00680650276 0xdc53e8b4d00ae) (w 0xac0018149146e 0x15c0328575005a 0x340158149146e 0x1dc4d540178006)))))) (q (q (q (q (q (w 0xa02bcc4b0d6a 0x39463c406585ba 0x1a601580650046 0x119c1468485192d) (w 0x1a423482a90272 0x5c016835f01c2 0x8c01580650276 0x15a034c5ab00cb)) (q (w 0x41c05b857f0112 0xb4001800d0bf6 0x8c0158069004a 0x10a4038816080ef) (w 0x226c02b85e3031e 0x1dc2068b47122e 0x1a4012802308e6 0x34379802b005a))) (q (q (w 0x5e00b800300ca 0x4ec1da832f0525 0x4ec08980ac80af 0x2ea407286e480e3) (w 0x11a43c1804d1952 0xc006878700d2 0x4ec032802d06be 0xc6a00bc02b002e)) (q (w 0xa54487402b8d5e 0x29c00d858d0536 0x25fc00b813b04d2 0xc0a48a37137e) (w 0xe94205847c805b 0xbfc48e80cd15ca 0x18142ba81a10f9a 0x1bac00d85030e1a)))) (q (q (q (w 0x1c4053827500da 0xc01687ab0f0e 0x13609d8017064a 0x140428182950509) (w 0x196192861d00da 0x19e006806708e5 0x1a60268003032e 0x1a400981030749)) (q (w 0xc02682dd002e 0x6c416e40698d96 0x1014024818e80db 0x1b42fa816b1d72) (w 0x1a403385e30046 0xc9416e82690d96 0xc0268787002e 0x169403d402d805a))) (q (q (w 0x344b0805f0d5e 0x27c016c07f005a 0x1abc07040498006 0x25844b282cf087e) (w 0xdc0248017001a 0x13600680730b56 0x1ac15082ff04e9 0x1742d589610496)) (q (w 0x13420d8003005a 0xc2568049002e 0x4ec01c404d801a 0x13401680490073) (w 0x1abc07280d680bb 0x3402e89eb087e 0xb6026802d0092 0x13e464b40498b4e))))) (q (q (q (q (w 0x3fc482404d83d2 0x94c050405d820a 0x7440eb84f90786 0xc023822f077a) (w 0x25d400b841f005a 0xb42d189770092 0x1c02d8aee808f 0x259402380e300aa)) (q (w 0x25d44bf896712c2 0x5c024807f007a 0x25d2003c02d0006 0x36c0c3403d8092) (w 0x211424789050752 0xd410a804d06ba 0xa3c01783bd04b2 0xecc12a804502fa))) (q (q (w 0xf403f89610642 0x1c1d68017083e 0x16b401640078046 0x25b2003c0070047) (w 0x1c017c02d0b5a 0xc01182dc800f 0x1b4a003c007006b 0x25844b2858f056e)) (q (w 0x32a401680170b5a 0x2ae40018787001a 0xd40018787001a 0xd4770802c806b) (w 0x1de44c983c2806b 0x1aa4117847b0852 0x2cbc4b4829901e2 0x2435686af0ac2)))) (q (q (q (w 0x102c21f897703fe 0x168c19c87ab0bc2 0x8c4b3897f124a 0x1e1c0038017001a) (w 0x23401a802d0006 0x2582003c02d0006 0x2a94256843f0056 0xb4001800d0b5a)) (q (w 0xb40018007011a 0x12401680df006a 0x1e0188003805e 0xa004c77f0005) (w 0x130c001400d898e 0x8e3c08002802f 0xa015c2290005 0x19f4001402d8a52))) (q (q (w 0xc63628002805f 0xa01ac21f0005 0x2434001403d8456 0x11e3018002808b) (w 0xa024ce190005 0x30400140558256 0x17e1c6800280b7 0xa033c3230005)) (q (w 0x194c001406980fa 0x1b626d800280d7 0xa039c6990005 0xae400140778426) (w 0x1f6434800280f7 0xa00ac0150005 0x864001407f81fa 0x21605780028103))))))) (q (q (q (q (q (q (w 0xa044c49f0005 0x15340014091872a 0x21e0438002812b 0xa00cc0190005) (w 0x1bc0014097834e 0x14e02980548007 0x2a942b080f10121 0x14c552406f800e)) (q (w 0x12645524053800e 0x5341c882e7000e 0x14c03783ad00ee 0x8423a8a1880a7) (w 0x14c770406f8ba6 0x19c19981f48133 0xe440a6813d0022 0x27604c80a68023))) (q (q (w 0x6c050c269071d 0x26404e83bd0276 0xf3424c86a0813b 0x1eac22085a514ea) (w 0x1dc53e8a1912ea 0x14c04f40a380a6 0x121c01240a5813a 0x25c2c940a980a6)) (q (w 0x4d403b83190932 0x14c012803b18f2 0x25e049896a8077 0x14c012803b0b56) (w 0x249404d403b8152 0x9942d5896b12da 0x28ba04dc053004a 0x25c00285a1007e)))) (q (q (q (w 0x1dc64f8d190136 0x2a401d8053004a 0xee04c80a5013a 0xe4402980a31405) (w 0x8419a811e807f 0x120c016874c812f 0xb0204dc13b04d2 0x28201fc03f03de)) (q (w 0xfc04ec0210276 0x148201fc46f0722 0x3462007c073001e 0x26402983b9007e) (w 0x49a01fc3a50076 0x14c01f8073809e 0xb411b403f8076 0x24aa016c14d0096))) (q (q (w 0x7cc0d684ff0042 0x28e01f80108143 0xb409385ab0125 0xfc1d280a3004a) (w 0xb602980990076 0xd8c01dc5d3071d 0xce476b89b5040a 0x102c093809b0276)) (q (w 0x1eac1348391009e 0x841c7403f80a6 0xe44134803f1406 0x14c02781270276) (w 0x3e1c8800e807f 0x29f40278a3706d2 0x264052803f00a6 0x46a016c3a5005a))))) (q (q (q (q (w 0x12c1348067002a 0x5603b814d0722 0x11a2016c099005a 0xfe1af80250276) (w 0x14c01f80430345 0x31e201fc02d0132 0xfc01c8099001e 0x3e0298099005a)) (q (w 0xfc007805300e5 0x16ea007c099002a 0x18c0288619008e 0x44c02980770276) (w 0xb60f7844706a6 0x14c027809d0749 0xb601680370722 0x1aa4041876500d5))) (q (q (w 0x242c1cc81fd165e 0x174c050806f06c6 0x26d43d5833b066a 0x27ac50c89750fb6) (w 0x13c3c3807714fa 0x25a01fc39100a6 0xe940298037009e 0x3c045802d007e)) (q (w 0x14c04f80990226 0x244401d8c64805b 0x26c1348141157e 0xe4402989b50276) (w 0x504005403b8816 0x1b4589844705fa 0x258448b89690d36 0x16ac6328aef18f2)))) (q (q (q (w 0x102c6f5803b0bce 0xe440298077074a 0x14c68c400b8116 0xb404c800f0016) (w 0x44005c053013e 0x2c00a8053003e 0xec40368cd88017 0xd2c1d6825500d2)) (q (w 0x167c29089768023 0x8c04283910b56 0x14c00880990072 0x52008c053013e) (w 0x3c00580110132 0x2a9402e80908017 0x46040800f8b5a 0x2440bc81ef0a5d))) (q (q (w 0x361403f8969009a 0x16b41d28aa5001e 0x3e0aa800d0012 0x3c08381ed00b5) (w 0x1d84023400f9dc2 0x36e400540158ee2 0x9a409d8060803f 0x26d2016c113014e)) (q (w 0x422016c02d00e2 0xb423780210226 0xb6018809a8043 0x7c00780210749) (w 0x25fc0038d16803f 0x16200fc00f003e 0x9a010c00700ae 0x840f6800b08de)))))) (q (q (q (q (q (w 0x3e007801f04ba 0x245c58989cf14a1 0x3924100401f85de 0x6646c38b1c8043) (w 0x4f4010804102fe 0xcbc1d2801f0246 0x38c02a800f00be 0x2a00fc1c50122)) (q (w 0xcc4b040219d5a 0x86010800b0b5a 0x78a00fcee1003e 0x3bdc2288165088a) (w 0x122013c00900f2 0xecc013810b065e 0x3c0108091001a 0x1ea00fcee1003e))) (q (q (w 0xc2d686d3006a 0x158415380910202 0x554770801f0007 0x86003801f954a) (w 0x1f5c27580950031 0x13a40ea81e50952 0x7c09d8269052e 0x222013c00b0062)) (q (w 0x13ac0c580190952 0xc401380170732 0x25d400f82690276 0x8400785d30bce) (w 0x12a46a3874a802f 0xa6c14b860503aa 0x66005813b0f1e 0x36e40c58c791369)))) (q (q (q (w 0x6c05380890952 0x31944858b2f0032 0x9a409d8031081a 0x8400f800f005a) (w 0x3e00580170f56 0x145200bcc7901ad 0x1dcc0928593002a 0x55c1488041003a)) (q (w 0x7c08b83190246 0x3e0078021002e 0x3c0108a7d006e 0x1cc4397802e801f) (w 0xc6400e81bf0ee2 0x1c007808c802b 0x27d40098a36802f 0x5c04f4013801e))) (q (q (w 0x3c4ae4017801e 0x660078075000e 0x1e242d6805f011d 0x4c4bf401d8016) (w 0x7600e80068027 0x1e242d68011011d 0x21c76440118016 0x364482803d008a)) (q (w 0x225408e8ed30852 0x38c03f85fd12d2 0x5c091809100aa 0x2042f080190806) (w 0x2a94004800d00fa 0x36e44b28267038a 0x7400885ad02ba 0x1c009800f0016))))) (q (q (w 0x16402580648013 0x24c2cf850d1b72 0x14014848712fe 0x6400b8009004a) (w 0x9ca002c00b001e 0x1c00285ad0006 0x203c01580148007 0x6c6dc808900b2)) (q (w 0x12c13480010536 0x947708c790632 0x1401180170006 0xb001e) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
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
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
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
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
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
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h44 h56 h58 h60 h64 h76 h100 h120 h126 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2459456 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3321,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z869,Z4040,Z869,Z869⟩,Z1514,(R Z2380 u126 126)⟩,⟨⟨(R Z296 u69 69),Z3574,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1018,Z4140,Z1018,Z1018⟩,Z1633,Z2591⟩,⟨⟨Z476,Z3837,Z476,Z476⟩,Z1177,(R u101 Z1889 101),Z2786⟩,⟨⟨Z699,(R Z3959 u76 76),Z699,Z699⟩,Z1336,(R Z2166 u108 108),(R u121 Z2981 121)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3385,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z901,Z4060,Z901,Z901⟩,Z1543,Z2430⟩,⟨⟨(R u71 Z331 71),Z3645,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1058,Z1655,Z2641⟩,⟨⟨Z532,Z3885,Z532,Z532⟩,Z1219,(R u101 Z1934 101),Z2843⟩,⟨⟨(R u7 Z725 7),Z3979,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1384,(R u44 Z2227 44),(R u121 Z3040 121)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3449,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z926,Z4086,Z926,Z926⟩,Z1566,(R Z2482 u108 108)⟩,⟨⟨(R u71 Z366 71),Z3713,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1103,(R u100 Z1749 100),(R u120 Z2680 120)⟩,⟨⟨Z609,Z3919,Z609,Z609⟩,(R u57 Z1248 57),(R u101 (R u71 Z2000 71) 101),(R u120 Z2905 120)⟩,⟨⟨Z770,Z3998,Z770,Z770⟩,Z1450,Z2299,(R (R Z3179 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3522,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z967,Z4118,Z967,Z967⟩,Z1595,Z2541⟩,⟨⟨Z436,Z3776,Z436,Z436⟩,(R u7 Z1137 7),(R u100 Z1847 100),(R u101 Z2740 101)⟩,⟨⟨Z657,(R Z3940 u76 76),Z657,Z657⟩,Z1296,(R u121 Z2093 121),(R u121 Z2931 121)⟩,⟨⟨(R Z806 u76 76),Z4018,(R Z806 u76 76),(R Z806 u76 76)⟩,Z1498,Z2345,Z3257⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3327,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z878,Z4044,Z878,Z878⟩,Z1518,Z2388⟩,⟨⟨(R u7 Z306 7),Z3589,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1022,Z4146,Z1022,Z1022⟩,Z1637,Z2598⟩,⟨⟨Z486,Z3868,Z486,Z486⟩,Z1187,(R u101 Z1895 101),Z2798⟩,⟨⟨Z703,Z3963,Z703,Z703⟩,Z1340,Z2170,(R u60 (R u57 Z3001 57) 60)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3397,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z905,Z4068,Z905,Z905⟩,Z1553,(R u44 Z2436 44)⟩,⟨⟨(R u7 Z336 7),Z3665,(R u7 Z336 7),(R u7 Z336 7)⟩,(R Z1070 u69 69),Z1659,Z2645⟩,⟨⟨(R Z541 u76 76),Z3897,(R Z541 u76 76),(R Z541 u76 76)⟩,(R u120 Z1223 120),(R u101 Z1938 101),(R u120 Z2886 120)⟩,⟨⟨(R u71 Z740 71),Z3983,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1391,(R u44 Z2236 44),Z3105⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3458,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z940,Z4090,Z940,Z940⟩,Z1581,(R Z2486 u108 108)⟩,⟨⟨(R u71 Z370 71),Z3742,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1112,(R u100 Z1753 100),(R u100 Z2689 100)⟩,⟨⟨Z626,Z3923,Z626,Z626⟩,(R u57 Z1254 57),(R u100 Z2048 100),(R u120 Z2909 120)⟩,⟨⟨Z775,Z4002,Z775,Z775⟩,Z1470,(R u101 Z2311 101),(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨⟨Z261,Z3530,Z261,Z261⟩,⟨(R Z991 u28 28),Z4122,(R Z991 u28 28),(R Z991 u28 28)⟩,Z1603,Z2557⟩,⟨⟨Z450,Z3784,Z450,Z450⟩,(R u7 Z1146 7),(R (R u100 Z1865 100) u108 108),Z2748⟩,⟨⟨Z674,(R Z3944 u76 76),Z674,Z674⟩,(R (R Z1312 u28 28) u58 58),(R u121 Z2106 121),(R u121 Z2935 121)⟩,⟨⟨(R u1 Z823 1),Z4024,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1502,Z2349,Z3261⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3335,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z884,Z4050,Z884,Z884⟩,Z1528,Z2411⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3613,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,⟨Z1032,Z4152,Z1032,Z1032⟩,Z1643,Z2618⟩,⟨⟨Z493,Z3876,Z493,Z493⟩,Z1199,(R u101 Z1901 101),(R Z2829 u56 56)⟩,⟨⟨(R u7 Z710 7),Z3969,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1361,Z2196,(R u57 Z3011 57)⟩⟩,⟨⟨⟨Z61,Z3427,Z61,Z61⟩,⟨Z909,Z4072,Z909,Z909⟩,Z1557,Z2463⟩,⟨⟨(R u7 Z341 7),Z3689,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1076,(R u37 (R u1 Z1678 1) 37),Z2651⟩,⟨⟨(R u44 Z553 44),Z3902,(R u44 Z553 44),(R u44 Z553 44)⟩,(R u120 Z1227 120),Z1957,(R u120 Z2892 120)⟩,⟨⟨(R u71 Z748 71),Z3988,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1422,Z2276,(R u57 Z3112 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3501,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z948,Z4094,Z948,Z948⟩,Z1585,(R u57 Z2493 57)⟩,⟨⟨(R u1 Z392 1),Z3754,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1124,Z1757,(R u37 Z2710 37)⟩,⟨⟨Z632,Z3927,Z632,Z632⟩,(R u121 Z1271 121),(R u120 Z2053 120),(R u57 Z2920 57)⟩,⟨⟨Z787,Z4008,Z787,Z787⟩,Z1485,Z2325,(R Z3234 u64 64)⟩⟩,⟨⟨⟨Z285,Z3546,Z285,Z285⟩,⟨Z998,Z4130,Z998,Z998⟩,Z1608,(R Z2566 u58 58)⟩,⟨⟨Z456,Z3810,Z456,Z456⟩,(R u71 Z1163 71),(R (R u100 Z1870 100) u108 108),Z2770⟩,⟨⟨Z678,(R Z3949 u76 76),Z678,Z678⟩,Z1319,(R u44 Z2130 44),(R u121 Z2939 121)⟩,⟨⟨(R u65 Z847 65),Z4028,(R u65 Z847 65),(R u65 Z847 65)⟩,Z1506,Z2362,(R u120 Z3299 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3341,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z894,Z4056,Z894,Z894⟩,Z1534,Z2418⟩,⟨⟨(R u71 Z322 71),Z3618,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1051,(R Z4160 u126 126),Z1051,Z1051⟩,Z1649,Z2633⟩,⟨⟨Z514,Z3880,Z514,Z514⟩,(R u120 Z1212 120),(R u37 Z1913 37),(R u120 Z2836 120)⟩,⟨⟨(R u7 Z719 7),Z3973,(R u7 Z719 7),(R u7 Z719 7)⟩,(R Z1365 u28 28),(R Z2220 u108 108),(R u121 Z3036 121)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3441,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z914,Z4078,Z914,Z914⟩,Z1562,Z2470⟩,⟨⟨(R u71 Z361 71),Z3706,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1089,(R u101 (R u65 Z1704 65) 101),(R u120 Z2674 120)⟩,⟨⟨(R Z567 u28 28),Z3910,(R Z567 u28 28),(R Z567 u28 28)⟩,(R u57 Z1239 57),(R u37 (R u7 Z1974 7) 37),(R u120 Z2898 120)⟩,⟨⟨Z758,Z3992,Z758,Z758⟩,(R (R Z1444 u76 76) u124 124),(R u37 Z2287 37),(R u121 Z3144 121)⟩⟩,⟨⟨⟨Z141,Z3509,Z141,Z141⟩,⟨Z958,Z4114,Z958,Z958⟩,Z1590,(R u121 Z2525 121)⟩,⟨⟨(R u65 Z421 65),Z3762,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1128,(R Z1787 u36 36),(R u101 Z2732 101)⟩,⟨⟨(R Z647 u69 69),(R Z3936 u126 126),(R Z647 u69 69),(R Z647 u69 69)⟩,(R u121 Z1279 121),(R u120 Z2057 120),(R u57 Z2927 57)⟩,⟨⟨Z799,Z4012,Z799,Z799⟩,Z1494,Z2339,Z3245⟩⟩,⟨⟨⟨Z290,Z3568,Z290,Z290⟩,⟨Z1005,Z4134,Z1005,Z1005⟩,(R (R Z1629 u28 28) u64 64),Z2586⟩,⟨⟨Z460,Z3824,Z460,Z460⟩,(R u71 Z1171 71),(R u37 Z1879 37),(R Z2774 u56 56)⟩,⟨⟨Z685,(R Z3953 u76 76),Z685,Z685⟩,Z1328,Z2150,(R u121 Z2943 121)⟩,⟨⟨(R u65 Z856 65),Z4034,(R u65 Z856 65),(R u65 Z856 65)⟩,Z1510,Z2373,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3322,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z873,Z4041,Z873,Z873⟩,Z1515,(R Z2381 u126 126)⟩,⟨⟨(R Z298 u69 69),Z3575,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1019,Z4141,Z1019,Z1019⟩,Z1634,Z2592⟩,⟨⟨Z483,Z3854,Z483,Z483⟩,Z1182,(R u101 Z1890 101),(R u120 Z2791 120)⟩,⟨⟨Z700,Z3960,Z700,Z700⟩,Z1337,(R Z2167 u108 108),(R u121 Z2982 121)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3386,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z902,(R Z4063 u126 126),Z902,Z902⟩,(R Z1550 u126 126),Z2432⟩,⟨⟨(R u71 Z332 71),Z3651,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1060,Z1656,Z2642⟩,⟨⟨Z535,Z3886,Z535,Z535⟩,Z1220,(R u101 Z1935 101),Z2847⟩,⟨⟨(R u71 Z733 71),Z3980,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1388,(R u60 (R u44 Z2229 44) 60),(R u121 Z3041 121)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3452,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z932,Z4087,Z932,Z932⟩,Z1568,(R Z2483 u108 108)⟩,⟨⟨(R u71 Z367 71),Z3722,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1104,(R u100 Z1750 100),(R u100 Z2683 100)⟩,⟨⟨(R Z620 u5 5),Z3920,(R Z620 u5 5),(R Z620 u5 5)⟩,(R u57 Z1250 57),Z2011,(R u120 Z2906 120)⟩,⟨⟨Z771,Z3999,Z771,Z771⟩,Z1461,(R u101 Z2304 101),(R (R Z3180 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3524,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z969,Z4119,Z969,Z969⟩,Z1597,Z2542⟩,⟨⟨Z440,Z3778,Z440,Z440⟩,(R u7 Z1139 7),(R u100 Z1848 100),(R u101 Z2742 101)⟩,⟨⟨Z659,(R Z3941 u76 76),Z659,Z659⟩,(R Z1309 u28 28),(R u121 Z2096 121),(R u121 Z2932 121)⟩,⟨⟨(R Z809 u76 76),Z4019,(R Z809 u76 76),(R Z809 u76 76)⟩,Z1499,Z2346,Z3258⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3328,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z879,Z4045,Z879,Z879⟩,Z1519,Z2404⟩,⟨⟨(R u7 Z314 7),Z3591,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1023,Z4147,Z1023,Z1023⟩,Z1638,Z2601⟩,⟨⟨(R Z487 u76 76),Z3873,(R Z487 u76 76),(R Z487 u76 76)⟩,Z1193,(R u101 Z1896 101),(R Z2804 u126 126)⟩,⟨⟨Z704,Z3964,Z704,Z704⟩,Z1341,(R u44 Z2174 44),(R u60 (R u57 Z3002 57) 60)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3412,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z906,Z4069,Z906,Z906⟩,Z1554,(R u44 Z2442 44)⟩,⟨⟨(R u7 Z337 7),Z3666,(R u7 Z337 7),(R u7 Z337 7)⟩,(R Z1072 u69 69),(R u37 (R u1 Z1666 1) 37),Z2646⟩,⟨⟨(R Z543 u76 76),Z3898,(R Z543 u76 76),(R Z543 u76 76)⟩,(R u120 Z1224 120),(R u101 Z1939 101),(R u120 Z2887 120)⟩,⟨⟨(R u71 Z742 71),Z3984,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1392,(R u60 (R u44 Z2239 44) 60),(R u57 Z3106 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3469,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z944,Z4091,Z944,Z944⟩,Z1582,(R Z2487 u108 108)⟩,⟨⟨Z386,Z3746,Z386,Z386⟩,Z1119,(R u100 Z1754 100),(R u120 (R u100 Z2692 100) 120)⟩,⟨⟨Z628,Z3924,Z628,Z628⟩,(R u121 Z1265 121),(R u120 (R u100 Z2049 100) 120),(R u120 Z2910 120)⟩,⟨⟨Z777,Z4004,Z777,Z777⟩,Z1471,(R u101 Z2313 101),Z3211⟩⟩,⟨⟨⟨Z264,Z3531,Z264,Z264⟩,⟨(R Z992 u28 28),Z4123,(R Z992 u28 28),(R Z992 u28 28)⟩,Z1604,(R Z2562 u58 58)⟩,⟨⟨Z452,Z3786,Z452,Z452⟩,(R u7 Z1148 7),(R u100 Z1867 100),Z2753⟩,⟨⟨Z675,(R Z3945 u76 76),Z675,Z675⟩,(R Z1313 u58 58),(R u121 Z2109 121),(R u121 Z2936 121)⟩,⟨⟨(R u65 Z840 65),Z4025,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1503,Z2351,Z3262⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3336,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z887,Z4052,Z887,Z887⟩,Z1529,Z2412⟩,⟨⟨(R u71 Z319 71),Z3614,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1046 u5 5),Z4153,(R Z1046 u5 5),(R Z1046 u5 5)⟩,Z1644,Z2620⟩,⟨⟨Z496,Z3877,Z496,Z496⟩,(R Z1205 u56 56),(R u101 (R Z1904 u69 69) 101),(R Z2830 u56 56)⟩,⟨⟨(R u7 Z713 7),Z3970,(R u7 Z713 7),(R u7 Z713 7)⟩,(R Z1362 u28 28),(R Z2217 u108 108),(R u57 Z3012 57)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3433,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z910,Z4073,Z910,Z910⟩,Z1558,Z2464⟩,⟨⟨(R u7 Z342 7),Z3690,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1080,(R u101 (R u65 Z1692 65) 101),(R u60 Z2656 60)⟩,⟨⟨(R u44 Z555 44),Z3904,(R u44 Z555 44),(R u44 Z555 44)⟩,(R u120 Z1228 120),(R u37 (R u7 Z1962 7) 37),(R u120 Z2894 120)⟩,⟨⟨(R u71 Z749 71),Z3989,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1425,(R u37 Z2278 37),(R u57 Z3118 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3503,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z950,(R Z4100 u126 126),Z950,Z950⟩,Z1586,(R u121 Z2516 121)⟩,⟨⟨(R u1 Z398 1),Z3756,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1125,Z1758,(R u37 Z2712 37)⟩,⟨⟨Z635,Z3928,Z635,Z635⟩,(R u121 Z1274 121),(R u120 (R u100 Z2054 100) 120),(R u57 Z2922 57)⟩,⟨⟨Z788,Z4009,Z788,Z788⟩,Z1487,Z2329,(R Z3235 u64 64)⟩⟩,⟨⟨⟨Z287,Z3563,Z287,Z287⟩,⟨Z1001,Z4131,Z1001,Z1001⟩,Z1614,(R Z2567 u58 58)⟩,⟨⟨Z457,Z3820,Z457,Z457⟩,(R u71 Z1165 71),(R u37 Z1873 37),Z2771⟩,⟨⟨Z680,(R Z3950 u76 76),Z680,Z680⟩,Z1320,(R u44 Z2132 44),(R u121 Z2940 121)⟩,⟨⟨(R u65 Z849 65),Z4029,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1507,Z2366,Z3300⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3351,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z895,Z4057,Z895,Z895⟩,Z1537,Z2420⟩,⟨⟨(R u71 Z327 71),Z3619,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1053,Z4161,Z1053,Z1053⟩,Z1651,Z2637⟩,⟨⟨Z515,Z3881,Z515,Z515⟩,Z1213,(R u37 Z1915 37),(R u120 Z2837 120)⟩,⟨⟨(R u7 Z720 7),Z3974,(R u7 Z720 7),(R u7 Z720 7)⟩,(R Z1366 u28 28),(R Z2221 u108 108),(R u121 Z3037 121)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3443,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z915,Z4083,Z915,Z915⟩,Z1563,Z2471⟩,⟨⟨(R u71 Z362 71),Z3708,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1097,Z1712,(R u100 Z2676 100)⟩,⟨⟨Z599,Z3912,Z599,Z599⟩,(R u57 Z1242 57),(R u101 (R u71 Z1988 71) 101),(R u120 Z2899 120)⟩,⟨⟨Z761,Z3993,Z761,Z761⟩,(R (R Z1445 u76 76) u124 124),(R u37 Z2291 37),(R u121 Z3149 121)⟩⟩,⟨⟨⟨Z152,Z3512,Z152,Z152⟩,⟨Z961,Z4115,Z961,Z961⟩,Z1591,(R u121 Z2529 121)⟩,⟨⟨(R u65 Z424 65),Z3763,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1129,(R u100 Z1799 100),(R u101 Z2734 101)⟩,⟨⟨(R Z651 u69 69),Z3937,(R Z651 u69 69),(R Z651 u69 69)⟩,(R u121 Z1280 121),(R u57 Z2067 57),(R u57 Z2928 57)⟩,⟨⟨Z800,(R Z4015 u126 126),Z800,Z800⟩,Z1495,Z2341,Z3253⟩⟩,⟨⟨⟨Z293,Z3569,Z293,Z293⟩,⟨Z1011,Z4135,Z1011,Z1011⟩,(R Z1630 u64 64),Z2588⟩,⟨⟨Z462,Z3825,Z462,Z462⟩,(R u71 Z1172 71),(R u37 Z1880 37),(R Z2776 u56 56)⟩,⟨⟨Z687,(R Z3954 u76 76),Z687,Z687⟩,Z1329,Z2161,(R u121 Z2944 121)⟩,⟨⟨Z859,Z4035,Z859,Z859⟩,Z1511,(R Z2376 u126 126),Z3318⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3324,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z875,Z4042,Z875,Z875⟩,Z1516,Z2382⟩,⟨⟨(R u7 Z304 7),Z3577,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1020,Z4142,Z1020,Z1020⟩,Z1635,Z2593⟩,⟨⟨Z484,Z3861,Z484,Z484⟩,Z1183,(R u101 Z1891 101),(R u120 Z2792 120)⟩,⟨⟨Z701,Z3961,Z701,Z701⟩,Z1338,Z2168,Z2999⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3388,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z903,Z4064,Z903,Z903⟩,(R Z1551 u126 126),Z2434⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3661,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1064,Z1657,Z2643⟩,⟨⟨Z538,(R Z3895 u76 76),Z538,Z538⟩,(R u120 Z1221 120),(R u101 Z1936 101),Z2850⟩,⟨⟨(R u71 Z736 71),Z3981,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1389,(R u60 (R u44 Z2233 44) 60),(R Z3050 u124 124)⟩⟩,⟨⟨⟨Z87,Z3454,Z87,Z87⟩,⟨Z935,Z4088,Z935,Z935⟩,Z1572,(R Z2484 u108 108)⟩,⟨⟨(R u71 Z368 71),Z3725,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1107,(R u100 Z1751 100),(R u120 (R u100 Z2685 100) 120)⟩,⟨⟨(R Z621 u5 5),Z3921,(R Z621 u5 5),(R Z621 u5 5)⟩,(R u57 Z1251 57),(R (R Z2032 u36 36) u56 56),(R u120 Z2907 120)⟩,⟨⟨Z772,Z4000,Z772,Z772⟩,Z1467,(R u101 Z2307 101),(R (R Z3181 u58 58) u64 64)⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3527,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z970,Z4120,Z970,Z970⟩,Z1598,Z2545⟩,⟨⟨Z443,Z3780,Z443,Z443⟩,(R u7 Z1141 7),(R u100 Z1856 100),(R u101 Z2745 101)⟩,⟨⟨Z661,(R Z3942 u76 76),Z661,Z661⟩,(R (R Z1310 u28 28) u58 58),(R u121 Z2100 121),(R u121 Z2933 121)⟩,⟨⟨Z811,Z4021,Z811,Z811⟩,Z1500,Z2347,Z3259⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3331,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z881,(R Z4048 u126 126),Z881,Z881⟩,Z1520,Z2408⟩,⟨⟨(R u7 Z315 7),Z3593,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1025,Z4148,Z1025,Z1025⟩,Z1639,Z2615⟩,⟨⟨(R Z488 u76 76),Z3874,(R Z488 u76 76),(R Z488 u76 76)⟩,Z1194,(R u101 Z1898 101),Z2806⟩,⟨⟨Z705,Z3966,Z705,Z705⟩,Z1355,(R u44 Z2177 44),(R u60 (R u57 Z3003 57) 60)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3424,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z907,Z4070,Z907,Z907⟩,Z1555,(R u44 Z2448 44)⟩,⟨⟨(R u7 Z339 7),Z3668,(R u7 Z339 7),(R u7 Z339 7)⟩,(R Z1074 u69 69),(R u37 (R u1 Z1672 1) 37),Z2647⟩,⟨⟨(R Z544 u76 76),Z3899,(R Z544 u76 76),(R Z544 u76 76)⟩,Z1225,(R u101 Z1940 101),(R u120 Z2888 120)⟩,⟨⟨(R u71 Z745 71),Z3985,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1393,(R u60 (R u44 Z2242 44) 60),(R u57 Z3110 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3488,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z945,Z4092,Z945,Z945⟩,Z1583,Z2488⟩,⟨⟨Z387,Z3752,Z387,Z387⟩,Z1121,Z1755,Z2700⟩,⟨⟨Z629,Z3925,Z629,Z629⟩,(R u121 Z1268 121),(R u120 Z2051 120),(R u120 Z2911 120)⟩,⟨⟨Z778,Z4006,Z778,Z778⟩,Z1472,(R u101 Z2316 101),(R Z3232 u64 64)⟩⟩,⟨⟨⟨Z267,Z3534,Z267,Z267⟩,⟨(R Z994 u28 28),(R Z4128 u126 126),(R Z994 u28 28),(R Z994 u28 28)⟩,Z1605,(R Z2563 u58 58)⟩,⟨⟨Z453,Z3787,Z453,Z453⟩,(R u7 Z1149 7),(R (R u100 Z1868 100) u108 108),Z2758⟩,⟨⟨Z676,(R Z3946 u76 76),Z676,Z676⟩,(R (R Z1314 u28 28) u58 58),Z2117,(R u121 Z2937 121)⟩,⟨⟨(R u65 Z843 65),Z4026,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1504,Z2356,Z3263⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3337,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z891,Z4054,Z891,Z891⟩,Z1531,Z2414⟩,⟨⟨(R u71 Z320 71),Z3615,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1049 u5 5),(R Z4156 u126 126),(R Z1049 u5 5),(R Z1049 u5 5)⟩,Z1645,Z2627⟩,⟨⟨Z499,Z3878,Z499,Z499⟩,Z1209,Z1905,(R u120 Z2833 120)⟩,⟨⟨(R u7 Z714 7),Z3971,(R u7 Z714 7),(R u7 Z714 7)⟩,(R Z1363 u28 28),(R Z2218 u108 108),(R u57 Z3014 57)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3434,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z911,Z4074,Z911,Z911⟩,Z1559,Z2465⟩,⟨⟨(R u7 Z344 7),Z3699,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1083,(R u101 (R u65 Z1698 65) 101),(R u60 Z2662 60)⟩,⟨⟨(R u44 Z559 44),Z3906,(R u44 Z559 44),(R u44 Z559 44)⟩,Z1229,(R u37 (R u7 Z1971 7) 37),(R u120 Z2895 120)⟩,⟨⟨(R u71 Z751 71),Z3990,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1431,(R u37 Z2281 37),(R u121 Z3142 121)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3506,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z952,Z4101,Z952,Z952⟩,Z1588,(R u121 Z2519 121)⟩,⟨⟨(R u65 Z415 65),Z3757,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1126,Z1763,(R u37 Z2716 37)⟩,⟨⟨Z641,Z3929,Z641,Z641⟩,(R u121 Z1276 121),(R u100 Z2055 100),(R u57 Z2923 57)⟩,⟨⟨Z794,Z4010,Z794,Z794⟩,Z1489,Z2332,(R Z3236 u64 64)⟩⟩,⟨⟨⟨Z288,Z3564,Z288,Z288⟩,⟨Z1002,Z4132,Z1002,Z1002⟩,(R Z1627 u28 28),Z2574⟩,⟨⟨Z458,Z3821,Z458,Z458⟩,(R u71 Z1167 71),(R u37 Z1875 37),Z2772⟩,⟨⟨Z682,(R Z3951 u76 76),Z682,Z682⟩,Z1325,(R Z2142 u58 58),(R u121 Z2941 121)⟩,⟨⟨(R u65 Z851 65),(R Z4032 u126 126),(R u65 Z851 65),(R u65 Z851 65)⟩,Z1508,Z2368,(R u120 Z3310 120)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3382,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z897,Z4058,Z897,Z897⟩,Z1538,Z2424⟩,⟨⟨(R u71 Z328 71),Z3620,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1054,(R Z4167 u126 126),Z1054,Z1054⟩,Z1653,Z2639⟩,⟨⟨Z519,Z3882,Z519,Z519⟩,(R u120 Z1215 120),(R u101 Z1932 101),(R u120 Z2839 120)⟩,⟨⟨(R u7 Z722 7),Z3975,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1373,Z2222,(R u121 Z3038 121)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3445,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z917,Z4084,Z917,Z917⟩,Z1564,Z2475⟩,⟨⟨(R u71 Z364 71),Z3710,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1098,(R Z1733 u36 36),Z2677⟩,⟨⟨Z602,Z3913,Z602,Z602⟩,(R u57 Z1244 57),(R u101 (R u71 Z1997 71) 101),(R u120 Z2900 120)⟩,⟨⟨Z764,Z3994,Z764,Z764⟩,(R (R Z1446 u76 76) u124 124),(R u37 Z2294 37),(R u121 Z3150 121)⟩⟩,⟨⟨⟨Z153,Z3515,Z153,Z153⟩,⟨Z964,Z4116,Z964,Z964⟩,Z1592,(R u121 Z2532 121)⟩,⟨⟨(R u65 Z427 65),Z3764,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u7 Z1132 7),Z1817,(R u101 Z2736 101)⟩,⟨⟨Z652,Z3938,Z652,Z652⟩,Z1282,(R u57 Z2070 57),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z804,Z4016,Z804,Z804⟩,Z1496,Z2342,Z3254⟩⟩,⟨⟨⟨(R Z294 u69 69),Z3570,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1014,(R Z4138 u126 126),Z1014,Z1014⟩,(R (R Z1631 u28 28) u64 64),Z2589⟩,⟨⟨Z472,Z3830,Z472,Z472⟩,(R u71 Z1174 71),(R u37 Z1885 37),(R u120 Z2780 120)⟩,⟨⟨Z688,(R Z3955 u76 76),Z688,Z688⟩,Z1331,(R Z2164 u108 108),(R u121 Z2945 121)⟩,⟨⟨Z864,Z4037,Z864,Z864⟩,Z1512,(R Z2378 u126 126),Z3319⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3325,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z877,Z4043,Z877,Z877⟩,Z1517,Z2385⟩,⟨⟨(R u7 Z305 7),Z3579,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1021,(R Z4145 u126 126),Z1021,Z1021⟩,Z1636,Z2594⟩,⟨⟨Z485,Z3866,Z485,Z485⟩,Z1184,(R u101 Z1892 101),(R u120 Z2795 120)⟩,⟨⟨Z702,Z3962,Z702,Z702⟩,Z1339,(R Z2169 u108 108),(R u60 (R u57 Z3000 57) 60)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3390,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z904,Z4066,Z904,Z904⟩,(R Z1552 u126 126),Z2435⟩,⟨⟨Z334,Z3663,Z334,Z334⟩,Z1067,Z1658,Z2644⟩,⟨⟨(R Z540 u76 76),(R Z3896 u76 76),(R Z540 u76 76),(R Z540 u76 76)⟩,Z1222,(R u101 Z1937 101),Z2858⟩,⟨⟨(R u71 Z739 71),Z3982,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1390,(R u60 (R u44 Z2235 44) 60),(R (R (R u60 (R (R Z3074 u28 28) u58 58) 60) u64 64) u188 188)⟩⟩,⟨⟨⟨Z88,Z3455,Z88,Z88⟩,⟨Z938,Z4089,Z938,Z938⟩,Z1580,Z2485⟩,⟨⟨(R u71 Z369 71),Z3733,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1109,(R u100 Z1752 100),(R u120 Z2686 120)⟩,⟨⟨(R Z625 u5 5),Z3922,(R Z625 u5 5),(R Z625 u5 5)⟩,(R u57 Z1253 57),(R (R Z2034 u36 36) u56 56),(R u120 Z2908 120)⟩,⟨⟨Z774,Z4001,Z774,Z774⟩,Z1469,(R u101 Z2310 101),(R Z3183 u58 58)⟩⟩,⟨⟨⟨Z247,Z3528,Z247,Z247⟩,⟨Z977,Z4121,Z977,Z977⟩,Z1600,Z2554⟩,⟨⟨Z446,Z3783,Z446,Z446⟩,(R u7 Z1145 7),(R u100 Z1857 100),(R u101 Z2746 101)⟩,⟨⟨Z673,(R Z3943 u76 76),Z673,Z673⟩,(R (R Z1311 u28 28) u58 58),(R u121 Z2102 121),(R u121 Z2934 121)⟩,⟨⟨(R u1 Z814 1),Z4023,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1501,Z2348,Z3260⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3333,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z882,Z4049,Z882,Z882⟩,Z1527,Z2409⟩,⟨⟨(R u7 Z316 7),Z3596,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1028,(R Z4151 u126 126),Z1028,Z1028⟩,Z1642,Z2616⟩,⟨⟨(R Z490 u76 76),Z3875,(R Z490 u76 76),(R Z490 u76 76)⟩,Z1196,(R u101 Z1899 101),Z2824⟩,⟨⟨(R u7 Z707 7),Z3967,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1358,Z2185,(R u57 Z3010 57)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3425,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z908,Z4071,Z908,Z908⟩,Z1556,(R Z2459 u64 64)⟩,⟨⟨(R u7 Z340 7),Z3670,(R u7 Z340 7),(R u7 Z340 7)⟩,(R Z1075 u69 69),(R u37 (R u1 Z1677 1) 37),(R u60 Z2649 60)⟩,⟨⟨(R u44 Z550 44),Z3900,(R u44 Z550 44),(R u44 Z550 44)⟩,(R u120 Z1226 120),(R u101 Z1941 101),(R u120 Z2889 120)⟩,⟨⟨(R u71 Z746 71),Z3986,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1421,(R u44 (R Z2245 u36 36) 44),(R u57 Z3111 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3500,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z947,Z4093,Z947,Z947⟩,Z1584,(R u57 Z2490 57)⟩,⟨⟨(R u1 Z389 1),Z3753,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1123,Z1756,(R u37 Z2703 37)⟩,⟨⟨Z631,Z3926,Z631,Z631⟩,(R u121 Z1270 121),Z2052,(R u57 Z2919 57)⟩,⟨⟨Z780,Z4007,Z780,Z780⟩,Z1475,(R u101 Z2317 101),(R Z3233 u64 64)⟩⟩,⟨⟨⟨Z284,Z3545,Z284,Z284⟩,⟨(R Z996 u28 28),(R Z4129 u126 126),(R Z996 u28 28),(R Z996 u28 28)⟩,Z1606,(R Z2565 u58 58)⟩,⟨⟨Z454,Z3793,Z454,Z454⟩,(R u71 Z1161 71),(R (R u100 Z1869 100) u108 108),Z2762⟩,⟨⟨Z677,(R Z3947 u76 76),Z677,Z677⟩,Z1317,(R u44 Z2128 44),(R u121 Z2938 121)⟩,⟨⟨(R u65 Z845 65),Z4027,(R u65 Z845 65),(R u65 Z845 65)⟩,Z1505,Z2359,(R u120 Z3298 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3339,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z892,Z4055,Z892,Z892⟩,Z1532,Z2415⟩,⟨⟨(R u71 Z321 71),Z3616,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1050,Z4157,Z1050,Z1050⟩,Z1646,Z2632⟩,⟨⟨Z503,Z3879,Z503,Z503⟩,Z1210,(R u37 Z1910 37),(R u120 Z2834 120)⟩,⟨⟨(R u7 Z716 7),Z3972,(R u7 Z716 7),(R u7 Z716 7)⟩,(R Z1364 u28 28),(R Z2219 u108 108),(R u57 Z3015 57)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3439,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z913,(R Z4077 u126 126),Z913,Z913⟩,Z1560,Z2469⟩,⟨⟨Z360,Z3701,Z360,Z360⟩,Z1086,(R u101 (R u65 Z1703 65) 101),(R (R Z2670 u36 36) u56 56)⟩,⟨⟨(R u44 Z564 44),Z3908,(R u44 Z564 44),(R u44 Z564 44)⟩,Z1235,(R u37 (R u7 Z1973 7) 37),(R u120 Z2896 120)⟩,⟨⟨Z754,Z3991,Z754,Z754⟩,(R (R Z1443 u76 76) u124 124),(R u37 Z2285 37),(R u121 Z3143 121)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3508,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z954,Z4102,Z954,Z954⟩,Z1589,(R u121 Z2523 121)⟩,⟨⟨(R u65 Z418 65),Z3759,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1127,Z1765,(R u101 Z2729 101)⟩,⟨⟨Z644,Z3930,Z644,Z644⟩,(R u121 Z1277 121),(R u120 (R u100 Z2056 100) 120),(R u57 Z2925 57)⟩,⟨⟨Z798,Z4011,Z798,Z798⟩,Z1490,Z2335,Z3237⟩⟩,⟨⟨⟨Z289,Z3566,Z289,Z289⟩,⟨Z1004,Z4133,Z1004,Z1004⟩,(R (R Z1628 u28 28) u64 64),Z2577⟩,⟨⟨Z459,Z3823,Z459,Z459⟩,(R u71 Z1169 71),(R u37 Z1876 37),Z2773⟩,⟨⟨Z683,(R Z3952 u76 76),Z683,Z683⟩,Z1326,Z2148,(R u121 Z2942 121)⟩,⟨⟨(R u65 Z853 65),Z4033,(R u65 Z853 65),(R u65 Z853 65)⟩,Z1509,Z2370,(R (R Z3313 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3384,Z35,Z35⟩,⟨Z899,Z4059,Z899,Z899⟩,Z1540,Z2427⟩,⟨⟨(R u71 Z330 71),Z3632,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1056,Z1654,Z2640⟩,⟨⟨Z531,Z3883,Z531,Z531⟩,(R u120 Z1217 120),(R u101 Z1933 101),(R u120 Z2841 120)⟩,⟨⟨(R u7 Z723 7),(R Z3978 u126 126),(R u7 Z723 7),(R u7 Z723 7)⟩,Z1375,(R u60 (R u44 Z2226 44) 60),(R u121 Z3039 121)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3446,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z922,Z4085,Z922,Z922⟩,Z1565,Z2476⟩,⟨⟨(R u71 Z365 71),Z3712,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1102,(R Z1734 u36 36),(R u120 (R u100 Z2679 100) 120)⟩,⟨⟨Z605,Z3914,Z605,Z605⟩,(R u57 Z1245 57),(R u101 (R u71 Z1999 71) 101),(R u120 Z2903 120)⟩,⟨⟨Z768,(R Z3997 u126 126),Z768,Z768⟩,Z1447,(R u37 Z2296 37),(R Z3155 u126 126)⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3519,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z966,Z4117,Z966,Z966⟩,Z1594,Z2537⟩,⟨⟨(R u65 Z431 65),Z3775,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u7 Z1135 7),(R u100 Z1845 100),(R u101 Z2738 101)⟩,⟨⟨Z656,(R Z3939 u76 76),Z656,Z656⟩,Z1288,Z2086,(R u121 Z2930 121)⟩,⟨⟨(R Z805 u76 76),Z4017,(R Z805 u76 76),(R Z805 u76 76)⟩,Z1497,Z2343,Z3256⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3572,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1017,Z4139,Z1017,Z1017⟩,(R (R Z1632 u28 28) u64 64),Z2590⟩,⟨⟨Z473,Z3833,Z473,Z473⟩,(R u71 Z1175 71),(R u37 (R Z1888 u5 5) 37),(R u120 Z2783 120)⟩,⟨⟨Z689,(R (R Z3958 u76 76) u126 126),Z689,Z689⟩,Z1335,(R Z2165 u108 108),(R u121 Z2980 121)⟩,⟨⟨Z866,Z4039,Z866,Z866⟩,Z1513,(R Z2379 u126 126),Z3320⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
