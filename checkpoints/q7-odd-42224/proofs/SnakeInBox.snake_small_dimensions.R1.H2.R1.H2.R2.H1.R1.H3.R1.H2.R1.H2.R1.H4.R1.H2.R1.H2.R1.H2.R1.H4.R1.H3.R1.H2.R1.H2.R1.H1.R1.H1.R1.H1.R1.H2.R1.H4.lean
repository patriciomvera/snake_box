import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2478241 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 12214460470) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1368103) (lf 909391) (lf 8389615675)) (node (lf 1302673) (lf 8707709976289488437388) (lf 14698569883) (lf 3227943)) (node (lf 30238247673875) (lf 846776247694688404) (lf 15772442787) (lf 3424627)) (node (lf 12819112095) (lf 2621472) (lf 7315497005) (lf 13892780056))) (node (node (node (lf 11074084997) (lf 138550948364346) (lf 11074084997) (lf 11074084997)) (lf 8486285992611741450374) (lf 1728595) (lf 141304224653533)) (node (lf 14026940553) (lf 1450033) (lf 123709890978005) (lf 3424565)) (node (lf 88520954912905) (lf 9076653869361651826838) (lf 13208364209916567371814) (lf 3539325)) (node (lf 87046200935750735069642768) (lf 117111478853765) (lf 131407344681134) (lf 116558702215196))) (node (node (node (lf 1630343) (lf 13422420040) (lf 1630343) (lf 1630343)) (lf 8560081976655523119240) (lf 117112082825364) (lf 17249042656)) (node (lf 29138736029715) (lf 1466419) (lf 8265136760400524181660) (lf 3506497)) (node (lf 102815008776339) (lf 1414197357163462698) (lf 8121032777) (lf 12080021511)) (node (lf 11208532131) (lf 8560226109437932765320) (lf 811059) (lf 126455112319016))) (node (node (node (lf 7379382255801213173892) (lf 16913129596) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1053937981860438178) (lf 991257) (lf 3211535)) (node (lf 117108525670547) (lf 12550824083) (lf 141302345474257) (lf 3514795)) (node (lf 121508719763613) (lf 139100906021021) (lf 7449976939) (lf 15435874311)) (node (lf 99517145063587) (lf 1053962173398220994) (lf 16577781943) (lf 100067638165556)))) (node (node (node (node (lf 1597573) (lf 126456051843126) (lf 1597573) (lf 1597573)) (lf 56628540153895) (lf 1958095) (lf 16980599019)) (node (lf 1433735) (lf 3154468903) (lf 68725987057755) (lf 3424553)) (node (lf 3691241495) (lf 170427993702422) (lf 15906709669) (lf 3408249)) (node (lf 12819095703) (lf 581699) (lf 16980484301) (lf 136349643374616))) (node (node (node (lf 13221601413) (lf 1597519) (lf 13221601413) (lf 13221601413)) (lf 57727112241189) (lf 14698586323) (lf 1153060609606910172)) (node (lf 7674638256168252833928) (lf 3288703017) (lf 121510733455517) (lf 3408183)) (node (lf 828750302635278484) (lf 136901614297269) (lf 9076870068535266394310) (lf 3441023)) (node (lf 88521223381137) (lf 14295801989) (lf 7449944145) (lf 138548935098396))) (node (node (node (lf 40134926016521) (lf 126457259802696) (lf 40134926016521) (lf 40134926016521)) (lf 1400875) (lf 6376022039) (lf 3227907)) (node (lf 29139004497941) (lf 3557187603) (lf 778331) (lf 3244363)) (node (lf 18143888236565) (lf 105015911211163) (lf 16712016103) (lf 12482723847)) (node (lf 15235113123) (lf 876621) (lf 2023651) (lf 100067101294636))) (node (node (node (lf 42333143965709) (lf 138552693194836) (lf 42333143965709) (lf 42333143965709)) (lf 11068262641749675245580) (lf 5704851481) (lf 3326223)) (node (lf 117108525703317) (lf 169328347856916) (lf 1013431976714698912) (lf 3359079)) (node (lf 8117414155484147122316) (lf 139100905906333) (lf 16040960235) (lf 16912449543)) (node (lf 12148056227) (lf 14027432133) (lf 141303956299961) (lf 109963242962996)))) (node (node (node (node (lf 1597587) (lf 13087752250) (lf 1597587) (lf 1597587)) (lf 96218610196643) (lf 53331750395921) (lf 16846119099)) (node (lf 927837191354318982) (lf 12819243183) (lf 68725987057749) (lf 3244331)) (node (lf 711652314142883974) (lf 105015777091751) (lf 129757943185572) (lf 3539321)) (node (lf 2214846489) (lf 1630403) (lf 1135037413930401964) (lf 98966515908636))) (node (node (node (lf 1105927) (lf 15033172035) (lf 1105927) (lf 1105927)) (lf 10920940892388331913224) (lf 51132995624981) (lf 1153060608667254972)) (node (lf 1812127763) (lf 3288670225) (lf 123709890928797) (lf 3359035)) (node (lf 1269787) (lf 101716973658265) (lf 9076870068535266164902) (lf 10200743943)) (node (lf 725166411895472272) (lf 8486430125394151096454) (lf 1657385143260479536) (lf 102265856147496))) (node (node (node (lf 92919001325701) (lf 14228774996) (lf 92919001325701) (lf 92919001325701)) (lf 102816082665643) (lf 696393) (lf 3350935)) (node (lf 46731190509573) (lf 12282405043) (lf 1843297) (lf 3391829)) (node (lf 51129505521685) (lf 9224227824150620029082) (lf 136904835915945) (lf 13422878792)) (node (lf 29139809902627) (lf 1679555) (lf 2056403) (lf 109962706092076))) (node (node (node (lf 95118293049477) (lf 136354877866086) (lf 95118293049477) (lf 95118293049477)) (lf 103915728511147) (lf 8120770585) (lf 3244315)) (node (lf 99516339626117) (lf 101716973740181) (lf 7181492323) (lf 3285391)) (node (lf 2214846487) (lf 1135011022429847708) (lf 16040943787) (lf 94568200896536)) (node (lf 99517145063557) (lf 15906480325) (lf 1153058410315186360) (lf 123157382692916)))) (node (node (node (node (lf 4630814725) (lf 116560715481146) (lf 4630814725) (lf 4630814725)) (lf 127005875314855) (lf 123709085556937) (lf 208915598884972)) (node (lf 9731940489) (lf 16040452267) (lf 51132995575837) (lf 3391789)) (node (lf 1677893641) (lf 7010591510958326464662) (lf 1892455) (lf 3391869)) (node (lf 6509830173) (lf 46734143692805) (lf 909359) (lf 13087506460))) (node (node (node (lf 581639) (lf 16643981379) (lf 581639) (lf 581639)) (lf 101716168319113) (lf 117112149942421) (lf 25636585566)) (node (lf 10403111059) (lf 97318390276241) (lf 139103053717709) (lf 3375425)) (node (lf 10404369013426501148690) (lf 833265998702641304) (lf 7047274537) (lf 11274616839)) (node (lf 2617548835) (lf 110514274869385) (lf 1007715) (lf 11274936360))) (node (node (node (lf 110511187435657) (lf 15436734566) (lf 110511187435657) (lf 110511187435657)) (lf 102816082649251) (lf 991329) (lf 3482023)) (node (lf 86321931657363) (lf 12550856883) (lf 53332555735073) (lf 3490135)) (node (lf 103914386186389) (lf 103916399665309) (lf 15638012073) (lf 14227767303)) (node (lf 29139809902597) (lf 1925327) (lf 1728691) (lf 123156845821996))) (node (node (lf 918828891648401540) (lf 6936768500368374268044) (lf 6376087579) (lf 3359007)) (node (lf 7822122132367603810436) (lf 103915996881045) (lf 1925347) (lf 3457393)) (node (lf 6375596055) (lf 105015844126878) (lf 7315742765) (lf 10201096216)) (node (lf 12148121765) (lf 1695823) (lf 2056315) (lf 102266795671606))))) (node (node (node (node (node (lf 1106053) (lf 13893025846) (lf 1106053) (lf 1106053)) (lf 30239321546787) (lf 1712335) (lf 1007723)) (node (lf 1433745) (lf 3288719403) (lf 16846119067) (lf 3260711)) (node (lf 30238650343447) (lf 846777897163456660) (lf 15906709731) (lf 3539315)) (node (lf 14966595743) (lf 21475229728) (lf 16980484331) (lf 116558433779736))) (node (node (node (lf 13221568645) (lf 13422362691) (lf 13221568645) (lf 13221568645)) (lf 8486322024707295297670) (lf 696403) (lf 141304224653501)) (node (lf 11879587985) (lf 3288719405) (lf 139103322218715) (lf 3473717)) (node (lf 101715094446217) (lf 9076653868811560468630) (lf 13208337187768711561254) (lf 3359103)) (node (lf 88521357631641) (lf 13490495621) (lf 131407076245678) (lf 123155772080156))) (node (node (node (lf 1122313) (lf 13893173320) (lf 1122313) (lf 1122313)) (lf 8560118005452542083208) (lf 990909030104334484) (lf 17249009888)) (node (lf 29139004465171) (lf 3691421747) (lf 9298154428528259072156) (lf 3522881)) (node (lf 120409073868947) (lf 1414197357163462682) (lf 8121032745) (lf 12080701492)) (node (lf 11476967587) (lf 1044945627757707400) (lf 679987) (lf 136350717116456))) (node (node (node (lf 7379454313395251101828) (lf 123159530176596) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1053944579064430763) (lf 6510256201) (lf 3244303)) (node (lf 117110136283283) (lf 6863008549520194945170) (lf 141302345474209) (lf 3539297)) (node (lf 6936696433977169445004) (lf 103915996946589) (lf 7315742763) (lf 15436144742)) (node (lf 11342749859) (lf 6241787981) (lf 2039929) (lf 102266661453876)))) (node (node (node (node (lf 1204359) (lf 136351656640566) (lf 1204359) (lf 1204359)) (lf 56628540203047) (lf 1712209) (lf 16980599003)) (node (lf 1433759) (lf 7449468971) (lf 68725718605909) (lf 3457321)) (node (lf 87421443301523) (lf 1396146124410372118) (lf 15637979301) (lf 3424633)) (node (lf 14966841503) (lf 680003) (lf 16980484269) (lf 138548666662936))) (node (node (node (lf 11074183301) (lf 1695939) (lf 11074183301) (lf 11074183301)) (lf 57727649128487) (lf 14295916691) (lf 1153060609606910140)) (node (lf 1204243) (lf 26941055115281) (lf 139103053766813) (lf 3424567)) (node (lf 828746454143238280) (lf 101717107875993) (lf 9076870068535266394278) (lf 3473791)) (node (lf 123705863938201) (lf 7822338331541218279556) (lf 7449944113) (lf 94569274638376))) (node (node (node (lf 40134926082057) (lf 136352864600136) (lf 40134926082057) (lf 40134926082057)) (lf 10994520702001000833058) (lf 6375923735) (lf 3252619)) (node (lf 29138736029701) (lf 3959873587) (lf 778271) (lf 3260747)) (node (lf 51129505521691) (lf 138001528610971) (lf 15638257865) (lf 12483354682)) (node (lf 8338730055520019054755) (lf 876635) (lf 2023635) (lf 102266124582956))) (node (node (node (lf 24740957888517) (lf 126458870415456) (lf 24740957888517) (lf 24740957888517)) (lf 11068532859376786292772) (lf 8120868889) (lf 3457297)) (node (lf 99516071190661) (lf 1387137825643986964) (lf 1153045214564941984) (lf 3424615)) (node (lf 8117414157133615890572) (lf 851282596235411612) (lf 16846266603) (lf 16912539772)) (node (lf 99517413531813) (lf 14832771277) (lf 136905775456441) (lf 12080242740)))) (node (node (node (node (lf 1597603) (lf 109963645616186) (lf 1597603) (lf 1597603)) (lf 100616656707747) (lf 6510223433) (lf 1135045110511911098)) (node (lf 2214731785) (lf 16040468655) (lf 53332555702301) (lf 3309867)) (node (lf 819742003734659206) (lf 105015777091735) (lf 127558517031076) (lf 3187075)) (node (lf 6509830175) (lf 1728707) (lf 1957999) (lf 100066027552796))) (node (node (node (lf 73735) (lf 15033983072) (lf 73735) (lf 73735)) (lf 101716168335525) (lf 6241820693) (lf 8255299679)) (node (lf 10134659219) (lf 401449) (lf 139103322218701) (lf 3391803)) (node (lf 32437539397651) (lf 136901614280873) (lf 1908841) (lf 10201653272)) (node (lf 1008894837821505680) (lf 1035941177349128326) (lf 1657385143260282928) (lf 11274838056))) (node (node (node (lf 110511187370117) (lf 15033172047) (lf 110511187370117) (lf 110511187370117)) (lf 102815948431523) (lf 991317) (lf 3391749)) (node (lf 46732801187861) (lf 12550840499) (lf 53332690051105) (lf 3424597)) (node (lf 10477894764999764770828) (lf 9224218816401005428890) (lf 128108608430249) (lf 1695751)) (node (lf 29140078338083) (lf 1794253) (lf 2056371) (lf 11543371820))) (node (node (node (lf 112710479093893) (lf 138553901154406) (lf 112710479093893) (lf 112710479093893)) (lf 130304812916909) (lf 1794139) (lf 3277083)) (node (lf 117108525670533) (lf 103916265447589) (lf 6913024035) (lf 3375473)) (node (lf 6375612447) (lf 1135011022027194524) (lf 9224444023324234498218) (lf 98966247473176)) (node (lf 12148088997) (lf 13758931085) (lf 140754200477880) (lf 126455917625396)))) (node (node (node (node (lf 78582687194285503361908741) (lf 123157785346106) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 127005875298467) (lf 123709085524113) (lf 208915598884956)) (node (lf 10805715085) (lf 12819226791) (lf 68725718556701) (lf 3457325)) (node (lf 88520954929301) (lf 9076653869361651925158) (lf 61029808365607) (lf 3416479)) (node (lf 2214797329) (lf 117111747322053) (lf 7449927727) (lf 109961632350236))) (node (node (node (lf 1122439) (lf 16644595832) (lf 1122439) (lf 1122439)) (lf 128104447385737) (lf 121510330671253) (lf 25636487262)) (node (lf 14161240211) (lf 97318457409704) (lf 121510330736797) (lf 3408193)) (node (lf 102815008792731) (lf 1116994424628641944) (lf 66527500755017) (lf 11275395112)) (node (lf 2885984291) (lf 128106595131529) (lf 1007699) (lf 13892911144))) (node (node (node (lf 110512261177481) (lf 16643981391) (lf 110512261177481) (lf 110512261177481)) (lf 129204361715875) (lf 794649) (lf 3547567)) (node (lf 99516071190675) (lf 12282388643) (lf 6510223393) (lf 3277149)) (node (lf 121506572230805) (lf 139100906021045) (lf 136904835670185) (lf 14228185172)) (node (lf 29140078338053) (lf 1794243) (lf 1126035161941164210) (lf 126455380754476))) (node (node (lf 918828892453707908) (lf 8707709976289488486564) (lf 14832853203) (lf 3178785)) (node (lf 7822230218758660702340) (lf 846777897163571364) (lf 1859747) (lf 3482023)) (node (lf 10551960966121102983190) (lf 105015575691422) (lf 68726792478765) (lf 13087473688)) (node (lf 11611185285) (lf 663631) (lf 1024123) (lf 12214362166))))) (node (node (node (node (node (lf 1204357) (lf 116560447045686) (lf 1204357) (lf 1204357)) (lf 30239724216359) (lf 1695943) (lf 1007707)) (node (lf 1695889) (lf 3288719399) (lf 9224371956933029675162) (lf 3326247)) (node (lf 3691192343) (lf 1499191) (lf 15638225093) (lf 3252619)) (node (lf 10671579287) (lf 21475229728) (lf 15906726061) (lf 123155503644696))) (node (node (node (lf 10000375941) (lf 13423370312) (lf 10000375941) (lf 10000375941)) (lf 1384489) (lf 745555) (lf 141304224522429)) (node (lf 14027071633) (lf 3288719401) (lf 123709890977949) (lf 3522869)) (node (lf 6789122479188201341064) (lf 101717107974313) (lf 13208364209916567142438) (lf 3383707)) (node (lf 123705863954589) (lf 14295867589) (lf 7449976937) (lf 126454307012636))) (node (node (node (lf 22541129293829) (lf 116561655005256) (lf 22541129293829) (lf 22541129293829)) (lf 8560118009301034123400) (lf 120960574849172) (lf 3162371)) (node (lf 46731190509587) (lf 3959857203) (lf 1826911) (lf 3547567)) (node (lf 981871590655615122) (lf 11585104749883086422042) (lf 7047028777) (lf 12214255623)) (node (lf 15235063971) (lf 1044949476249747592) (lf 1666398938913718322) (lf 138549740404776))) (node (node (node (lf 15944059559941) (lf 126458065109076) (lf 15944059559941) (lf 15944059559941)) (lf 1417261) (lf 6510256153) (lf 3260687)) (node (lf 86321931657349) (lf 1482805) (lf 141302345375905) (lf 3228003)) (node (lf 8117288054694580748428) (lf 139100905971885) (lf 7449960491) (lf 16643981319)) (node (lf 99517413499043) (lf 7315529805) (lf 25233924200) (lf 12080144436)))) (node (node (node (node (lf 1335431) (lf 138550679928886) (lf 1335431) (lf 1335431)) (lf 88859811084653856798556166) (lf 5436448841) (lf 16980598971)) (node (lf 1695903) (lf 7449468967) (lf 51133398294557) (lf 3522857)) (node (lf 100615582834835) (lf 170427993604118) (lf 15906414757) (lf 3449251)) (node (lf 1318945) (lf 811075) (lf 15906480301) (lf 92369446043676))) (node (node (node (lf 13221666949) (lf 14227767363) (lf 13221666949) (lf 13221666949)) (lf 10920940892388331929636) (lf 981901281160872082) (lf 1153060609606779068)) (node (lf 1543675923) (lf 3288703017) (lf 123709890928845) (lf 3473719)) (node (lf 828750302635278472) (lf 136901614297257) (lf 8781695141208057757862) (lf 3506559)) (node (lf 123705863938193) (lf 6912811079) (lf 7315726385) (lf 98967321215016))) (node (node (node (lf 84122371432581) (lf 138551887888456) (lf 84122371432581) (lf 84122371432581)) (lf 10994736874783114616866) (lf 1540282755110715414) (lf 3285391)) (node (lf 46732801155093) (lf 3691405347) (lf 123710025195679) (lf 3293515)) (node (lf 51129237069845) (lf 138001260044443) (lf 15638257833) (lf 1105987)) (node (lf 1351717) (lf 12175328519692063703106) (lf 2023603) (lf 11543273516))) (node (node (node (lf 42334217805837) (lf 136354475212896) (lf 42334217805837) (lf 42334217805837)) (lf 11068532859376786292748) (lf 6510157849) (lf 3178773)) (node (lf 117108257235077) (lf 1387137825643986964) (lf 1153045214564843680) (lf 3457383)) (node (lf 1302559) (lf 1135011022429913260) (lf 15906726059) (lf 85772107743256)) (node (lf 95119098552453) (lf 15906513101) (lf 141303956185273) (lf 13893009460)))) (node (node (node (node (lf 873787397950718084) (lf 12482895930) (lf 873787397950718084) (lf 873787397950718084)) (lf 127004935774371) (lf 5436416017) (lf 2072701)) (node (lf 3288604689) (lf 11745452199) (lf 68725987057693) (lf 3326251)) (node (lf 1253401) (lf 135802505339063) (lf 129757540286628) (lf 3219847)) (node (lf 2214830105) (lf 1859779) (lf 909419) (lf 102265050841116))) (node (node (node (lf 188423) (lf 15435874371) (lf 188423) (lf 188423)) (lf 92919941079177) (lf 12544200348022960848916) (lf 210014909087838)) (node (lf 10403094675) (lf 401425) (lf 123709890863261) (lf 3522875)) (node (lf 50031738724379) (lf 136901614280857) (lf 8121032807) (lf 10469212167)) (node (lf 1008894837821472912) (lf 1646665) (lf 1657385142991847472) (lf 13087604776))) (node (node (node (lf 110512261111941) (lf 15034081376) (lf 110512261111941) (lf 110512261111941)) (lf 129204227498147) (lf 696345) (lf 3416479)) (node (lf 46732801122309) (lf 12148170915) (lf 6510338081) (lf 3539285)) (node (lf 10478164982626875817996) (lf 9224227823600260169882) (lf 16712016073) (lf 1105999)) (node (lf 29140078370853) (lf 1925325) (lf 1859795) (lf 13892943916))) (node (node (node (lf 112711552966797) (lf 138555109113976) (lf 112711552966797) (lf 112711552966797)) (lf 130304812884133) (lf 6376104027) (lf 3326235)) (node (lf 117110136348821) (lf 103916265447573) (lf 13060772241828601151522) (lf 3408241)) (node (lf 2080595991) (lf 105015911309487) (lf 1941613) (lf 100065759117336)) (node (lf 11342749829) (lf 15906611405) (lf 136905708339384) (lf 136351522422836)))) (node (node (node (node (lf 9463472261) (lf 126456320278586) (lf 9463472261) (lf 9463472261)) (lf 127005875364007) (lf 941365585509941392) (lf 208915598770268)) (node (lf 10805715081) (lf 16040452263) (lf 68725718491165) (lf 3375413)) (node (lf 84122774184073) (lf 9076653869361651925142) (lf 56631493189671) (lf 3441021)) (node (lf 6509830169) (lf 13758963909) (lf 131407411994799) (lf 10469629980))) (node (node (node (lf 1237127) (lf 16912449603) (lf 1237127) (lf 1237127)) (lf 6789194545579406164104) (lf 120960574963908) (lf 141304224751841)) (node (lf 7748434236364146507923) (lf 97318457409680) (lf 139103053717661) (lf 3440961)) (node (lf 102814874558611) (lf 1116994424494424216) (lf 66527500754985) (lf 11543085063)) (node (lf 2886000675) (lf 1044949476249747652) (lf 1007667) (lf 116559507521576))) (node (node (node (lf 110512261243017) (lf 16644694136) (lf 110512261243017) (lf 110512261243017)) (lf 129205167055019) (lf 991305) (lf 3383707)) (node (lf 117108257235091) (lf 12282388627) (lf 12986944728738600452128) (lf 3318163)) (node (lf 103914654638229) (lf 103916399599773) (lf 1117020816129196200) (lf 15033171975)) (node (lf 10773096719422698307588) (lf 1925315) (lf 16712130791) (lf 136350985551916))) (node (node (lf 9961593105864873607174) (lf 8707709976289488486540) (lf 14832853147) (lf 3178789)) (node (lf 7822230220957683957892) (lf 846777897163571348) (lf 15772475619) (lf 3539313)) (node (lf 10805829787) (lf 21475229728) (lf 8389501005) (lf 109961363914776)) (node (lf 12148056197) (lf 647239) (lf 8389615723) (lf 13087719478))))) (node (node (node (node (node (lf 1335429) (lf 123157516910646) (lf 1335429) (lf 1335429)) (lf 56628003282983) (lf 1827023) (lf 1007675)) (node (lf 1302663) (lf 7449485359) (lf 1810525) (lf 3375401)) (node (lf 3691175955) (lf 170427993702438) (lf 15906709701) (lf 3375481)) (node (lf 12819095707) (lf 21475229728) (lf 139104127639725) (lf 126454038577176))) (node (node (node (lf 11074117765) (lf 1695811) (lf 11074117765) (lf 11074117765)) (lf 26940786663461) (lf 679955) (lf 139104127525053)) (node (lf 14027202705) (lf 401455) (lf 139103053766869) (lf 3359031)) (node (lf 720660063086346376) (lf 101717107974297) (lf 131407277777063) (lf 3408255)) (node (lf 123705863954585) (lf 117111747289221) (lf 7449976881) (lf 136349911810076))) (node (node (node (lf 40134925950981) (lf 123158724870216) (lf 40134925950981) (lf 40134925950981)) (lf 8560118009301034107016) (lf 778263) (lf 3195139)) (node (lf 46732801122323) (lf 3557187619) (lf 794719) (lf 3195211)) (node (lf 1286173) (lf 105016045559979) (lf 66527500509225) (lf 12214919222)) (node (lf 11476983971) (lf 1044949476249731208) (lf 2056439) (lf 98967589650476))) (node (node (node (lf 24740957921293) (lf 136353669906516) (lf 24740957921293) (lf 24740957921293)) (lf 59926672416805) (lf 8120868937) (lf 3293455)) (node (lf 99516339658901) (lf 169328347856932) (lf 1153045214564942032) (lf 3309923)) (node (lf 8117414157133615939732) (lf 139100905971869) (lf 109412288176133265261609002) (lf 16644104312)) (node (lf 11611185315) (lf 7315628109) (lf 141303956300009) (lf 13087703092)))) (node (node (node (node (lf 1335443) (lf 12482797626) (lf 1335443) (lf 1335443)) (lf 88859811120685952352403462) (lf 6510223437) (lf 16846250171)) (node (lf 1695919) (lf 11879702695) (lf 68725718605853) (lf 3195179)) (node (lf 100615985504407) (lf 101717107957927) (lf 129757943185604) (lf 3473785)) (node (lf 2214846493) (lf 1614019) (lf 139104127393965) (lf 94568469331996))) (node (node (node (lf 13221798021) (lf 14228676692) (lf 13221798021) (lf 13221798021)) (lf 10920940892388331929608) (lf 1744981) (lf 1139548160517701820)) (node (lf 1812111379) (lf 401453) (lf 139103322218709) (lf 3522871)) (node (lf 828750302635262088) (lf 136901614297241) (lf 9076843046387410583718) (lf 3539327)) (node (lf 123705863905425) (lf 927851487757353094) (lf 1657385143260479568) (lf 100066832859176))) (node (node (node (lf 92918464454789) (lf 14227767375) (lf 92918464454789) (lf 92918464454789)) (lf 10994736881380318601250) (lf 794709) (lf 3293443)) (node (lf 29139004465157) (lf 3691405331) (lf 122610177917086) (lf 3342667)) (node (lf 18143888187405) (lf 9224227824150620029098) (lf 136904835915977) (lf 1597575)) (node (lf 24741763391523) (lf 1695949) (lf 2056419) (lf 13087637548))) (node (node (node (lf 95118293082253) (lf 138553498501216) (lf 95118293082253) (lf 95118293082253)) (lf 11068532859376786243596) (lf 8120967193) (lf 3195163)) (node (lf 117110136316053) (lf 169328347742228) (lf 1153045214430625952) (lf 3359083)) (node (lf 2214846491) (lf 1135011022429913244) (lf 16846282987) (lf 92369177608216)) (node (lf 11611218085) (lf 14832738501) (lf 140754200477928) (lf 116560312827956)))) (node (node (node (node (lf 2483200005) (lf 13893058618) (lf 2483200005) (lf 2483200005)) (lf 100617059377319) (lf 6510223377) (lf 1711436586065690716)) (node (lf 82209907429036952849055752) (lf 12819226795) (lf 68725718556749) (lf 3375405)) (node (lf 2214797333) (lf 105015642742935) (lf 129757942939812) (lf 3375485)) (node (lf 2214830097) (lf 1613893) (lf 909415) (lf 10469531676))) (node (node (node (lf 319495) (lf 15436636262) (lf 319495) (lf 319495)) (lf 101716168335497) (lf 121510330785989) (lf 25636585582)) (node (lf 12013707411) (lf 97318524526761) (lf 139103322218653) (lf 3350935)) (node (lf 10404368998033204142098) (lf 136901614182553) (lf 7047274569) (lf 10470088732)) (node (lf 1335331) (lf 5436416069) (lf 1657384043480219696) (lf 109962437656616))) (node (node (node (lf 92919001391241) (lf 15435874383) (lf 92919001391241) (lf 92919001391241)) (lf 129205167038635) (lf 794697) (lf 3449251)) (node (lf 83418980732527781374738436) (lf 12148170899) (lf 6510321697) (lf 3424599)) (node (lf 10478164982626875768844) (lf 103916399665325) (lf 16712016041) (lf 1695879)) (node (lf 24741763391493) (lf 1794255) (lf 1859763) (lf 116559775957036))) (node (node (lf 918820095555379332) (lf 130303739076749) (lf 6241869851) (lf 3391773)) (node (lf 117110136283269) (lf 101716973625493) (lf 1892579) (lf 3441009)) (node (lf 6375596059) (lf 105015911309471) (lf 8389501035) (lf 102264782405656)) (node (lf 99517413499013) (lf 15906480269) (lf 140754200363192) (lf 138550545711156)))) (node (node (node (node (lf 10000343173) (lf 136351925076026) (lf 10000343173) (lf 10000343173)) (lf 6715398561535624495238) (lf 1008921229322190992) (lf 141304224768237)) (node (lf 11879456905) (lf 16040583343) (lf 105180088500219139439820828) (lf 3391797)) (node (lf 101715631349911) (lf 9076626847213796245654) (lf 13208364209916567371846) (lf 3473789)) (node (lf 6509830161) (lf 14295834821) (lf 131407344877774) (lf 13892812828))) (node (node (node (lf 1368199) (lf 16913031292) (lf 1368199) (lf 1368199)) (lf 8560118009301034123428) (lf 120960574963860) (lf 17249042680)) (node (lf 1220629) (lf 97318323159184) (lf 139103053652125) (lf 3473729)) (node (lf 120409073885339) (lf 1531963) (lf 57731273269289) (lf 11543830572)) (node (lf 6644097059) (lf 936859236700815496) (lf 811091) (lf 123156577386536))) (node (node (node (lf 6198790635083801870468) (lf 16912449615) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 129205167022243) (lf 598041) (lf 3162383)) (node (lf 99516339626131) (lf 12550824099) (lf 141302345490641) (lf 3490145)) (node (lf 121506840682645) (lf 139100906021037) (lf 1925227) (lf 15033491552)) (node (lf 95119098552483) (lf 1925339) (lf 16712130743) (lf 138550008840236))) (node (node (lf 1187975) (lf 8707709974640019669132) (lf 14967070931) (lf 3211559)) (node (lf 1237015) (lf 828761849185206420) (lf 15504007331) (lf 3359091)) (node (lf 10805829783) (lf 2621488) (lf 8389500973) (lf 10201194520)) (node (lf 6641602578041397330052) (lf 778319) (lf 8389615707) (lf 109963377180726))))))
set_option maxRecDepth 524288 in
private def p2478241 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb0c4ea4a29898e206a345c06f02c50bae175868b0459258e18e831b021e258a350c5fb0d41289e29a85411091289651285470a761f02512c7b70a7a2122511c5430bc9288627b8528937b01544de4a1f8d420ba24d0c74b01211a8635089a10c3528762b882609437094c0e54a19827a059a50bc5fb0c71285603781a902d5191638986450001284e10c805d04891c2e385870d0ded27062e883930c5a18ac23d89c094230ccc1814121813a007c09080608d9f1b3c1e64a0f866617d2506c2d306ae0c02505c6410be5235619488d4941315d43174a0785860c2a502c4bd087d280e2588444925f0c7c18e829b125d280622089ff8bb20c024fec2ff0bb211024fdc55b00ba0f0a279c4f109e6224a1bec2cb06fa27e645189f493ef0b0c173492d8aea1452345c92d0d1527d608283088cc3198403e49f3866e17ca4f8c0f505f927be2e884ef07d210f24f6c6bd0d5627524f5c54f0bdd196632c868a8d131c3434449e983f20c0244ec231070a227434449e78d920f324f2c1ef0a21278e2e389e18aaa17ba4efc0bf02d52776109831a93b70e9428a46cb8db619361e6864d0d9522562e784f9112a18a24ecc3a30a2526ce27b854d1365275e4da81f50486144428983f100460eaa45cc1a711712756104830693a7153411f49d18c32273e455837e939b0d1c1b849cb88720eaa483c5bd120d272616188a4938f176c1aa8429030a05124e2c8f50c31222644482e69377129c4dd49c3819a0bba4e0c3f50ada0f8223ec0b508fa05124dfc557137b07d4121466d8146024206bc00101ae1914389866c937710a422149b989ee0e7c2a585129253179449485410f3526d60fa83a90a2524a62f289b50a661e6439b846108a61db43d085430f1a13dc1cf892903ea144a4dbc429087926d629a87a49367078c28847238e461c9434e49b191421c5a4d7c4f90a1d26b6076844093570e6c21e49a981460a4c04849a78b2e131c31d49a5858a0b9a4d1c3b30aa60eba4d0c70d0e39267e2b485a1053e0a641a748838b2e14e4441499d8c0e0d024cdc5bd0c7126662e385f48da71c3436949978b7a186a4cac9830122264e09d837706a1260e128898293230e7c287498f8b2e16ba4c6c5cf0c5d262e09e890e931313ec28846c78d8e0f324c3c575130b17ec30c498386ea0d3a4c0c1f305fd25fe10081ca92fb190c316497b84a60d4a328c6510d9d25e6263863892bb0d441a9818112b925de1b0862c92eb085c1ba831892e70cdc4b8c55b0bed25be074812692db175421f496b81be0bf24b4c41909dd24a62ac892892cf236c38b4965848a07041234963842e02424b0c0e90255257e2ef85f492bb0a5c048495b83c6090a49fc041127d256644485e492af13dc28749378bca222449b495586ca254e0f2830092a307e44a7c58b0a2125360f2869e8cef1c6c33b494b87e20fbc31449498432090a4a3c1eb0d3f0d9417d465585de195434f4929873e24a40f18015128b03744a1c42b0881250624d86010c3524fe2fa893d8bba0eca49dc5c706a11a6e137869b0c3124e61cf8512926f0b0c1754935802a0e3c1c883c286431734190493384260b6c18c4931852224be0c08090925b1964351492b880610141e2469b8e3e1bec34d4929873e2444289492783c20bea492c2d505f524462ea84fb1222110232bc6570e161792459c3850d871b0c45985e48cdf1c5433746998e361a62491c2d701b60bf2490c58b0c55247e44386ba8d1f1c54347491d8baa144a417c82f0029246e19b83310fe9246631e85f6922f14d42f24915873e143c2ea843c92271d6c42880909223037400a490f885602f2408c8110e960052486c0ef0255195632a86bb06f9242e19a83310f8524262ac833103e6090a341c6f10d05241e471837e920b0ca42ef85f2920717742a485ee92030ccc47fc5570bed1a9e03e83cd0cc21c54363465d8d4e197447ec6b9070123ee258843e91f312f431648f7895e10fa47ac8ab070d2296452837e8dbf1b8436f48f38a161102478c3350be923be159837e91db06541c048cb8a66232a37ac7190de923ae35f88e98cb21be446548e791b61bca472c2d701c60bf2471c6eb0c6d22fe1c286eb917e1c8a357c70d0dd5196e32d86ae91c306641c048df8aae144246ec1310685236e392872291b30acc1c248d78dd61c3439448d585a20c72469c60d0bb52346386870a919f13dc466c54d0a55232e2cb85b0919306541c348c7897a18ba462c7290d571c3435546d78e521c3436b48c38852176a460c187090922fe39286b88d4b196c35246ff8b8a186c37f87250e2d22f606e842b087d22ee24d861a917306bc04848b78dfe1712334c07d0ca219a245ac1d505cd22ce32d87109163223c38e48af858a0ba2456c38111571aec38cc71b0e3122a619785f2914f0ca42f846e98e4a1ba2452c30711471ae4450c7250d4d227e1c0870b113b1c3435e489b800201f432387150cc1192e00086498c96192244cc2c305d1225e32d86c28da31c6c3684895894612cc1f0489380020f3432487050d9122462578628911f195c350488d8c321794445c7190e361c22444c709110f1c6c34f488586ba0d2413e41a5835a069404843dd87ba0052441c2090a421704183488188b21174423487f88b2218a43ec39f087921ee22c880690f31f7443bc2af06fd) (q (ReplayFast.packedGroup 6 0xe3445b4ac78c0e166431b498d931a1452560c7bb15812b160668ac3820a20aa341c5930a55040e30382cb07021ae445086b111b62874183899d06862a3c31c86370202040c14681bd08f204dc10686830ce52b06004801300221b6255fc6eb07012af6234884c9577165c31a4ab9873a152c2874ab791ce16c255ac46910952ace30485830c5d2ac6124826c955f0acc53f41d78012075a556ca6311692aae53f886495530d9c3164aa7954e22ba1ccc00907312a9e48f8380954b1ae446d863a9547075432a4aa18b12160c537c7ed14dd2a7e18d831f031204460598110953b06740ca87a29537200c009800900221bb245fc8bf151d2a6614d8220952f1ae446d8a56952b13dc2a48510952715242fa4a91865217d2547c60714e92a361598a7f0fe52a2e375837e95130ca4543c2d105f51a7e0fc869e948f181c5238384950b14a4297829d0b412a0e1598a6313492a062ba85930b6129fe3038a7d86fe1bac53a4a7b89ee15244a74a79865217ca53bc54f0be929d62cb863694e7009c0b5473780121cda538c54f0a5529060048a40868b01f433286930ce6093409b83448557012c2a2823084df0aac033826e94b3002452c4a6f8026004400486e694db08142cc830714d7231431b4a6981e2037c3774a6794ba22ba532c2a914c7221c35d837e94c3294435d88871169297e06682e894bb221c35d88ee92630d0c17481311261296e26284ea92d70b5c4b5440f881e1a9a000c0010d2609324f5c5dd13d5296600880130d99295e303897894ab28a44cd48dd91ba059a529c7d914a30aa41bf4a4f859627d2526c8db0c6d292e10181350ca1292630382b306fe291e35c8a4591b625e239bc013002220421ccc01300221b720ebc0130e6d006e068806b0732011c0eb801a948711e43244a41802600443774a37889e1e124fcc6070c71272e4fc837e934727e447649958a9213dc49fc5130a220fc41d5493d8f721ecc44d4185830a02e4089493b8ba210fa091c241024608fa41fc83110a61d7444d430b854e15dc353423784020c2c07f8127046e04a241dc2d904a6077c10981cb0b920c7c18d810f06ea024402b82b9047902f606e810d017a04944ba8057012120de1298a37002520ce23086f8905f1164230878490570b0c3ad82e9110e1aa2414c6110909209622e84610ef91ff627c85da8fcf0b8416f83da8f9f0b1c164864a8f6b0fd41f884428e7f184439f83508217173449d40bd85c210ac085814101791e6616f83528ef71744220475b85860c223a7c2c3060d14b629685c90a611cfe0a183da8e6f004438a467d871e110a322c25104a61b140484029805201da0eec6450cfa0772392c35d13291c6e202893e802b1d7c00a46fb8ed61bea37cc7330df11bbe3b386ee8ddb1d1c37646e78e861b9a38ac75b105d1b863b186e08dbb1cdc36e46d98e761b62366c73f0d991b1e3a886c68e1b00b44e54705880a268a1f0c75707c11ade3aa86b6872301041c84703853e2902380c40512790ece20283b2875f10141d743b1880a0ec2362c7570d890f863a783e08027004c1f0400980120f82008c01107c1005641980148df720fc00a46f98ef60052377c83b00291bb63fe80148dcf1f9c00a46e1906e005236ec79900291b663da80148d9b1f3c00a46c7904a0052362c82b00291ade414801487b70f6c00a4391872200521c9c39300290f461e88014871f0e3c00a4395872a0052342c6b70d0919d635b8674879b1b741e6407d8dba01f2000c6dd00011a0638286808d671c5436346478e2a191a346c6c50d19194e386865280371c6c00d46798e361aca335c6e10db1025e37d80968ccf1bec37c46638df61bb22b3c7250acd05ee392817a8b8b1c0c2e246538e0217122b3c6ef0acd13d637384f4879b1b341e6417b8cf205ea04bc66b012d01f6333807c8c9f198c03e401b8ca6006a000c64f000129062b485a092c70cac4b149d78012275a4cac2d9132913ce1c684f2933f10244cf4911872a24424f7c4ad13dd22561ca8894927f0e4449f49cb871e272a4d1c3911345260e16c898292eb0b644ba495585aa255250ec2cb0611242602e8908841f00dc107420d806e083227ac38d09e90fae20183ea91ab177c46a49a9881226a24a6c2d5129924f61c8893c87570e3c1d540638076018a02fc03b00bd018601d8060883b100c20e441f8806107a088c03d0221044e01e8112844300fc110421f807e087a111c03f044521fe229887e885b0e4c216459f8812167a2d0c4090b41168e20485a2899f101c26743b387220eca1d7c391075d0ec61c883b088fb0a6450e4121807604820adc15b08f91b9620384030dc91996332807c943f126c50f4a3f85920b1c0ec864a8c8f191c000404f809e08f251ec6b30e361c9a498c0bf02cd1b9627488548d930f3427a86c90e0a1b9235ac6c50d691ac639286b08147028c498411f8636047c1914a3b89f6072a45bc725116d28e6129834e946f183c1a74a3584aa072a324c13700021924338469591b61c1a1a4c34904f1194612683cd0ca21a52519c8b105dd268640b89a08e270b641ae860f04ae0d3a33dc4cb09921a9a32fc07d0cbe1c4c33d4a3183de145a517c5971039287e0698a1e89db101c20184ec8de317ec30d44c3879e0f5c26146658de219921f5c3eb083d28b60e682409457) (ReplayFast.packedGroup 6 0x1cbc32d8413102625cc4b88777066604143ad87e28827177440e82eb1036104c29b82eb1036177440e89a70e56199c39686df1452171c45182af0f96263c2ba862b0c520da4243879503321372451c4650f620bac40d8b571026104c45187e3066617c440e85370b2e16d447389a691470bac40d8b571026104c23287b111461ddc19b85f1103a14dc5a58b690b692d2e23287b1066e28bc2f8c5dd0aa217c2451c2eb1036067423287b11696228c3fc8b5b865a155c2f848a385d6206c0ce8105070a228c3ad4b5788ca1ec4175881b0ab625cc3bb819d0bde2d2e2ee881d0cb30e142f5c6eb134d1196175881b056619643fc8b4b0bd6206423287e305862ce43ca8369155a1f2a5a9c4130a8a16d259cc19901a60e1c313c91f05d111962f5881905d6206c23284631025119640d855516da11922f5cb4b0cb21fe415982eb1036189c1b283690fc61e541618199070e1ae435d88a10dd2221c17385eb11062072313cb4b0cb21fe415982eb10361d2c3138b5b097a2d4c3ca836b09f206641c386bd0d122d5c2998549167220743bb820901de0cd411681cd13f92d5e287851108762d5a5adcb4b0c4e0bac40d88170c52173c2e8860b0c122dc439b8777074a2ce4287462785d6206c3138b5b08522dc43bb887d08d92dc621f80e901de0daa5a5cb4b10322dcc5ad860b094e18b2232c4650eed2d2e175844f103519662ef8b4b0cb12da656e86fc96970bac40d85df0bde2ce62aa846d88da204a454c5df1151196645487768bd707340ea8a950b161f2a175c63d05d617ac32c8819095e17dc2f78b810b96177c2ee862d11ee1fe440e80bf05ea1f8c41582c3020a0ba43bb869d066e22844ea87b08cb317ac31e8659103a17742f746a3923e297a32cc5eb05d618f42fb86590b161f2c29c82af0b2e1ec41bf890706660cdc35d87e30eee221c52f465985d615d42c587cb055e165c5a5837e8bd718f42f586591672207232cc659103218f42f58b708cb317ac175863d095e17cc2e58507087917ae29982eb0c7a17ac5b48b5b0b1615242aa85070aae189c3e5881d10261ec432c89b710311966157863d0cb21f8c5b584690eed19660ea8b7b0d46196411682ab04122de25bdc1d5116a270c5bd4b7996f21dda5c1c45f10252e0640b85d10c16182421e83f10e6d2dfe1618a6305cd2dee3bb82c316f30cbc3fc4b7196e211444094b718ab61ec42f982b30bbe1fe42cb890713d92ce62ee85f285d718f440b8b69112a2ce440c82eb0f62155c28881f303de0dac25b86290b8e17ba59cc63d102e225425786290ba2171c5b8843d0a1617ba175c63d05662de43bb8903103a14e4175881316f61f8c5b585df0ff20eb42cb890716712dee159863d1206207429c82eb10262dec2f9832f0ff22df616189ed856627b41bf4b7b8a72177c3fc859705860eb459c42eb8c7a240c40e8817112a15544f08b2b13c614442ef83350c5207343fc87e3096e0b0c104879501a60baa5bcc2250c7a205c44a8b69022a11a4409855513c22cac28885df16ef0bcc19c4b4b969616c25bac6bd06fd2dce31586310c122d4a5b8c8170c1618245ad89db0e6d2d4e40b84a716a52dbe28885c90be92db619a85f696d70cd42f94b69902e2da4305860916b61cdc259863096d318b431584a316b52d9e257863d0c592d962ef82d106520bf431285f296c729d440e4b6185660aaa5afcb4b070d2d760f381fb07b92d6e40b85830b121cda5a8c641120527f617f89fd05ae0b545a84b5989ee14ba5abc81b03fa07a4408842b08820e7c22b881296ab176421f4b5389721cda5a8c3a9071d194e329871c969f064c1c04b4d8ab6283a5a5c6670d7d2716157857f138928e616f8a3896930b8409e8350968f034c4154b4583d60b4c1ab82fa96871bac5474b4191421ba44414b3f92b20ba259ec5d9167712c4074843e967308244ea86ad8a4a198c35643ef8ef60fbc49d4b378b7a18da213c2d1064e0c7a212c425084e224a59ac25f03950b3e16d82dd071d0b3616682cf0c8d2cce1cf85130baa110237ac9850dea16c2598c1f906c62a22597c5dd0a5e14a414ec29d043d229e2ef88a6965b0d0c058867586820d0c2b181370cea1b3a595c5550bed2ca62aa8a90964f0bf418182d705aa07e4592c1fd0d992c663d280f116312c8e3c980f10dd92a462ef8a9096430d8c06f8300963f0ca416882fe91930acc4644b1d918a27d258dc8c5151d2c663d280df0dc12c5e2628a1682df05bc1c04b1581e2037c38a416f82de0d0a589c5e109fe086c2954b1185ae1be2587c5610d4d2c363d183630fb12c2e2ca86368d971b2c24f4b0982ea0d0a583c4970afa185a160c2c105960c040fc87c8960b13dc2a5851096072acc30585891581073e0e7820304592c060cd864e95ff13ec28a4afd846206e41174ae995d214aa57dc20f045d2be62f1863e95ef2184009800900221bea361c6c314a12bd60ce838083af21440eb4af3872e1452578c58f0b0e29ba577c7cf13cd2bb63888aeb912e23ba574c201039a08b2573c2c506852b962a18ae385662b862f28adf8e222b7644b837e95b7037c07886f895b32b2416587fa95af0fec20085b495ab0e4c1ca85da95a7191c33f42a5854a0dfa568c58b0c5d2b3e158819b07092b3606688ae959705cc31c463588020ffc31a4ac98716))) (q (ReplayFast.packedGroup 6 0x2e6c1bf411796e22edc5dc88150bea172c08b48158d0e155c3d84117822e1fe414388191772041417588210bf60a8434387b1101e205441587e316e6228446d830d0c6e08045d7823f03d60abc3e54b73850e0bac41086b90e2e0e0430d8195090e2dcc3ca4bb9822e1fe434387b1050e0bac410880f102a0ccc41587e2962f236c58b482b858617ec08289f510561aa435580c90e321ca44c2861b142e18dc23a83e70ac21b2a5dbc45b050d0c2e15a857d06152e9e102820311352e8e1748ba70c351a1e343881916e311541434acf960e2b3c31b8a170b2a166433d468796e2204c34382eb174620825cdcb9b0d752ea621588fa97371c645cd48838e5e1cac32d866311052dc6159837f022e1fe414386bd0d122d840e68b70956f2adc31b4b4189161a9a343c6870a9220724ffc36301ea27fc47d4687822e1fe41048533050e0acc2aa8813009608bc5a08686971716f430c453f94ea165c55b42878a7e204c2aa8b8b022e1fe414389ed0f612e2e40e84f7022e1fe417588210bf60a1c3d887770bba23c43f18a6b0e5e18dc2c9852b04021d3c15988a1175129ae16188970d4a196c5db837e945f14bc29482010b2629ac3a7474981d21112143c777022e1fe417588210e92203c40a85fb145e1f8c14382c30d721aec45088db110e1c6417382e90c362ef430c4a2f8a7e204c3bb82eb104217ec2ad88f10b9217745df8b8b103914fe3bb853f0f622ee419b82eb104217ec5e089850e2e236c5174bc1850e0cdc17588210aae17d42e48bbf8aea15fc3e581eb0a212ef61f380170bf61d3c3ad8a170c6e06e405684750ac2224a143c7e3066e045c3fc82eb10421d24407881506fe0e042ab818d012a0a8416185fb177a186c4c283e7177e1a7417382e9039a02fc11f82370d561ca450b8637159611d41438b0e977f0f9c2fd88a111b61d3c50b863715960a3423a8b0e977b0b0c38b872111421a943a782e70402073411f4bbb8aae17d25dcc7770a7e1ec435c88db066e0bac41085fb145f18dc5d785f50bba28ba5d7c551145d2eb62e584408bdb17fc30d453f8eee14fc19a87e3175a17a42f682b3175d2ede183822705cd2ed62fd82c317660c1c11382e70d3a223c46d871d17612ece2fd86a90d561c643948bb18c36134c50b4baf86fe045c3fc82c30d761afc443866705ce2ebc0e681170ff208041048229103a13dc540ca95150214aa5d7c6b91142045c3a787f8975b045c3fc853f0eee0cd43f1890316fa207229fc53f103a2a4e2ee8a928a7f045c3fc83ad0a7e082417588210bf62eae2cb811893db27b42cb82b3120d2ea635c837e974f02fc243843e81970bbc17380cb0f9d2d6e2ef8b5a974b19840ec81d10592191a5d1cb9b139f0acc4e74ba1873e26e42228b9f839a2e7605f82ee973717ec30d8985090e15d448a4b978aee2e5a5ccc2a706161a9c5cbc5fd0c312e562cc85950d4d2e4e46d8a169723007c0158242971f155c0f7823e971b17ec5c5c98517131c5c5c3c8db14e914c62a88530970b0a7c1bc4b83840214925c0c55b0be92d8e1748a3f05dd136e26d87ca91af1c644c2489d8b2e081c08cca7511ae149208bc1170bbe17d42aa88130232114440c4119822e177c2fa82eb104204643bb889d0afe1f2c5b184db085603744794b638bbe045c2fa855716c61ec25bdc0ef03f227f244ec53305d620842ab85490f622074159874a8233177c08b85f50aaa2e0a08bc2eb10420cbc3bb83290fc60cb43d88749101e20542fd8b790c36121c5bd82b314c602fc0668119022e206444e84450a8a0e7c4094a6394c60bba5bdc32d0f6207345b1c2b316c60dfa5bcc7170e42236c44b86a5159e0a945bd81d916f20ba43e7864f15960e025bdc2ef16f3045c1c04b75890e186a5b9c0f5087d2d8e35d87190d72236c17588210bf626142ba8a9516c52dc615982eb10420dfc35c86bb11421ba438c8883130a20742ba8a9496db12543784811915a26123a5c5970de9136e0f381fb1021104e31785cf0a210bae17584db0825189e3138af489b7115c40d446d8c76239c5a9441388da0bac40d874b0826136c29c881d09ee204c23685ed05d6206c5b8858b0a1e0e7c2278818945329d42dc851e89b711b4175881b09b60acc3a5c7b1066e2db226dc74b16e60ecc1758a29082611b42f485ed05d6206c22d877711e20cbc3f187f916ea1aac3a7820109ee14ac2c984db0c752dce20982eb145211b42f485ed10362dcc19b8335065e1ec43f187f905662de435e8729070a269c31d844f033220742c988190f2a14a407484bd12d92de635586af0e9e220c1008b5910392dce5b6881a96e31f2c1578b710ff2116c3bb8337066a1ec43f182c315592dc61978b6d88b61dda232ca9508ca143a5b4c36705f92a2e545863a96af180c30286a696970acc54548a381ce0bf2236c2eb08da228c2fa49ad89fa176a4c7c0ed0882008c0954971894e10fa451c5331036115c409854f0ab620743d882b31145105e1d089ac881f105c20748a38b2e269c26dc72f0e56225c333838509b616d2236c81b0e96177c2ee87010ff220744d3872f0e56196c33188830f62116c3bb844f08ae2064409839f13f5119601783aa8827104c2f984650f620cdc3bb82eb103611b420984650f62156c2f7441388ca1ec4175881b0bbe17743fc881d134e) (q (ReplayFast.packedGroup 6 0x12f431081c916b60dea0e4c60d05be003c1a781c917d506d6306836118a6215462487ed07ae023c046808507b20f3c0038c5515360dec1618a390faa01e415788a5066e1e040da89df0c4d315619684571702210a629c63d096e18b2628c29f0b45313e627858301f5313e1b0860d189b12fc2c4862e988f115c3e840fb906e0d843068c4905be001c0078013027e12ac1a9809b038e09640e48c4711860cdc07d4c4b9892218441b87f70fbe0abc27d81e30aae144428983f10b222914100821313922032624c359188922964528c4783c6155c5f048df83c6237a5f9c4ff03be177410a8551092214ac1908333065a16743ef87f7101a0abc16f8b7f039a072c52282590b4116762ee84ff05be18342ed83610c1a0b7c4cf859c8f3306245f980908b3b13fc16f85d10c5e11ec25f801304be1e642b9859d069e04ec1bd4c458666249a621c5e50e1616c2620c59702fb1794438411f82fa0a3c08f4c3f923e226261ec0e7060530e62a783c6914b080445248e38bf6238c4774a718bba29c25afcb5f0b6125ee228884c906f0d74006800712f6094c41b8c38985b150c4ac4837801a001c4bd835d00ea30b441b41df842a077a444c5e5058622224acc9590bc92bb657685fc8e07153c381852a9877236c61843bf878e0efc2a783b29873079c614827e986f23bc35c8c3591b617ec53a429185661eb204fc18701460a44048809f024e04bc189818493b7079c2c689da98670acc3df42ab8ee61fa415587ac986317ec4bc4c298b0a30a2617c2c313e930b6129800d000e25ec1ae82df00ea01bc00985010f32183c0c3872506f6274414f82770ae5196615986589857236c4d34c298b1a004a613c7bf08ae1eda612ca750fe5308e4bc880698430e840798440983f03240ca86548be30ccc2f84c1d8c560fd4316409b82ce05a404d80789837221c38c899705d1306616982fc982f033c3e7497b86ba04fc30887e712f52f5e2ac83aa841f19fc1074ba78d1a08c23ccc60f0f312e4e308813f06a1286606d83590356286257acaf517261ae24e6c3290bbe0be407780eb01ce036c1688be3139a0d5c309821b09fe0a5e0c4831b03960a5c1bc461395aa0f741ed8612939b273438a84510d8d273610d84ff063627340e54b3581ce2f5a32fc1d903a2192a0d0c65f0341286e4cd89d483bf0b7c27f81df14351a0e1008682905304fc41443d58bba0f5205ec00b017920ee006883a8287002c0a14a458a022cd2248c405081214b215fc4910bf6186c522871685770aec04182be97330ad45cc4b9588022e52207c3fb081d275e01b8ba68cf70ffc33d40bd865602f2212c38b084920ee195883a927b1ce449e483785be20da497cbe3125d26f64de89d6973715345cd4b118ab22c420a1c6110285013e15c804e982b0cb419040558ab201525e1c337178514c62ee8530966b0b7c59a4b2185ae2c8255cc4f7157129de2ee8a76962b03d458a4adb81ce2b6a52cc7d514b11cde40b8736948321745204b718c1e2dc2014c3f300511c1602087048e03010438043b380820eca1d8c0410761207e08b881e9827071c1104c118a720acc1164c0f81fe06340944c0d8b9224fa4dfc051137e091c1478222981703ac0f882fe931f263c0bf8112981304a404e8062980f17242aa8938980b095c1a94c038142017a600c5cd06660bfa5ffc39f0881197632e874e936318044d84b3b8102015c089812c8e7f172c59d426188ae1fa20a1c14305c2003c00283df0e7e09841a94bfd8b9214425fdc2dd0ddd2fe610c85e11605013e0f6804e941328242d849bd8ab226f25fbc5590a1d2d661cf89af8ab226ba581c54d16b111963188b030c590f5627b8529150a0f542b48464875f01041d74bf5976e01841214bf385b2085c1ba831a97e3001c00f8b91005a091c289828f09ee088a5f7c4ff042a14aa5f6c35d027a05a20c4c31f03120c6a5f5c42d0bb52fa62158be70bb20bfa5f3c1e103e20e4a5eec9b507522f7427c84bb095200225f2c719090e18725f1c03d007e0c7a5f0c23f176e0af25efc23f004209124eec2db13b92f764da80f30baa110a1e0c42b0166110a02ac05507460f025edc57f13092f662cd863687db0fb420f4b1183e624e2508ca1105fa07840f88b10924f0b544934bd381e22f4a5ebc35905f92f5630682d306b60d425e9c1f114212f4615787d6979f0abc3ed4bcd887e10f4071838e84c30a5c130456d8ada09825e5c96504452f262bf87c8978f0d8c1814a37946e115422d8862946f28dc3c14bc5855e1dc25e1c55b00ba091a5e0c19f068206ec141889a93630b2c4ea89b10c352efe16d821b063d2ef6094801f02592ee616d8390976f08fc04f8242975f034c0648782973713dc0fa81e3072214ba1ccc79f07312dce16c85dd09ee15242978a850a52086c30785690ae2176c54a850f06aa02ec0178392864317742a885f486330c8418c466d90ba160c2c48a4082fb05f43364b718c1a184457b49d1852e0a6c0e5492583d22492171c01305c5259e3e481d50f5d0b8e008800907c20b8c56a45ed891e17b24acc88b130925264ac82ee902b0cac4a4417f825e05fc09546878d02193a061c0c305d108d611a83c08bfb14f42f2457b92ce18da175c5fb13a10a1e2fe857b0c31045e17588210d0e1ec408b828708aa117c40c88130ab6) (ReplayFast.packedGroup 6 0xf641e7859117c20724111408590ba189c1fc881710ba189c2f28711112e057c24481f307ae0dfc15082af0faa009403bc57512b100961ab815f0eae023404283cf050209ec0128645164201da0afc15f0f750fe602a88030bca1c2438c8711112e1c1c35888270ea60fe430082cb02de2234474861a87af01544018489104e1d4c1fc83d7102e180416584ed10ba189c2f2888d0e0e1c44384857d0d8b1ac444b871906860dfc0b7861b08ee2e62313c405081214cc29a8a2110b113b60af87bb03e6155c19982ff0bae0b5416b8627137a1b12261c20111bd0f5e2fd848905a6057c3dd89df03e61f5417f857f06662174131c6191116179a02ac26302be1eec244832500aa14cc1eb88590a6a17d442e43d782be1eec10c849080ab057c3dd8489064a0f641eb83cf00aa1cdc5a287d50afe17ec261885909a62a2a261c15f0f76122419283d907ae0f3c02a8737168a05843ea426387b20f5c1e780550e6e057c3dd8489064a177c2f08b4510ba21643ea853502c3165c08dc2af09d9015624482d102be1eec192833f03e60bfc02a85df10ba046c230878080ab1854244833f09861e04168815f0f760c940f982ff080a100c131821302c21b1402a80f7108609c6228885082c31224071816084c7130c168815f0f760c940f982ff05f6023c1ec831f016609c41b180f104c628ec36242718f020b440af87bb064a07cc17f82fb080a100c1b8827100aa03dc421846910a109c6168815f0f760c940f982ff05f6021436280f909f6072c588827100c208f2261c2d102be1eec19281f305fe0bec07580e701b60dc4362821309f6072c18f8271023b047411e411b82be1eec1928615011e023407580e701b603bc26186c50426046c1bc83188237046c22c86e49517223442e48e986860dfc23b830a89131fb42fd815f0f76122455f8a7510b223a4401865d04022a2a474c15f16f21eea244c4890fd9134e0af87bb04321544248448991d2200c2fd815f0f76134c24486f10e2e236c53a885916f30864545c54d0921134e2fd815f0f76101420489850e2e236c53a885904321244298853312b22172244c487031a209c3a983f90afa1b940c9819f09a612241858b95151523a60c685fb11d22de430d84870dc92de62fd87170e42228446d88970d4a1d3c31b837f13ee226414682b5189523a62fd861509a206745d986410f021d3c10088e910ba2de4383870911b61c645d848e982be1eec4b988e88bcf057c3dd85e50a6615042f388429897005c413875307f20e043ad874f015a05c460bc1b911352de62f285330a6a312a0afc2b302be21744e7cadf144524ae1b1821e91d715f424e861c8cb3305c177421f81ce31220afc21f139e1e0422d815e83631834317415f8362273c3c0815f10aa18f443085fb02be215431e88610566121c32c8147104e0fe4201840709d206341c386b90d76236c38c8b97130a0f9c2f488591576132422a86ca8363273c1128405010a100c0d8885508ae23ac4958842836306c43f689cf0f02057c413875307f218f443085fb16f2186a4e7c32f0bbe057c4e788610c7a17d44758854939f185432c815f0806101c32081ab09d2121c4e786f091d71554474c457108519662f488590cb230dc430471f890e1bc232ccc5902be0f3c1eb83d9073218f442a81b5833219620d8c15f07ae0f641e782b3036a17a442c81b110c20d9c31e835b0732215440b8199117d06c62f488590a7206d415981b10eae0f5c1ec83cf18ba0d641ab83990faa15fc47588c90f02318c428849b0c3a23a438f4c6381de0cd447889fd11e631860f481fd18bf10ac1c94c5d902e17a45578858836b06c4112808f0bd2087c19482d11512249417e81fd0369087e10f8802836b08840da4c5b81d60c0a156c5970a720ab4276c57f0de906c62ef8c5d1005057e62f880318ba316c3f6815f10aa116c5b5878082bf057c62d87ed011a02145b581b109d9317e62d89050fd9057e62d87ed120a057c42a8c5b0fda200c22d8781066a17cc62ec5dd13da21620afcc5b0fda057c19a87810806101c27384b102c31154428415f98b61fb4201840709da17cc27385cd02be058417e492b877a24ac1d1805e98b7178c62c82b30b2e2ab43ea88e310c20f3c53f881f16e2316a556c9071559316e1af8920821716040854c598bd22162107c6470b32083a2f4c5490bd1087e112830513da21642a4821e947f28fc4e14c5785a20c9c17f4c55875a210a627c10d063d312e248885898930b4419382fc97e712dc1b0863097d70d6c17e49df83f228324e8c2a106fd00960f680250501237e1658306914b12bc273421f880a023c20485dd0a52124427f821e9053017449545e7880a100c495805d0f0211ac2f34627880a023c20485d705a20b5429482228bd3101420485dd1441179e428839f0779071e19282fa836b0c7c05986c482170aa40ea826a81f7312c306836118a62fcc07d85df02160234047885910aa0dec4d38a390e5e1f540c5c89710ed042e07d85df0b96172416f810b03c607244e885890b060dec009818b095620a2085c83706c2183416f810b069e04fc0e181c704be09640098c1d0bd2179c5f040fb8c1a0d8462982df036a18bc25e84bf0c4e03ec280825f0ae631441a7462790aa113c42841c989f6237a0dac361189e023404783d7036a)))) (q (q (ReplayFast.packedGroup 6 0x18345ef429585b20d3c18d8295182532be12b8572995b28540484cab89960dfc1c082b1034132a62fd8aba991b0a94646409381260682643c607058a0e041528c86994f29443df4ca5897a1834651c36112f92d1601d8b448d17002c09e868b0121056e0ad897c9943162c57f4c9f8956059a624c5e10432109c08682d1064e062418d8be318920bfc1ad81e103e20de41ca8669853e2332143c5ed050e3274367818f032e19a264ec2a9070d326e1ab8c9986fe0e0415481990f1d325e19382d117c60d6c3068c4901b603ac56a4c95864e0b4459a4c93858a181c1c088af192305241a14c8f815a035a4e8c32b043201742a989d1048932361c08c8b831e065c3274c898cbe1962643c16f06fe321604a81a099070d7c56846598cb20b9a640ca570f2931fe528878e98fb295c4104bbf8bc22efa039c07302d531b61bb860d0122013404c8c6d15a9291e1b2835b0fba207c1548a4691eb17ec30d82a911e931ee06d80eb0ddd31e6148838298ef292408b4c6f98de294261dcc3b0d712dd62fd8c3107021c9c0c6871916ea05aa63ac2e7111e1c745ed4c73903e31c654b88e098df1ae435d88db110e266c45a4c6d827a058a635ca49103d262e16c810d13152a8e1548aa298d3075453289a4844718242c38222965b07840f886ee96132c245964c67895212ec5374c65864a086416884ff03c20a5a4d6c60913592ec627f8bb098bb038c07b8ad4912b175c10c8a8b1129064e0578192985700240098c2a98b303940d48126925f161428a4861865608644978b0310c20c7a62ac83b0dde086c18d4c4b875207ec28a494f83de253a617c58d0b0a2902615c0110df130a6153837e97f702bc06b42e38b0e0b8a5efc35f0c552f7607280d90ddd28ee1958767063e0c6451d883a9783277418d86ef0bb22e441d08440977312f43a44bb3895a29024dbc5150b1a161452084a1136d2ec610d852e92b7084c4ad41b3810606ca5bcc44f08ae211202cc0591621064e0c98bc0968b01640484b11835204ba55fc2b316a525fe333897e925f0144195821906320c7c4978b9101460492545c54d137928ee0288bbd0256028c015823c876315442ad83b09443052c1a14a0f8c12182c42c49ef890e125421f80e90f4d270638c86f092ff1afc4774963818e197a4afc00b00061b824aec5830a2924be2eb82190a5e2f7c43048e98aea15fc28881ef0fb922e62a684f7136a22542ed48a58972217244ac21910c22c0a445c1cd13490d461b0835090c30b745dc485d80220024009801490b30ea41d2885587c20044009838e90a3004400980090dc10e9e25d83a690870e84222483b85b62fea41bc36915a120a62a584f7132219b4413c429094e21f240bc03d007e0c62401c4f703de144a3f6c3110a5d1f564f78ac08f77121c222479f88be21223ccc97f045d10de2ea84370a2916762ea85750a210096012859c8f0300943cc411f804a047a3abc0251851027e012809e8ea7009441b42e3804a0b8a39bc02517b9002601280088023009400840bd804a02f2392c0251075004e01280128147009405146e5804a258a350c025125d191601289c08c4f009444a45e9804a22e22f3c02512b914c601287248123009404841a5804a0692276c4f70a210e9e07983a70889134e25e808504ae1e3a027c04f0ddd130e5cd89d28923007c2224489887a00b421f4409894e12e452044078142029c12244058d420b9a201c6090c1629021ecc03f0a5d0f5e0ea87da87ab15241ea4271901a201425e879284c70e7c22241c995a21f5a0afc8670f4e12f443a4085897a129c25c839880ab0b6418f4025804a2174042802510ba07240af884300aa17920afc02508ba2172012c02510c2100c20383d710aa18f40af88a510a1057e13883d710aa098c3c0815f065a0ccc4018ac50fd909c61eb885504e2009448c886084e3098c3c0815f0ab611a44214263804a218431e8403080e098c2738843095e09c21ebc15f07ae21642ee855108b60f643c043f98aa217741ecc3370be90f5e22b884304c61e040ce8abf134d0a06196895e84c7057c2ad88288393057c20284090e0e22840e4885d0502205c1eb885909a614c4100880302be1d3c3f6833304c50f5e0e4885d0e0e22840af83d7065a0ccc19b88030fda30bc3c043d787ae2154615870687af009443081c910ba165c38388db0c6e16e448c81c910ba165c38386e902be14cc2ad8c550a3d0f3e31e85f28503072442e870711b622840af840508122a3c42c84d30a62130c4014263804a21841ad82d302be08d60f982fa843f0d9c10f42238c8618aa02ac53500aa21620e4c085004a2184388889703921e7c25e8381031a088c3c0819d0dc9088e3888897010a009443081c90f3e12f443b87d506d203a4012886112762b420e4c02510c20e040c6819910aa12bc372408d81a622ba042c45310a101560af854d09221014201839f046a26e2012c05510ba00943ea82af15be179a012c05510ba02343888897004a205c1fc8085011f16b41bf4025811a1c2438c8711112e057c24481f3141a27444c38024811b01542f3885c810b015442e860104c501560af848903e6015440180850b9a18542ab85e906662ff442c85fb14ea023417d872f168a09cc32d881709862e3a042c15f010a155c5078488811b17a40af8557011e) (q (ReplayFast.packedGroup 6 0x87c2ef832f05a22f8c54880ef16ca2fac17f8445087e00bc21583930382062418d83790366020c09783bb00c506d608f815b043e06d408b860712f21cbc44b81c503320e0c22782b30f79071622787a0836b0b442ef8c9706b618340078a89038a1baa0adc11f1152056c320404d85b214c40268ad482b7047c0ad85df065e17d42aa8c2682b7047c0ad81b5023e0cbc5494c4786be1f1a0dac5df065e17d42aa81b4966b0e0435c86bb11b6221c4cd82e6836b177c19785f5036a31da51cc0e9195106d62838457109206d43cd45078c1a0d84283499388ae1e6a283c4bd1772141c317415b823e056c1a5c32f0bbe282a0adc15b052b113c3de415b823e056c2ef832f0bea153c5bc415b82b6113c432415b9286056c14a844f0f420d2c39789a692872abc08b415b82b60a5622787ee82b7177c197815b017e039406c8cc91472113c3eb415b8bbe0cbc16c8be30c1a0d844c9829506ea02440d485f50a66250c02c812f02b6311c02186bd05520754529c689046128e616c860d0ea62f8c56a494386d20b6430687531326260c5f18295012206a4636812e82b72944623411f82b621b408f82d1064e21fc07782ff110207a40fe839f1286005247ac1e5002909f651187be823f056c43687bf0fe209f4437845310c6288c3df875d1062214c08a87070e221c2435888970d4a1c645d287a3190e03a440d811f14a50c4e3df875d1062214c08a87070e221ac444b86a5174a1e8c64380e9097a206c49d8ca284fb056c43687bf14461fc43df875f0eba20c442981150e0e1c4435888970d4a2e943d18c8710360b6430683611326329c3ec89830ea614c4660831304f912560748369097a0fbe49d897c82b711643e1815b05a20c9c66b80ef05fe0bf41f78875092a207c52b872f0e4e225c38c8a390fba0d8c5b687a6892b0c9c16880ef05fa0fbc43a8b3506ae1e9c3ee8199092a23d2375c1c30bb60d4c216c4810859056e0ad845910e21f0c3b2883910b61fd466c86eb0f4e2fec4148874952f2a5c1c04bfb96da2dd6390898b912e1a945d24829905232c2375c42f0fea1d9441c8115028e1bac40f8607058a295c39786a50d6a0b9c457834303a207645fd46eb81d2262c6528875098e31bc3ee875306ba1bbc0388c310dd62dd21a6c91f05dd0a1e4398287069925062c9863a8d171c442f241938e221a940c944bf94ae1f8a0c9c8af032626921a6c72116d90d2e3528897109e1d644168ba4850f1a9444b8761106a215c5d2415b822a056c42988310eba1efc4368287069a206c1a587f1064e036c07380eb01de1e8c00a88630bfa1c4438488970e3229444a087d9129a21ba1a6c15b10da0a1c3df834d0fe203bc2298862869b1d7441888530bfa1c4444b86a5174a1e8c5288cc10ea61f62143c2871966206a1a5c5fd0e0e1c4435888970d4a2e9464342878f7e14f43ae883110a60b641a587f1064e2fac43785fb0bca1c1c388870911b6225c38c8bd9192a1e8c44686f107ce0a1c3ec835705f90d2e16c875f0eba20c442985fd0e221c2444b86a50e322e943d18a510fb21d4c1ae811f10de183418985311306264c13ec1a90d1604bc0268014823f0d7416c875f130a1bc42ba8487142a14c42e3860f0c22217403a816902d60d341a5811f04f90c4e1ae82d90ebe18342988983132606a450a868b095612fc00a885d009a31641898712974b3234061cc890592030a0adc15b08b231ac3e14a3985520e0c0c681fd03d204a408686ee87df087c66d415b99aa0fbc05f80ef01d203b406e845910b620e43b287c30fea1e9c377819902b621d424a8b6d18361c8435d86a5070e0a945a78a38913f227c2f243ef99aa2e9422c8cd107de21d265dc57f0c390fbe2fd84c707de333c3d343ef8f8617ec2638767199606340d181a901220dd41f787dd193a32ec35c43ef8ece14c4389861107de2902665c12901fe334c6654cd1974a0b6422c87c319aa10bc5f58cd098ff225c63f4cdf915a2db266ec35b05f5336e3d38199148d336622c8cd7889e219a66ac44f10fe219a04ec129013a1a82654c4bd06d224ec3174ba588b21f0c635844f08b2219c19387f50f861d9441c885b195202fc07480ed01ba1e9c377819902b621d42fd8b6d0e2e1c8446d88970d4a2f645a7838714730bbc17482b11749056e3fa80bf15461f7412982d90c1a0d7c51c835306ee056a669c4c70e4e1cb438c866b0de2121c222839f13de212c21083ad089932a6227845919a621d443384c719521c9c38c86f1090e1114433839f1961334e22c844f10ce0c9c3e18cd1994a1e9c0cc88d90d721aec46d8887098e219c3fa845710960e7c22289bb088219b421b81cd05ce16f455d4ccf96da32ec38b4ccd83322362665c4c7195133260ea8a6594ca0bba26ac4d5070128a62cb86e911b628a20d9c18103660de2663c6070c6d33160f081f100290a8e1c0837f012a0a8c0d04cc181ca330265ec1251979330e00b80d69983036400a4cbf83c207c438a4cb7996e1c1a65ec1a3012132ee46d8aba8327005c16286070e0e1c44358889706860e040c9837e8cfb0e4c33e412580ae06a4092418b83161c4265cc5970c7518ce2dc86330a4132de46d8a8e990324a434a8c80996b1c5c39086b1112e321a659cc3314fd2a6616c805515320c72658c4571095304e15f887297bf) (ReplayFast.packedGroup 6 0x26e41d78a7a84e318341618319177212f41b084290c5e0fc41388a61038909c65dc860d06c212f431783f1063210a41d0858707c107165598a58830f009424a8063098e1d1c1728615085e31bc3e481c5101217740c3879304e203a418c8a39074224ec214858f05c5061e2638199030d0e8618c8a390ea6058c21483930b1e161c00441c59286131c3a381c508ae06643ff879306322ee43a9816307420e4a4bec791033231e2469c4ff11a523662aa8990830f31bc59a81870f91234e16f88d2892b1254593845917bd12565938aa5092a009422c87f515521e9c638881f15521e9c0cc8a47098e1d9441c860d11b21ae436088a10dbe25f446d8487081225e44cd84dd0abe18141848307021208142074aa9863212f42e8864315512a960318aa49673066466f49dd81060dea24ac063092a2c9c414845913ba21d224ac495164f11643e14495892a009243dc063105321ec405449580c62a9424a819914d60e0432e87110d76082444389f7045217944148870892b018c55282c314c211643d384950fb92a9622c880a94f7152427b85dd053a2a142c18a9488c72d0c4704295972a2d5c31b420b8c7618e43028b94804b009414a40538586228445b874f04162d5a012ccd9004a06640298463089e337c4344463898e06642278ccd0d721aec46d8705110e266c43284630fde22d619a8a9288c722d459a87d7030f073453d4053804a33640318805098e014a0a2c1870289014e03180530fc20cd455288090bba17d42a784630ffd2a960cc81c58566165c552838480a720043fd874513161cbc159899b167100960e28c9f19b20094029886918621cbc44b8a510fae29ac3f780e7066a0d8c5934053898e009464f805319b1323643985dd192e1fda63bc60711be231431c4c1394d61cbc50b40538c82014a2f9c9030fe506064818ca90be5014e25589031825009666c8c77098e327c2278cd903021fbc03182b3191a21942ee81810fde0d8444184f70a92014c012852b04022722012c1810fde164c0128aad0e2a058c3eb4b6981ce0cd45b44ca9866a1fca653c729184929ce08b860714d61cbc536c6371353181c1618a6111de2a0c53685950d7207440ec88a10d622b245f38a1d06860d040588000877f039c19a812880a7152427b890301ca0e8c0298957077e144c31083ed014a29ca441c3af135112ae2cb88830c7506060738c2682c718341b080d905c204f45a4835304ae09440c0816302ce01d425580108daf1b5c31d4ca385c204f46028010991b32345154c9f80c6113c402410b856629446648a61155a1aec06a82c70f9e16642ca86990d22279c127810a992f0cd45054a3b81ce0cd451d49c193821c9a04bcb37060d01160228096992b30fc1c04c8d8d561ca465c4c8983d207f43774c8783d207f43704c6d8fea1f74635c2c314c1229625388a498b3065c1c24c27866a2cba5f5c0d311310b3645686f0818b034406289d705992f9e01a803706192f7e43a8b4b969630c25e0c96b06060bf416a81fd00292efe100872f16db196c3a749a98bba15244d44b2f85a62faa588c0e714770d6460c418183020dea50dc13f193d0a76297852903820a72284c5090c552776535872f186126a627b8b2f0a5e001c0e0899490ff162c5ef481588ae1ffa1fbc16b0c5e0fdc03c42cd859a0c1a382c8a111b6286a095c1fd03d21b62031c06306560afc09541b385a20cac122412b83660b44031832b0256091607789808257018c09582450cd104ae0d982d100c60cac1a5870501de04ac17f8c0b007a07845f3838f08811c1666c866990fe21b21dcc297068e072a1a5c0db021a04aa176c32b057d06ce031832b03660afe2ef8bba848b01745bc41b380c60cac12282bf0bc20864176834b036604345c2434b86560d2c5c241b3836604b2176c2190bc21d7c195805100ae0bb4086810f002a024433489dc85db17845df831f05ba005215fc24510da018c43f83b316ca2202122c2ed00c60cac22c876710ea17ec40a85e1043228ec08782bf12f2219c39387190de22db424387a701d211144b688cd16061c141d783b9048a26a40974815876621d415f8c2710cd1a862c988cc824b03a4195812b0252049402886a10bb20b3c22042ed9622018c62c832b0bc20eac10c84590fea28ec3d3810d098e066466b8457109601742a98bc1102a09140e682a101460e0c09786b90d7602fc46d888713360bb25c2c2190bc215345cd88148cd313fc3344b1180c6316419585e10756086430a8147162228ec087844f10ce057c0748319194a25b42ec88cd170a0c6a588c2190bc20cac43f80e9097a0c644b685d9119a062418d829f0122015c5884c598766018c22c8cd7184f115c4258b6580ba28161cf8559078524d60f1823c8dd700ec095431981d228120d9c05503660c621ddc05d065615644ad83c507860e8c49a82cf021a04b405286a0875700f401f80870112205c02a83788697043406c812a82b700241d5411f934a1a7444786b10d7a321a031c0630696047a031c15b023e177c19785f50776018c431855508a2211a1ddc11f0bbe0cbc2fa855502b61fc408f832f1526211c3df82b310d6165c557881b08a2218c1dd8aad0fb10eee306835f0b162b444c184a70972168c42e81b584ae13e42b9415b823e177c19785f30c82047c0ad81b500c7))) (q (q (ReplayFast.packedGroup 6 0x30f202cc44f0046335419b832110ca101c0118cd5066e0c84227806300b21e82208c36106d2045c5e88a7e880f17ac47043b187621c6a1f4c05d0ab627ec1e283e90107107c04180a71796101a02cc33716f20ecc02e855b13f60f141f48059083d103e35c887687e7062c48b43f1839a27da1f7c331124e248c38a8cbf18b50f2e4938c7b06060bf416b8b2c877f0d9c073896b165a0c0a1d3c33111450e861988234873310041ff863a86271a944fb42798e0e1c4445088970d4a1d3c1bf89f704020a8451641a986c2286a02cc1a900b2036459d419f83ea067a113c2150a5d088e5dd85570b1606c60f78bfc833f078c376402380c6008c40387bf03621fc40cf822310da0cd413c8226850f15fc175422395ca1efa0cfc02303621fc43df8063100e0a1c0cf802303621fc407783130fb20d941f7822311490c4e01187bf10da0b8e2a186c28363067c21780230f7e018c403875d1062214c0d8886f0bf60ac66098a6b0e421cbc4c286f10c6e15841f3847513ce1b2c13eca5d018506c60d8819f00461efc031880716fa21ac40387bf18d61f642c5854909ee29ec4c883ae8363067c011886d062609f20cfc0230f7e018c4038863033e06c415887f1066a0b8c13c886a85c70cd4437820905c609941cc849b1362206c169835705fa0bec06d80eb11e90e663d18b0d01ce2f02171c86f0fb2294435c86bb11421c6446f86f11036126c51d87a285631efc4038b7d16a221aa0d8c023033e1efc031880703621fc4143c335050d06c601187bf00c6201c1618a610fb2067c2c58b7d10d6177427b8883152a2ae40e681e703f62a0c00a881b02c60b84306835f0362176c23d84c0850f2a4c113c9ed10d5067e0118668826f0b842ed40998b9617544f0839f0aaa26443108444808b0ebc29640258bb210ac09582fe8047011401187c5004a2ce43c6402580c601143d780230f8a1254012842f022a051c618872f112e1a9432d80991476045c50e838101fe06341df40998e721ecc3d682c300cb0b9c3ad874f113206e40838cc2808b008c24a802500c601140328099026e1ae446d8c31191a131c3824137833e23843c880ef066a30c409b872f022e196c50e8c0f0701067e3fb87a918e203bc19a8117026f326c60c4099901a2ce43c94065808a008c012849500c602640cf8c3b092a008c0228063004a02640cf85fb028e29441138117054a0dfc5a782b100ca04dc19a836313e21734505413785961d043f584bf098e19843978c770cde1a3c32d86b5040628741a08343020e04da032c0650f8e1f6c19a82798bba282a113c5fb14761f1c61887270e321d4c1ae874301d2027c21f8441090e12ec2548c670c2e183c12b857519460e3c038802f04fd027e3a9835d01d217642e88429085602141c983a700e2002412b8353013e221413c8575005e1eec30b419f8fee32342638a3b041231dc08b40998e8e20343f085fb066a308c397889714a22dec3e4404580c6008c022822705861254012842f022a026435c86bb1142221c5f3875b0e9e080c5158187033e2d44143409991c202643d442278e8a1fec400880d17f61e4a042c75306ba17642e8842908560e4c1a783a704ae0022022c025028e008c24a842f00c6045404282c3008a1ae435d88a1110e2f9c3ad874f0406061c0cfc2c305ce22640ec8c8e830f20f42fd8ac8808b0b0c0a38a5101321da442f8045098e045c63e860718ee0a941c0837f169e1cbc1018227033e1a9432d86b505de199403e875b06820d0c05686730d2604de09b83cb049902661bf8bb507010116022875306ba03a43b58099087e110425d84a916e2328c1c78c2108ae213204cc76b0ea60d7407485d90ba210a42158393074e01c40048257069e0d4c04f8585110902165a5880c808b29441bf8381176a1f7a011c063008a009424a80230f5a061c08b8c710f1a0c642ec8b688047131c3d787390f661ee4011878d0332238432e86b90d761b0445088db110e1b7c3ad89790c76041c08486030c0a0a344fb88990372005c325893d13ce124c20884dc80471ebc16180e9177212f404281170c0e295c39788970cb61ad41c0875b0686063407f8131024e059c0b28023013201e61b483f300f1021618c84290ba212f45dc83610c5e0fc45598ac0808b12540128063010a011408b82e3073231c43c880ef066a0d944aa830311ca07dc36e439994ae31c463f872e85c70c642ec842916d212fc397889714a21f1c5788a3880cb08242638c76808b061c3f087410fca1fac26382e312fa1e4435c86bf0d82066445088db0dbe266c4bc863b060e0c2430186050b320acc10181070212103c26e8493172a279c325806500890b8e0c3860d063212f41b0842904e32a84317418781de309a042c495004a018c0c38a7304e20b0c53082e3010a0664470865d14d61ae435d8037040a0824371872f1142221c3ad889905ce02fc0e68399087e121c263863909ba180c302810908ae103c41189b910690e661af860d0bb210a421581450c8a2b443108436810b131c15984ab0f4a17741cc88d3010a10fc24480dd0db902161cc88d30c1a021426984fd135a161c2b982e10b261b7423684170f350e661af860d0bb210a4215814509a6095c317858f073105161a7814506a50b8e1618a610f1e32640cc86b9098e1c1459a87db039a) (ReplayFast.packedGroup 6 0x17ec61b87870ec2215c41a87f30d8217d43d2853303561b64094812f021a010c21186df0fb6007408b82c511de32d454186b90c362c1c5cb81d1116e122c364401d83561d4c1ae804d0dc21844307801d00121b8e25a816a8dbf0acc5ed81d5174e1c8236cc0bf01ca03643708cc90fb61d4c53381168d8317ec4c587211175043e228810e8d430b442f1845116521b6442687b7056614e42cb8a7f022e1bd42e9857f0fa119761598a7c87732e445fa431b8c0e2adc35c86bf0d62236c33383430c7216dc09a8177082a10345ca42bd92460782147c1f30aae2eec18d8bc317fa1734380805d12120a3c1d083c504e6106c15e431b83e6155c5dd831b17e2300218dc1f30aae197214fc2d10772178410c83ab06360c7c0c4810d0d82233414f8091182a212c5968553176d0ee643883e91091043e36c85e107562a4c425810f0d420ee2087ca930bc20b4408782ff043a313c64443b99526036c64483b88db321c459488488ce329dc1e7884c821f17a4094812f021e2d121dcc0db01d6178416882fb0ce229dc63d8c55043613fc1dc46718ce2212a360c5cf09fe302c56a46a189ee178416880db18f6322410d85d7052d1a0e2ef83cf0ce72a4c43946719512273458f412b86b6175c491812a8cdf2e1c383466986ca253463d82fc880f0d8c20346658fba24ac3d3438987120e3428f465d981a2eea095c1f30255079640b86e500ae06bc09741e183ca07ac0f081f10d9907963d581f703ca1b62322c8a111b6237c34186368c870b2c30bcb0914390d162b28479068918160f489888c07180c58545eb827e2b022ebc2d319b915463ee85510f4d174e1ab81f905f515463a98a688a37225c47640df8f1a1eac3a980df01e303c436c429587320a5227ec2d1064a251a279c8ed0f4d13762ab858b1461134e0f081f10df113061b384d3098113564f6878689a70d9c6228ada89830ccc50844bf85a20ca417e44bb978a0dfa255c60d12ed12a624d82cc892f17ec34e888f11b61af438e8ace892b221c60d82e909162bba249c63706fe169c4c2419d833a2a5a227c8991009112602c8a36883f016422784550f0909ee2c3825704f50fa62ad8280878313e428843b18bc2086446743a781ce2f1a031c0170eb602b40314227873e089c4dc4261873e2804113cc61088108260768910814b154427f82268107082460840818092275a031c37f07021d3c04a8285182d0166031802300b2098404080a50fe102061308059010621bc2fd8063100e008c16183a710da0fe443582450d3a1c5c5d185cb01010e9e1d386b90e0e1c5c1bf85e50b5a26121d3c8a111b61d6c2238a16848b17ec45088db048a1d6c2248a1682ff175c17f4007800e05fa151ca3d133909e61508bc283bb228446d874f0c6e080435040cf8bf60b0c50f82450d3a1ae438b89f71132033c3788017018e122c24b81dd09e606e45b685c4848b0b0c45088db116e1d3c28d863684471a7438b889908661bc2067c381054605c456588c50eb5020e03180590046020c3f88261014b0cc412283310ebe03bc5f482d705aa0054028898e8107098402c80630046029419b83f9076221ac04188470a6e0eb451486b910ee088c3ec40a580c601644038261004621b41f4805d019e206c1d38279014a1792067c02307d2098402c886d00c6201c65287a3019e0296299805d073e0f1c29a886b1372255c0fa81e307da160c00a80a5114a03741e0812687d30164440886c819f0b0c2f288890e0e1c4445088970d4a1d6c3a7837f07020ba405681b9050a063c04a80cf107d0986031802304c20cdc1d88321083e0cdc1f4447b8c0e2a3c53f872f056a0a9c44b86a50d6a0e04174816f00f1107e02c884708a2218a1d3c5330aa6179465b886a84c30164334423b85ae036c17f41a3855e29fa0bfc557066e26fa0b2c4f912b901e606981a080d310a44b840658a9a144a02cc059004601a403280ef066201e404085cd1301020632089f280f3020403c411383e627f2040c33101de02043b38be9186227bc4e04081866203bc440841f00ba2434378803d090e2fa421f407988b221d2032c065004601a419b864111fd0196034805900c6020421781151052116441c876500ca21d2034c0590046018c0348079066e0fe41d8808304c209142e68bba80f3044c02c80ef00460cc45978063105201e402e890d025e03fc0c683810d72228446d8309143a295203cc11300b203bc0118331165e01a403c8165110231ca0b2cc810f4d04e61988244822701a4040c4590fe901e61b38643097a03a447c86310ba6174430586090f6a0e9c537406980b2008c0318069066e0fe41d88083102a0b0c03c899311c21ae446d8457134e212203cc33701d20c645dc84bd027210ac0c281130102068c0bf816702ca014403c4139866e03a418c84bd12c204a42ea85d90b9610ac01d8051031a32f42fa867d0702084411d81cb0d72092412c86b1133a045a041c33700ba156c4fd83c50736020a034c05910f6116442d88390eca131c22b884b08f6066463888e10cba1ae435d88a111b619dc443875b12f218ec08381090c0618141468b35113206e406786470c96198433889e70272124c034815488f71e9c236c39f177101961618b3918621cbc352865b00c9107e38b872111b6225c26a8a16880f246c3d387f503d6)) (q (ReplayFast.packedGroup 6 0x1dcc1fc87f287e30c843ed412b8af6261200ec2eb10e5006e00d842f083e007409587ad07e218f425a85df13c21b221f8c42f02561eb43dc87390c7a13443b788a912061ebc3e08129022e1f3c43f878d0f56034c0adcc3f10ed04ae31e812b0ede0fc408b815b13d62ca43e087af151e0b2c58e415b8c7a0fc408b890302b61f021f8c60d06b611943158c1d09460df62c18ac0825718f419a8903165604ac3e0811702b729fc15787ab06ca056a18dc2af183d006e20f801d0c7a006c4f5831b022a27844f18555165617242ef833912a218f41f8835b06ce045c255830b032a0aa41be8aaf10110fc6316862b183a128c2c18a9b0026004400489ed0dc10c6e00e841f0c7a006c4f589e10aaa2cac2ef84d5066a1c14159831b058627b41bf8a610fb61aec2c5888707e22ff21dbc1d501a62992185caaf0fb5006e20f801d0c7a006c2f383b712060c2c42445e78036107c00e850908d21fa2284c63d120611a442489ed056629fc3ff8117114e0ca430685088407162452c415b8b1607e410189210c4e1454304860b02b512ae55787a4884318f448243b788d2006a101c4b30b1e18c200dc41f003a18f400d8903040622a41db418183021ffa1dbc41f0c7a0c6c16189ed14d6298439787db10fe045c3038a6c8637107c31e84d110021d144048129022e1f3c3c980d310fe33243e44203883e18f4481877d09aa1e1c2ef854505661dfc3bc87310c7a13442cb8129022e0b6410185750b12160c2d88c2b0dfa128c4c584ab0ed9080e306854505661dfc3bc8731085e189c5f986290bb61db42438421175e262c36a86fd086a0edc2da401b883e007421785e71106135440d801b030327b4424401b883e206c20f863d056627b41bf876110ae20d43f981810d720cd42e685c711421ac446d85f716d21e9428481170c0e0b2c46f8a1d068618e4101810708f2006c34f87da80371ae446d86070c6e165435d85450636006c2c08892903718f440487e1155e0cd45b581170bee171c284c5d706b6142226ac4d50ee91f3e25b84aa8e0b1f84321c9ed0fe5179e20f801d0c7a177c4548a790ee512d656287ae87ff0ffc3e744a5858629ac2e240f18e8e0d8c169875301e212d417b8611027e12940b381ad0bcd12d63c983590f921d4c07881f705ee1bb425a8bed00ea190a372c2d30f4a1b943ed467183222c02114cafd15f5007622a87050f8a00743c586710566177447786b90d761afc45088870cce2a4c2a484f7065e20344fb874f039a08041148a808ce3107c382801d0bba1fdc19a84510ce11b6638b872111b6225c36c8a168e0b1154382481586821eee0de820c81bf1eac06f8a0c8e0b17ec00e85dd0f760ffc3dc877f05661c142998a9311e20cbc3f587cf982620023ddc5fb003a107c26887bb0e721dbc3e780190fb226142ba8a951526073419787af13ee1a7444788db0d7a18dc2d3c5a706fd1f662fd87170e42236c44b8637142e0dfc1c085990da705cc64240198bf6034c24d8a1f11760b3460d85c3058e0b24390871d032e063c35d86a50da60dfc1778435054e006449e47cf916a1eb23ddc65500391d763a9816b02ce01c409e86e68d4704f425a8166874f17741d346558566159e2fd85dd06fe1ae435d86bd11b61c643448637130a164c2ba85a5074f152427b8ae915290e5e443871905ce2e5c57740cd872e10d200ec01d019a1f1443989ed101a0ca419787f70f160c2e2cb82b306fe241c351424b947e297a066c01d0bf60e9c39c87b30f721f042cb86550f5a1d740668a750e5e1c9c44b86a50e32306c1bf8381159a2c1c24582a703220c2c15a86610d1e0abc5cc86b30e2e1c8427885670d4a092c1638a5e8f4700643e7475d8f721ecc39c85fb083e13443b7832f0f5e1b7e0678a750e5e1c9c3528719113210c430d46558f721ecc39c85fb066a1dbc53a872f0e4e225c38c84978bf62c1c1bf8c290702186c5cb82b503222d0224ac3870caa1aec0ec8494874f17ec00e83a70dbe0cbc61b876110ae20d43f98787019a125c47188ef1386165435d81d90e322c1c24a47058c6a239c56b43a78bf60cd41948c3710121e1c23d83a68dcb1d4c4af8b19141a07dc370813d096a2fb40b3807500de179c3088642896b129425a86439946183c00843a7906a215c15985fb06fe0bac35c86bb0afa15fc45086b10e321f6c30d848b074e190c08b43a78f4a1d4c58c89de81e31e4c5908b231419007600e80f10f8a21cc0f0c9ed101903c600e85fb074e1ebc39c87b30f721f0453a872f0e4e225c352865b0e322f6c45d878d01e21eb4031c9f70eb60e0444c817100c503c63d5836312d6078417d830305aa03c21d3c01d074e1b7e2fd82b3186e20243b08857106a1fcc1618a6b11de238c17587210d7616542be861b110e122c4fb82e912c6279a36cc2a519550e9e2fd82b30db20e9c3c3847b0dbe0a1c3ed46df8f4a07e41b18303124a2c621d3c2b30bf60dfc17586bb0afe1c643ed88bb03f20e9c3d246d993da14e42cb811b0f922abc08b86c185a6174a00ec5df003a1b0435086c988d21eda360c01d0bbe1b043508469109112a60ca84a88d8300742ef8c37157a1a862aa85f488f7232445588ba803b177c00e85f50aaa11443db4129858a11ea00ec5df003a17d42aa897a809b33243ef401d8d42177c1d5841f09a2) (ReplayFast.packedGroup 6 0x3c632c87a305d101ce12c825d17ba1bbc0398a40819f07340ea8b050b161f7203cc5750b61018e38387111142225c35280628037107c26885970a6a1794383871111b6225c35286370c760dfc1c085bd02e60ad4153807905d1006600c8007003501d631d8a290b7a112c18440198bf6088c22a800710b61d9407885fb0032089420f84d100ea202c1618a1f0fb2261437880cf020221c2067c00710b61d9441c841f09a2033c21883b480eb001c3c481850fba216c3b2876701e2006420f84d10656066c0f78075103e04a443882190bc2153444a818913a62edc15b809080eb1bc424385fb11761e9c3b3872506ba01d45ee837506ee32b20cdc5fb0e2e236c53a8637032321c42c983b08207153427641018a9a13dc474407585b217ec45d86f10f4e121c0d5835d0e262e4c03a8a4081e3040423580f0820303c425481850032089400388390eca216c3fa87dd0f4e07ac1b18229103e094440582cb020606440cd82a511421ac408088df037a2672152c6b90e2e125a080c2cb0bf6228435888db143a0d0c4ce8a170c6e2b1c080834484a30c945434229830a001c3ee87f501e212a400c81eb0aa228320d2c7530ece2e4c1a78b4904a2095c37781a5148201c437140f18bf60064003841f09a203c4114822384960a7c30c8223011d0a7e38b872111b6225c31b85ab06fd092e2fd85e50e0e236c31b85e50e22225c2d3888c84531d9442d87890fb206fc5ed87dc837f1e9c20387f481e317ec1128007093622ec16687170e421c740cb818f1142236c44b88d10c6a29d431b837f0b320abc2d585e502fa1d943fa87890fba193c3408093101603c440f88df0596108c10681bf0dfd03c60f5833106ae077c63d830281270cc4228829e803300643e2800715ca21d200cc0f1000e107c26880930e721ecc3dc87c3003208a423587d8845317ec4c286f1160e122c111837f07022e642d6815b1595088e35c86bd11b6234431b85a50bc9024e2fd8007083e134447788e30566197435c86bb0d7a225c20085950b32236c44387190d1223444c288bb0de22c1c51185a5091620e43b286cf079a279c111868504962b2c0498afd0452108c27a82c30b8901d603a8bdd02d5088e15985fb070e1aec38c8b970de22c1c24a848b01aa031c4f3865f072d03c600380f110ea2b943e240f1800e088c152822301e20acc4e782b3000e1fd4438837f0d761c645ed87dd03f226142ba8b051569088e003822308a61f0a143c7070e221c2446d88970e32124a111c2b3139e088a049c0330125088e0038789000e1fd442d88390bf60dfc35c86bb11421ac438c88bb17b62c1c4c286f10f4e1f7411186650916039c1b182c10c2e202a0d8c16b00e21bba078c00701e206c40038287054b11ac3e140df83f2037a143c5970bf6001c29c847b02362abc23582238fea1f7440f855113bd03c600380f10f8a1da441e885f10ea1e2c3fb89ed0a720acc2fe8597101a1c1c388870f05a20c9c46d88970cce2a3c2da85b110420f942e98b110fbe1ea464e8579031e065c1528b570d4e132455d40f18bf6001c11180f10f8609e629a827881e3165c2fd8007083e27b429c87e11016046c2f287c90e0e1c2446d8719151e22ec3fc879305a603c42e942238b2e001c11187c30f5a1dbc29a82d1064e046c2f287ab0e0e174c46d8a8f0f61088e2cb85fb000e14e408d822304f319bc2f242238fea1e243ee82d1064e174c557881e836311ac43a415b8cae1ca200dc45310e9001e003801b0aae107c0ad863d01662d6c0d882231206179a111c4df0c7a17ca0d8c63d12061e1a0c2c2af050d056e22a80070036056c3c583f910e5056e217841f0036001c0ad81850586155c26885fb143e06c454984f7066e1cc43bf87d917b626143b8857513c906c62ab84d110ae1d843c387d9066e2f6c4c28bbb0fb615d40d841858d3e119425a828f022d056e34f880907f21dd208bca930f0d03f62c58627129d001e20f8185000e006c31e8b5b0aae02cc22a863d09a210bc398877f0eea04a408b87cf10fe1db43b88baf02b502ce19b8918800f11540c2801b044a107c2688007066e0cb43c587310ef21dfc3ba85fb0dbd001e003841f0036061417285190aae0ecc268842f04f2088c3b4885f0f162134094897300ba27ec08b83c507461394096812f01661bec07d80fc84f314642ab83b3057e1dd43ff880d12e601742fd83c514ea1394397812d025e225c059837f033e09e21dac5fb14ea1c8c44c400788d2061400d8007066e0cb43c582230ee9001e36483050036155c1da81850a3210bc29b82230f160eb451486b910ee001c3ef42238bf629d446d82228d930ed428c801b0aae10bc2cb85370d921a7c00d46c9901a1dd408d87c9000f2eec0f780071819061600d841f030a115424244df8c7a2402242c557096a24621cec58d0b0a29ba0c2c41f0036114422a851907661a7c2ab842f096a1b2436a87f70ee61fa42fd89730d4201744fd8c251332172c1e2839d07461cbc39384df09c2139432d8719025a04bc5ed80ff030a02cc3e38a1d061a121437381ef022e08045228a6e8dab155c21781f3051e1e2c3be85fb0d4229d45fe87270aea235a364c4b50eea0a3c3f0469f8aae0a020bfc557066607cc5fa83b902fe26f22f3cac5101115ee2ad8918896b0cdc199877288cb))))) (q (q (q (ReplayFast.packedGroup 6 0x2fac03e409791b622842cc8205012d01f600387f50f1201f43ee8007083e00640a3835b01a901f606386b91142001c00d880b00321fd41ad804f037e27b415986bb0d3219dc062807d031e0334265810902f5033646d88a102ee05d44cd8308818b0d6c169860d032e019c06280bf0602073413782690aea09243178353090e04c40aa40c58c1a055c0a98487026218bc1a98575156101f641c876510161ae446d83991142198406286b911b61d9441c80d304ca21c440586bb0da201f42998423019a13dc1ad89570a2619b40a18c8880fb1af434481cf00f906fe1598599040a241c183407d90721d9435c88db07321aec34c833f00fa1a4c03686b911b606fc105406d87921604036824f04d906fe35c88db09920a52069c48d09320a52063c0c710ee0dfc477845300eb034c00d8019000e202c3ee8b4711321a7446d80750b5605ce223863a80eb236c3e18075011a21c206ac2d30c1a27a456880db18f6128c1298144818f0064003837f05660abc0c88453009d01d6450859700ea29d2027c7c30f120edc3fa401b84a2013c0b9801b0d721aec35888db110e06fc2298093818e001c40f87651072181c16288af134a18e41a0834301aa06ec04941bf8032001c22987a7043e1fd2046c54d0549006e0df887702e60944046832b009e107c2688019000e0dfc15082b5054e042c00d85330a6a150416081ef129e091c27b848a8037001c20f84d1009e05cc0df837f056a0a9c0858381031a21dc128808d0032006c2f287070e221ac446d86a504520af425b8369041e27442098607058a24c2209c007083e134408584671025083e1cc8761041e207215ec3990e6a083c3ca422987321f2c39e820e82170e0440f876510b6042a0dfc173011a013c128841f09a20064003837f055e06fc114872911a224a42f2821f0a6614d415e87c684530dfc15782a7073210d427e87e30e82083e303846a837f06fc3ee41738032013c20f800704a2023422981728037179438388db07321ba42cb8a75003618ec01b863282e718343d3821f035612dc1b087f5041e1f740b982af10ee02fc35d86bf02ce06a44438667027a08a443885970252241c29982e70cda073420942298656178410c83e500ae2e12094c59714110236229808c821f0dfc1c088ef056a0a9c3dc87390f62042e0d084690c0e0b1431c80cf947a05ba046c08d009e094420f84d10032001c40f87c30eca20e442d87a70c0e087c3fa88ef023e0b1435c86bb03a2076435888db110e0d0c31c80c7012705dc521408d809e094400c8007083e0b6430680cf011a150c29a854104521e3439d87c10f6e0ddc1ba81ab096e0d842f084f701222acc62685db08362b0423f84e8811b183419f87c30eca20e442d87a7043e12dc1b087f51566083c62687dd148211cc085404f84a2001c027810f02521ae435d88db110e114c40f8a8f012602343fa412988a604a2245c05d144d10d63e587c7151e0b443ed83b1086a312406d86cc82530064027837f055e043c20f84d1000e207c3b2885b0fba181c27e87f5058a034c09482e910e21a742f0821911b618dc2c988ce821f114c0278007103e1f0c159837f0d76221c046804f103e181c32e8251083e001c3fa8327021d11ee563846b8c7211a61c086d306fd101e2f0840687cb0b641f2446583ce3282228cac5105506961ae81a4852f0b6c14b41e586560792225c35d0eb910d62f08c648863178445c44078a9a21821f2cbe30f010f362ee8702879714e444e43c586ba1a8a1dfc331077d0ede19883ca876b13dc545427b86be09ea032c4f700c90d2e193834a87630cc460543a38b9a22521cbc55512290d462a68802868b13ec4ed40a58bba0292166c4af114903c62f08bb0819f013c00c841f000e033c07885e50e22225c306837f05660abc3c687ab096e0d8456840f18c1a0c1441c87650f861e9c25b821f06c21fd410780f10fb9083e3b387530a622f7450a40f185660dfc35d8887018e1af434481d519922984556822d01aa0b1c2cb820e819f001c3c48ae30edd013e0788019000e107c067804f04a10b06150832b179e284c3e842bd8fe60a9627b894e819f001c15284530f860acc29c854506fe21c442586bb110e0af406980cf05dd0af63fa835b05810a963c481b58a861dba078c01904a203c4003841f009f114c027419186b6311a027c32b0c1a06441e587f501a605cc3ee8983009e168c568858b0966128c0da8a40809f1c943b3832b05b208642f080550f020434027419186b60d7c3fa87dd01a605ce43b82af0d721aec46d888705d216f44838a75032103c600c81730c1a001c15282cd0bca1c1c388870911b6225c352868d0da20e641bf838100660acc15387b30f56322c15e829101a603c417485c315a2121c21a42bd864e0af42eb42cd85b218343e187dd05660dfc35d86bd110e1b4446882cd0fea034c17782e9039a170c4838ad10b16310424384f715e610d2166c3270cd10a960b98007055e0a941bf86bd11a21794160c327124632242eb42bf8bc221c20b9c00706b60d7c15287dd0f561f1c3e987cd0e7a05ca152c007055e0dfc35e88d10bca1f0c1db87f484a3001c2298788845318342a1878d096e0d441b08c4d156617aa063c0c704470b241744033806600dc39c82b30a8608ba0b9c54313161a2a080c66d0c5d) (q (ReplayFast.packedGroup 6 0x18dc3c382010b26177446740cd858617ec34e871713ee2e8c4c281cd0b3902663b98225019a1e2c04c833901a50266003878302ae1e1415980990972129c25e8c2b0eda160c27c8199070e1af435f86890cce23643be8abf0a8a164c2cb83a70f0d026600387830566055c3c281630f0e2a4c48188ef0d7604d444385450efa26e443e8b9f013104d635f86670d7a1a2427b85490bbe04d42c983a70a56187c2c48583061e05520b1c0070f060acc29c859712fe04d65a981350b61055e2ef80070f0618f425785ef0a921e1c557877705b2183431485030b12160c0aac8c3185504ee32089e0826b1df42ba8396819b17ec32a865d0f0d025e1ec8b72804b038407986f8804701d4011802510ce1e24193890b1016016407782b3012e21d403484af0cda24ec317835b06fe033440f409793da21c43b380ef044e212c2a282b300b2185431f80970f4e0dfc0d584b10d722c5c27540978c2a18fc2fd82b310b620e41bf86b90d761afc45086b111b6025c38c8667142e18dc2628595026a15f42bf87dd13be207c16588df0682292c1a141358c3a16dc243840b09cd009619a8783066a00943c583330ede0ca426a85dd0a9229ec27b8903008204d411383ae826b03ac17b82f10c0a24e428985890c3e1c342ed41138ad20704538410b8b2602761008a70804b0ca419a83330ede195426a402380ea042c011886701de01640128875095e22f421f85d919120bfa012c10b00ea008c43380ef0ece009408987c2804b042c03a802310ce03bc2fd809d10161d9c4fe8b7b19121f7421588bd14a2110424386b90d760e7c28588a111b61c6431b89970b262754183887104020112011c10b026a008c012805901de055409d87c4804b03bc2fd8a9302761f045c4802482772eec0f98c00804b03bc39d802516f610fc3d584871975008e0858135013a089409d802301de055440689ed0ce505561e785cb11ed04ee085813501de04ec549876313fa2dec15981fd03d21f6c1bf86e10afe1aec5f288bc82a707e417f413b821604d404e85fb13da0acc29c87470a7e2dec5e4413580ea042c04e8059026a0a3c3de4135826a2a4c432413593da2012085c09d05ca01d43c1878901a61dbc09a878b0982042c3b68777090a31c43c2413581a617ec3b783210f0e2eec0f985570b9a0bfc60383b90efa080408bc3ad0a6e2eaa085c5d7165e038c26941018f0a115c3be40d3822e146426a409d80ea0274069810110ce06cc3e1410185a2177c5f1807501a6027463182ed0f79034e04e87890bbe2eec3b7409d85a201d404e80d30202219c43a80ef05fe016425788bd1911040606982250bbe04041e78022820301d404e80d305a2177c5f18c6310d1034e04e878901a61e2a075c0f701c61be2069c4210f0a2a4422b85550ef90276069809d01cf177c15f409d81ce034c168807501d6219c077809d05fd03ae1688be31526318c43240e781a6045c3c440d587ce19d204ecc89021a02741a540d381a6016403a80e701aa177c433873f0f4d035607380d300b20b4403a80d505fe07a40fc81fd055a1e3c3668ba90fad039e069822505a201d407385cb0bbe219c07782ff088207f4644839f021a30241a540e7828e034c28c8615044a0b4403a8be301aa0bf417f81e903f207f41b88a99021a2b541c7877b0e2903562fd80ef01d6036c38a88670a720ab454887d70aaa07a427d86c1108a0a5c10083ad1755034e16880750f061e24069876d13e20d8c156877081a7177c2fd85390b2e0acc0b0877103f21b0458f877701ee038c54788bf0df21cbc393872b09f60a5c35a87190cc6080429085c11442186a068c0eb03fa0bfa01cc039006e148a067c80f0c0e2b6205dc8a111b62cdc4fa409382ca00b4180407588aa0062039c0bb0859006e004801315a9006600c807500e6034400d86b90d761ac446d888708a6001c3c487a70f860efc04987f4809f04d40d0401b800e006420f84d1003601d403980d108a6034c43b80cf009e0e041bf8c29012a042a067c36906fe0e043e987cb0e7a1f2415a82a70596181c0d080cf0451034e3ce87a70e6a24a43ca87070c0e236c23d40d1883e001c00c801b00ea01cc229880b0f121e9c0d584b706c2013c06887dd10ee1aec44382c306c2183417480bf03520402068c36101a101ce15989cf01aa01cc03a8019000e107c40f87890f4e0b2c30381ab096e23bc35c86b111b618dc069836701ce2372039c2b300ea006c20f8019000e03544e78072826b05c456585bd061101ce3c487a7035612dc1b0807318da03460b1875317ba06c2039c361096e06ac30682d31432039c068834f0c5e06a418081a500e6070c2b640d58036001c229880a81a30d8430682d301ce18bc0b5830102ce009c13b813b13ba0fda063c8a10d62236c5f3839919161a04547807d8596181c40a88de80eb114c03e801b000e202c40f87651072216c1658607018e01d435c86bb11421ac446d867711be28741a08343158e2a3c31b81bd0162159409a820d0cfe1a0434786470d66322c126806b093203440ab4075818e001c00c887906fe099403a87f506ca013a066c6b91142033450e40d3800e26a43fa40cd8c0e1ae446d84470c71031e03e881f0c0e0acc1bf86b911b618e4003801b101603164508447143901f622980c70d76221c00d80071016) (ReplayFast.packedGroup 6 0x20e4159854511de1ae435d86bd11b6221c34482e7045a08c4164899b120e0a3402380490996226a02bc3a90215013e01180810fea1e2402c84d110b61d9441c88750bf6015c40582c313ee101434e888f110e228446d86bd0e3a013c3a78637070226140cb818f0bda12741468b0e80af015c04088750166027c1cf8559033606144c287dd0aea28c202bc02301021fd4059878900b2134442d8765013e04243d38057101627dc443804e80af016425880e912da2cf40d5873f0ece0cac09281e5025e043418b805100ae1bbc1f281e3052d042604088750bf6008c3fa885b0eca20e4084880b058627dc202869d111e123c24e88a111b61af438e874f0eb6285c31b8381130a0a340bc8561021d0426059809f010221d42fd80230fea1e2442d876510720ebc5fc88710232186c24388bd0212046c40f89a5186a1a7208dc32b00b21d9c1bb83750bd2024402b812d025e0c5c05f80ed14c61bbc15089348213016445e8109065602fc0768a630dde0a8410981e3023a24ca08cc7170e42236c44b86a517b20e0432c8c8a82132d54084410f832e1a9a085c0ed088904260f285cb087d027e04088750bf6008c3fa878900b202cc21784d10ece216c3b288390f8604043d3811f0db203a4258881f130a186c22288fb07ce0e942148a41013e157c3ee86cb099231ba080c5fb13161c8439789850c3617b431b83e70ac209f44f3402f805e0e3a059c081013301d4433404f8d761aa4393837f07021d3c04a8285009d020601180990166020419b83f90aae2eec38d82810b92016448c8b6502021fcc4048873019a22840c2874f07e208040f78b8f0a220a842ba82ea820304042ab82810b2e0424406884d0a6e0eb451486b910ee0dfc3ef82a1171e0804356874e8213155c5dd85c9050217ec0848b87019904262cb85570ffe14dc1d6811b0f9207bc2888575130a1bd438b82a10dd22e0c5c741018fee1fa42cb85fb0a6e0eb451481190d7208041bf82a1055e2e3c3e340818166008c04c815500b2043c08080810f5e1f042ee89030a9213dc31e87c50bf6033451788a111b60ebc3a7810b0c6d02060aa8059034218f40cc890310ae20d4404884905660dfc2a286b90d7a2284344874f0eb6041c0848081046207340ea87db0b1622443138a0f0a2906860aa8059056606842aa839f034a21cc2ee890309ee26e44ab81cd0352128425684e115ee0f1c2c28569004207fc0e0852a8353111405f8a62834b0acc268842f034a0e5c2ba814d130a22c45d041a5890e0dfc45586f08343069443985dd0a9213dc1d781a0834b0164268842f075e05342ee854909ee06865428529053a05462b48a94829b0ffc2fd82b30ec220d4404801d18260dfc2bb857d14d6132435d89e70c9a1c8444386db0c36030c24f410182aa01642ef832f0bea1a0c54987c10ec2215c41a8101090e12c43788b750f4904063e0883510ae17ec1d5805909a210bc47188ef030a165435c86bb0fb61ac446d88870e32040450b89850c36207c264857d058a22bc1a1814d0d95043e01180990166055402c810f0c7a22a40cc81510f6e14dc1d68a290d720e0443b818d0f56162c44886090c161f520ccc4af0c7a27842e5887c82a3165c15989ed0a722abc40f887f0c1a259c44885750b12160c2d88a9b0dfa01a43528b9c821f008c04c80b302aa043c3e281e10ed6146402c85df065e17d42cb82b314fe207c16c8aad0fbe040425084ad16e2066457b410f80460264059815500b213442fd8c370e7606843d782c3048a1a7435c871713ee22641bf8381130a1bc45d181cd04ce05442ba85d5085614543d5878d021e0ea43a9838e83431ecc3dc873b0a3201642ef832f0d4217d43db85330b2e046c1d687ab02ea1ec416c8101094212b4560860f03331ff42c2842b16ba10da0bac597023617ec1628a8f14522eac39787170d6a26145cb86f106860d042be8477037a0a243284101917a0b640b1819902ea167c628857102020c720ccc8bd05b2058c0ba85d502f61614657417b8852216422280ed07260d140094175887a14142ed41638ba2183c308815790b210f20aac7ad00b205543f989030c7a0a442b387f682ab01643d6851902aa1fdc31e88a90e0905563d685fb0a321f943a08597056627b429c87e10bbe0cbc35087e9075a0f2c0aa85250a3e08042df84f10dea15f46128a290e5a1ae437987170cd60e0c2da86f1031a1054243867b117a113407f831f177a0b6c37341558b2e17ec37486af0de61ca42d885b5157615dc2be84150cf504d643b891f13ed02060238080820317542e88085138d02ce04c810100b2001c09a880502aa21a431e890310ca055c2ab80b282af27b43de4155800e01642fd81550f7a0cdc1908557177621940c28a750fae1c9c0f78719130e2ff20aac5fb000e20b4427875909a20ac209ac00700b2177c19783cf10d217ec1768a930f7a197443241018046034e03a87ee8133008c3b980990ede034c3c581010eea04d43c385dd011a240c3b8863d055e21dc3c289c90d72131c10088db1282233a09ac1350f0a001c3c18457134e1df4397839f112e137425d41358aae001c3c1863d095e17bc07e85cb0ee221f43be83ad0a6e21dc51486b88203177c1f4832d079e0402069c0990ede1dcc00387830bf6155c1408775019a228446d82450e9e))) (q (q (ReplayFast.packedGroup 6 0x1ae446d86370b262fbc3738137885604da0aac5fb14ea1cbc44b808586fe0e0415781950f8e1e441ae808481bf155c0f9833315262dbc2ba8b8d0f3d00760a48023022a007440f80df02aa1eb419c8a93151905562fd81610f5e05a43e085dd0a9213dc32286b906fe23b4157878d02aa1eaa0b4ca7514fe1cbc15788970f5623b40fc89ff0f19058632a816082ab07e44ff404b856613dc2a485dd009615140aa8b6082c32abc40482cb0566272a06fc01d103e008c08a85df01be1fa43d6829100962abc2a2837f0fe61af435f854909ee1a2433382ab02ab08bc0e682011501037e2fd802306522a44549853301be1f040aa8a751662054e397851b0f19037e1948a93152214cc2ef83ab05a2207c0a4802301be0c2c59881f902a612ac07b80e311da184c35e84fb0d120a5c1008aaf1092012c159822e81bf09940b0401d8292008c0b48115003a1eb43f083391526190a00ec01d0bba152427b80df0caa06143d540df85a607e44ef8513087210ec0b185da803b17ec00e87c10b2e18dc397889706fe0e04157819501be1eaa00ec2d30bf60acc00e865d10921f6c025854503f2277c1bf80f701c61af4370868904a613ec3cc401d856615fc156801c82d3177c0b487430f5a05e40cd854909ee0ebc3f68b72833717ec0ba41978c1e18440b184ad14dd05e62fd8a9302eb19743f9416986522a4454986c10a6605540b0c5fb0cba06143ed41558f8205843d541498292008a065c0cb0cbe03045b1414980ea117c422413580ea04ce092880482531d4c58a89de824b0acc4f6856710c9047e03a8804823b01d43de411b800e1fba08cc2c30ed604643d484b10ea60d74063842b0df603cc03889f502d622840c688fc823306540648c94818f031c21f410b88a2201a084c19501920d341c040a3813e2132042c7530e8612c4073842b010a1b9c07981ed00e2112c0b480a3069103fe2448bcc81cf12c447d80c7887a1224070838e8167116c3f8409f88be008a040c5fb1389013e2638af480931144402404780ea2192022c4a11765008e02381cd01021e24011805901661d9c022804f095e22f402486ef013e1fd40ea839f08ca1f72027c045008e0734040878901661d9c027809f8f86014e1cf855912720824599404f808a011c0e680810f12008c3fa805901661d9c0ea80ff073e1f7402b8911136d0116040878900461fd402c80b3018e12bc02b811909f604243e18045103e039c30382c51016013c046858b10e228e454787a70e5e225c35286b507020d0c0a48898809f020401180b30fea031c08487c30f120164257811900ae13ec02280e71016207c0db80470eca20e43ee887903b60abc35c8a7f11421ac446d8a1d158e013a022c08102121f0c3c480b300461fd402c80c7095e046427d884b008e073442d87651072043c16f87dd03b60abc04f880b1392080452281cb04b2168402988710a9a0112029c37f0d7222843ad86bf0cce236c2cb8537145229d431d85b50a3a16ec0bc840d082a014a04fc4af021e1f7408c82df0c1a13ec0db884b0ece216c3b2832b04260ebc0e58bf904b221c42f485970a6e0eb451486f3025216d42d88347081610342bc809f1265042604087890166008c3fa8059018e12bc08c81b7008e1d9441c81d50fba162c0878a39103e1e9c30382c511de1ae435888db133a0d0c56386370aca0934099865f0d21031e0598047039a02043c4805910ea042c08e881f018e121c25084ad0de2290438b84f911b62a3c08d40c7823a207c0858225004602043fa887501661e2402c84d110b61d9402b811909f6039c405810910e2153406688e911b626144088ac7018e1f62084c08100461fd443a811d103e212c42d88390a6e0eb40ba40e7804602043fa881f058a011c0e68789065620ec10981cb052e092408480e6823b042c04088750bf602cc02381cd0f12016408e8487094212b43788a410e2e13e446d8a75023721c42a68511185e046a08ec10b010221d42fd80230fea011c0e687890166046427d82df023a202c0c287dd03be094c43881cb177e29d208ec0810f1202cc08c810b10ea1c9408dc1850fb9046602b88bd0ddd042e040863f00461fd443a878900b2216c3b288390f8603fc47781010d721e9c46d81ab14b6285a07fc02301021fd443a80b30f12016442d87651072121c25886f116ea1e9a027c07d020e2b4a023c047004602043fa80ff10160b0c3c480b300b2013c257810b0fba02342c5810f10e228e440f8a8f0f4e181c39788970d4a1ad41c08c9105dd043e3068c828217020401187f501fe04d440540ff81021e240598059009e12bc45e8047065603fc024805d0dde15644ad40ff808e02043c480b300461fd402c804f095e22f41d7805717f220ec37788710426078c27d81cb049203fc40f82c502130a8c54740ff8102011c027878900b202cc25788bd00ae1bbc0f1884b075e2fe443883ad0a6e20ec10984fb039628a437986970b2e09240db832b0ece216c3b2860d0e4a09643ee85e917c20abc13582690252141c2da85810af20d1c3d3840b126601ac04fc4e901fe109426286d70899011e04087890166008c3fa8059009e12bc45e87c3008e0124377839f08ca11143ee80bf199101260768842808f02043c480b300461fd402c804f095e22f402b86ef036e212c3e1885b0eca) (ReplayFast.packedGroup 6 0x12400e80cb0892156c06680788197013400e8023022a032c2aa80cd0bde17dc2ef8b77180d03363118625072d032e0248448818f067440f40b39062214c085409f800e21a2026c049003a19042aa804d089201e64f5839f0bee17bc1d983c30472301a026c01d0aaa01243208023022a013417285f70bde177c19c404d803a01243208555004601342fb85ef180e0bcc059404d80ea1fbc43487bd114e04ca024c01d009218f44f5809f000e008c17281150aaa066459589e110ca177c03084110b2e0ce43d080bb01fa065435c8bd10709012604f82e5003a012402680790ab60db41b781ef096224e42ea887c80f301e400e8049013e0b94026876b07d2203401180c702320dca063c39f0ab612c439b8a0301f621f4070839280f3027c2fd801d0092029c38b88db0c6a1c84352804d07d2156c01184d1030a29d403c81ef01962ccc40480bf113101e63e487cd08a1013600e85550092027c17280c70f8a01e4258887d072e175449c804d04ea0db2026c39f140602fc1ae804c80f30acc00e839f05ca008c1b987a90196232460f88730d7e07342cb85390cce01e428b40c7809200742aa80a70e2e1c8446d8aeb0bf6061453a87ab01961f02053c9850de215d424383968093001c434809f000e20b4427802309a2007405387bd07d20122053c5fb105a213c3ac802315d61c8439789850de22e5c2be80970d9611d431c4097972e23242f686bb012e279a04fc09f003a066404f80a70fee17ec3a1801d0046031c1f487e1019a1fcc61281550e5e207c32d8a4e819b0e7c4dc835100de07d40f18373072210ac07340c7803a027c05385550fee17ec3d680cd0962031c43e839706da175413a8938819b1eb400e87f70bf6008c3c8837311921ae446d8c2501970e7c4dc827512ad031e0cb839f0aaa12c4501887d072e03cc0ac80e10baa17643738939038607041aa83cd02e9029e00e839f014e0bcc17c8bad0d41029e2aa8c0716660bd4350409f803a027c40f80d3014e0d9431e80750fae27ac1578aaa814f008c00e80d3013e207c03a88691652201416581250f7a0ccc53b8865163627d204fc09f06b6034a04fc09f01a60d5c052c0750fad027e04f8265003a008c0a3819506e62ca403a886907021ae446d85fb026a29d43de88650bba2d3204fc0d306b201d43d040618bbe001c402404b88b6008a00ec09f004601840258557018e0ebc052801d004618f4257806f01fa2d6c2f781490b962d9c44888f7087a162428680cb103e0dac0ae84eb09de131420e80a1014e0904100860718ee1ffc08b8808819718f42ab85ef0b9623dc05f83af01962b0c31e8b5b019a1ffa065c45f0fd1031e00e804b0046137c03040a5814a012c00e8023000e11243f7863d0aae032c07e82c313ea1f5c450840e814b012c00e833309be24040f985d7103e01d443180a510ca019454a89950c4600b418140a5814a118c3d040a586660d9c5e9896b188a1c52042c0751089012e00e8023014a207c04280c700962924423404b8c0e23bc55786b90d7a1afc46d86890cce25e4025886a818f048431e80c7095e240c0a488910aea162c5578137109105262e886090c16055a063c007018d048603083af084229ec22f8180818f0ebc1ea8aaf10c902960428121018e0184306863d0f9e224443f890302921fa43cd80a50fa105262ba81378a8a0acc1bf86bd0d7e1a243338b610b62165c1eb87f2824318341ad80610c7a2d9c284862d183a18ac251858303ad03c607a8367097a2d5418040df800e218a066c60d0c7a1f3c448806f10fe1e4c2ba88090f92065429b8597055e2d7a065c805089218f45ad40c7800e1ef43f784490c7a1f3c43f87a10fae02960ca80c91545028e0c28874813f027c425401d8046007422f884a812f221c065406f8aae177427b832116062a14294823302a100760518023003a018622f845b108d00760a48023003a018403780cd103e04842ab84f7136a177414084d10bf60ebc04b80a5160628bc25886ed007e10ac06340cd8aae13dc4da85dd050217ec1d780df03ba033206fc5dd014a2a14376860f026d01be0a480610aae0a04037801c812f1e4c3cb879d08a101be268802300de202442b883508a101be2fd8a7511b6033406f4061803a0b940a48023022a01bc40f809706722a4c0304097824201840c280970e761eac3c683af09ee15242ef80f1150a039c2c2842b16ba2a52090c19501922a9a04bc8ef15061aec0e68719130e2a52030c2c50bf601840a381210f8220d43b088ef15061ae435d81d103b21ac446d88870686285c457817708f20304324406f8292008c08a801d05ca01bc19c8a9309a210bc090814d0f8101be2ef806f0a9213dc54983af0a5e0c4427b85490bbe025a037c023030a0184258816302421d8c3ed875306ba14c4073806f035a10ac0b580f3072504862fd865d010b117c3db406180c21f0442b88350ec204043d240618bf619740a98a74803b05242fd8023003a155c1408085103e01843f081210bba13dc32286b906fe0abc3e381ef152a16141d78a84824317ec52786ab194d01862ab8281022a05fc0f98333040200fc4fe8bbb01ee038c07a8b6f0b92173428982fb08760e3c1b8827312ca048403080a109d2131463b80df88be1ffa042c0df0aae065c2fd81550fe6177427b89b5010a)) (q (ReplayFast.packedGroup 6 0x2e5c2f688eb0d4e2e6462c40fd80a615645b289b503c60e4207dc58901cd03ae1cf89910a2a14cc0e68948812f12bc4a589690832025c21e40e787c2004c0048011071e0e4c21e40e180d210fc2e5805e81bf0b544a94025804603343bf87790e62039c2f2871101f61dbc012876d13161dcc0758824804b03ec01180cd01c2039c06f84af004a11141cf8824804b1dbc01185e50e221a9406680bf004a03d43b988af19921ddc3a9877081f7008c41280cd01c2037c25787330aa603c2073c0cd01c2037c0118825095e03f206fc02301c21e2c2fd80e7090e186c38e88d101be1792073c02301f6039c01180cd01f603f60da85330e6603c207dc78b0496008a079c5fb050d03ae3998227137207a407540f189ee26e443e89b503c6317a04bc4e70306025a073c5410ef90386417802281bf033424384af0f1617ec14f861a819b01d43c140078bc6001a065c5ed06fe0e040c78b98816f0b441928980816b0d041458636809f02d405b804e8193183c0a240c7807a1baa05dc46f0f0d02ce4dc81e903fa0e42053c6010bca1c1c38886c50e11028e0d78058814316141e0409f83de059204ec3e30d9502663ab8514812f11fc267408b85860b143fc4083855e15fc1bf86b90d76228438c8b8b13e901e6456861880df0b440f581c680c3252c2c4895680bf0f84008801a80b708440e5404f8c1e3012025c7530dc1012638388db0c6901161578ae08047008c00e8007004e185400f842f073e01143ee805f0fea0124204815f02ca07340844049800e016c4058027003e00741cf80450fba017c3fa82c30046012c4fa886d1142013c35c836909e5011600f801d000e0e7c02d880b0046009c02284a7081212bc25e866d09f205945ac8a9d132207343e183810a961af443886890105011600f801d000e0e7c013804b10da0114027887d088a018421480bf0fea19b46648048809f013c43e862f085219b2030c00700b6202c013835b103e0b2c1b387a71346008a02fc58b06ca07e40b284091319016e0038023022a0074013801f00b6116c436405b873e12bc022887d088a17642e5842b085219b428a8bf7191200ac19e86ef03822a7a027c4af0ba226ac201404d8c1a0d6c317404997ee1f0a013c00710ea009c436804f0045009e00f8007003a0e7c02280270fea01243ee81f9136d012600380270fea007400f8875055e01241bf4027803a001c00f8045073e1d9c01180270fba26dc0fd81e7039a1bbc084842b01ce1e9a022c5d509f2011443e40498d761afc38c86670afe1874243887d0baa10ac64489b91272232c4384021873e15640f98513166617242e78020804f001c051401f8132001e00e801f0ab601242ee800713d62e04013839f1372255c1198621173610ac43e4027803e01242ee801d000e2d345c089eb004e008c22d8061073e01bc4dc81f503c608e41c88c390856138443e4049803a007c2ad80490766001c0268079073e28141de805b07d60fb41cb404d800e009c011804d00be116c030c86f01661fc202fc01d0046007c024833311ca2d342e682fb08b63312026c01d000e0ecc00f855b073e28141de804d0b96301c43e823909c217da026c39f0ab617bc2fa84e10472247443e4007804604540268a37004e001c4028023020a007400f855b009215ec31e83330bde034c2e3875b18a61aa402f888701922262026c023013e013422d80de809b009c003882d109e201400f8049003a008c268845102360ccc5a685cd0469009e00e83e9003d008627d8c5c803f00740118115004e008419c8a77003d00860458061004200742ef801f0a9e01343df80970c1a0b641cf84f712ae230c2c4837c812f031c011404d8116007400f89eb0a9e00840138049073e255c310861f0b12162c43e8445085202fc1388cc90389009e0258023022a0074024808b009a018400f80210ebe30cc4038097070a063454e84bd01ea03c4065843f02d601a4222893b0856009c1cd862f002a044c42e4097820a1ae445080bb061a164c27b809c803f008c08a801d01160ecc2aa801e81171124030c021009200740308079895e2d9c2e886090c16122421e839b10a90186010801d0c7a27ac003811d10ca27b403089e080bf001c3d040218046045400e80790892155400f87010275007e1cf83c3077a028402f8021003e2cca03cc02300f2007408a808b014e0ce453b83b30aaa0e7c04b8b2a814f029c3e2801d0046045404582b300f21fdc2ef8555073e278404b83b31372073460f837f0f521aec50188871739029e2ef801d0046022c03c80cd01c20dfc1c08291032a029c39082b30f1a1a942588ba081c3153c1cf89570aea13dc4dc85fb0bbe1ae435d88db0e3218dc30e8593090e2c4c294887d088a10ac0158390819b022c00e8023022a0ecc2aa839f13c2025e1e183bd0142017c2708490811701e4069809f000e008c427882d09a21d643de8aeb0e421cbc4c28b970de215f404b86cb08ea285a03cc01d00f201240118115009a022c2ee854f14ee26e427b82f7053a010411340cb8baa13fc07f408b8046045400e804900f20ecc2aa839f07860ef401d80a104c203dc02f4079813e01e40038805024a1ef203cc049003a008c08a804d8bbe2a2419482d1097e2a7c0e0804d14ee0882026c3290bbe0b4454f808b0536044446a4049809a) (ReplayFast.packedGroup 6 0x28a2000c0f10001040e08180008213042400040b381660002030c0610001052e3228000828f2fbc000413b97f20002046c08d000104e6113800080cb01940004137970a000209ac29d000104ce4678000825b0e8c000412588620002090c3510001046e203800082270ed4000411189860002082c5f1000104065cd800081f7255c00040eb95720002072c9b3000103864dc800081b3087400040c7842a0002057c21b0001025e2938000811313fc000408784320002041c54d000101fe2a9800080ab178400040538a960002025c52d000101062978000807f14a4000403d8a32168a018c4f70001005628c83b2801b14642ae40038006008a005c1f909f224ba001c00d0006002c018801480770b0c59f4031801a000c005883300a600fc02a873b1446012c3b580030016003401d803d00a600fc077812703561b743a687550062035201fc053007e1d343aa80310e860104031c0630bc9014e00680030016114c38a404b8096020c03f80530e221a94257803f001a000c0058263017e20cc07788990e8501fe03f8089010e1794229891300830104041c45d0ea10106299804100760e7c1e1405581de0cc4063403f8e8e022402a833f007e021c1bc8082807f025c02a833f0e8e0224043803f001a000c01e800b06f20c8c2ec82d10e86011c006800b0006008c1d5874d0eaa00c4419832b063202bc39d86dd13161c4204bc097000e1d9c006800b000620ca04bc023001a000c0058015007e1d1c01e84270e861dac02a833f0112021c03f874d0eaa00c400680030016114c489837907560c8c1958b3d0e76040436e40558e8e0224043807f1342025c006800b0006008c419803d007e003400580030046015401d874d0eaa00c402c84270656012c3a1873b015e1c444c586dd035625ba057ca230e75025e3a385e10bbe025c18a85c90ece0034001800b009620cc3b38041007600f409680c7031a02fc077874307021aec35e888711a2117417785e50ea207345b28132812f1d1c041c0830bbe1d9c23088170bbe1d9c2f080010e9a1d54018800d0006002c399832706561d0c39d853d0bca1c444c586dd0e7e011a041c7470bbe1d9c029c00d0006002c00ac4590029012e00680030016011e03a8714804314d444640018002008c01087db008a150c51387c101b20ecc5b2845310c9008608d886b01b200840d5835d00961d4c1e286e100e205ac25880468043014c3ed8021030a21ca029c047004221cc01187a501b2215c41a876100a603542f24021808e000401087db06be183408d886b095e2b42010c083008e008c08d886b095e036445e80210fe6000430680570dc20b7c27d809708da21f41cf8263085203ec05f81c301d6188c0a240978046178c513818b02f9020e023802300021834041845d1091020e08d886b1122160c257809710fa10a4428400180421fcc011881d000203640238c6910ee1f041d986bd16ca2344041400181b200843f980470046181c3ed82c5106a1d8402985e5015e1c1c38886b111b61a9400089a481b304843c340bb8c0e0002041ca270bc901a61b488c680970364072804a8043011c0108873000e21c4034813510d501a6034802110e6020c0268589004221cc0348083009a041405d860d05a6038205dc00710e203bc05d408380d20084439860d06b60b4c25384b9097a214404180f701c6051412f86e0820b00842c18872810701a40108873165e12bc435800710e2020c19880ba810700844398069165e12bc003811300b20cea010c00710e201a41698857106a1d8c3b0807510ca04143e0808301aa17940108a26810704143e0807510ca046c435811300d220243d28359024a1b9419880830f0d041603a811b10d6001c438806910ae20d43b082b31446150c38880d5112e1e941ac86e5013a327206ac7090e321c4444b810480d3008c088881d008e11843c381131012035443985e300d104d609a8069895e03bc45e8057087e111403486e10bb20e7c42c81390aba160c302413588c21e1a092c8e5124e1b840f880f70605044e0038871022601d443280e3085602dc09281370bca2ffc512412580ea219408980e30856046c47b886a8227011c003887105a21d8c09280ef0226008409a413781e621ca09ac78708e22122089c00710e20494077878702261e9407b86e1190e13ec47686bd11a21794099c5331272289204cc42908720262092c2d102421e1c1938c8705fd0486003846110e1046e003887109a2044206ac857106a1d840588075023102c630082cb0e0e1c4438488a10d62225c08b871906120d0c0b78381111a186c05884770296035208cc6010596179408b87210c3618641f3808f0d52228433c86b906860d041c084770ac6135c0a586ca811f18042f281170e42186430d83e705960c1c04786b90d620d0c1a08477051206f42b186b30cfe288c106408f8c02023c30c41178596225c32d86b506fe0e04183834102de0a1404a822b0d0e1eea089c0f5008d044643580590175042e55983a91376002207dc43d15fe059421480fa813b179438786670e121c642bf8b97111a18742db85ff09b2027204cc5d5085602641c940538ec6289c2a187c103de014a060c0c10445042602e8553048502be1628b3e804b00943c34001816a005c4ce83430c6e15940dd80af0001041647580ca81ff)))) (q (q (ReplayFast.packedGroup 6 0x55207bc0f7021504260fa817c820b00c428840c181c603dc0a840b78ab224e204ec055010e04940998083022204b40c4842b052606340808be080df06bc08740278662009a032c1af0c51018616287070e221ac444b86a506820dfc1c089a5115e030414181bb03be005c325402d8236043409b401f803e2f443eb806110d215fc011802d0a6a1d2a030c06106b6007c5e8802d14fe2062030c023003e2f4401685350fae1d644168061013a21a2030c02b0c5a18ac2c1806e805b008c08288450a82007c3eb802d02fe21a2016c105108a00b43de80230a82007c36187d6805b00ac01181050062007c0f9808300ca040c49f80610b0600b40eb80b7038e20145e8862d06b60dfc40c86b90c0e052c2e683b11049041601181050f7a01e40f6410583ca1c4444b801f14a21f5a04ec5e501aa02744594079806207cc198817d021208ec063871480df071c0ca401f803e15d4037886906ca0692037c06f003e15d40fc810303e101be0ff800710ce0414037807883ff0d8c3d0800710ce007c3ac882d0afa245c3888709112e1c640654079800e01e440c801f0aea15f4433820103fe201200fc01f004507fe1658759105a029a00fc01f040207fc4ac88688403150c29a87bd03d6040a0ffc365003e069631586310c12182c0cac1b503ad007e00f88690b1e161c0eb860b06ca065200fc0791032180400f8867034a20140ff81f103f20c940378273047e008404341ff8c02186438b88db03321ef45478082834b007c4338079103218040d285331119069600f886700f2206430081a5108a150444641a5803e219c03c81a51032180430c80210e2e00c40a541a58b9a007c43384610f0606940f8c1990f7906960fc83a100ba0cc41398246803f178c00f407986ae01e40d24195838e18b203cc1f10bf60d5c0fc81290f4203cc0f287bd02060fbc2ba8783032a01e20f8c023033a0d5c0d2c869034a182c49041ed88c21e0a0f2ca23004506961ab88690c1a21a43158c1d0b0e075a099c055026506762fd82788293071c0da80b2823b0e7c0d98748823310a40e1887c81a70b4402a85da808f192c0d2402b823200ac02380d30292008a069c0d303e6047208cc023008e00ac3068149039a06744d28075111e1ef435e81ef17a20dfa00ec01d0231018e00e8062822f007408b40d5803a0352047c01d011d02c600e80b0813b007404e40ff803a03fa065c01d0195029e00e80a683c3007444941df803a19c20eec01d08d1075600e8ba483a300744c54193803a064a0e7c01d191506b600e89d6835300744f341a5803a193a0cec07510310526112814882770ebc09d4133810e04ca0cdc5410f6d011e01180470056052603a810595ca1ef2023c02b0c161824306807503ae20642c48145020500ae30586090b9e216408281490c12182c42c802b0022004c023402b8c1618242e8802b001212e4221414989720522082c5150b1202ce00880130012011a024c4810906176a013c1f3047500760cd801d00922be40134049809206a4013407f80a601fa024c0490fd602cc29a853910b624043dc40b38a6601243f5807f108215142a087b9020a216a03fc0b3073e038409c83c3077a07cc0fe80ef1805012600e885f000e0674024885b1082073c03f85330a861ee4000803101c226444da8487036e070c0e681ef03c606b43e986b70ad632ec21581250e420c4c400407f88020fec0d2807e839f067442080490aea069e0298031132101fe00385e510b5009e013801d809201fc420801d0a82069c0e78ad6834f0acc15787b9011a1f4a03fc1a70fd601d403f41cf8cae1bda0d3c1a700ea04e442741a9835217920d3c075109e008c07784610efd02d630380b480b3069c02c41c7894601620e2c4e300b1070e25080588383138402c41bf899a01620dbc4ad00b106d62598058836712c402c41ab835601620d8c4b700b106be257805880ff213c0ce8841009200c4029807f0b06264203fc07f0f720674420800710b60124172803101d603841cf8991035a07344dd858b0c1610a405f802b03fe150c0448937100103ae2c480ea80ff06bc02c400180fe00020d7c049033a210403f819b095e00020d6c0130022002435b41a98e0e236c1cc41a58e1616ba0d0c1ef02050676003845d10b501260248022833701d44274049833616e40248916833714d40cd86e90e0e245a0cdc3fd0802147a0a6c39f02990666011819781e6288a08cc063016204620c6c2b9056e024208cc601022e023c08c87210d52186c4438433115d062e16e8c4e8307095c2c2827e83031af4468891682ff15fc4ac417d8ab227620bdc01516c905e62a0895882af13ec0ab41778062176a059c0b301c604e202cc0590045034619382d101a1016602c882e82230154043812508560442044c08900aa0b6c2ed41458b2e331c34a891680b70b7c12c805a8133003c12987530289000e00180988003000c000402f800600ba07ec00301f9006e001801a82eb000c0bd4139800604e20b7c003077505a6001867c8237000c08d416180060b3a0afc00313f9057600187e682b3000c1c7415780060e520aac00307b5054e001839282a3000c1e8414d80062442048c0030121012e063804a808f000c0a886f907a20f6c1ee8059029a011a0a8c023022a20ca0a6c4d1059a039a078c3ad0a76) (q (ReplayFast.packedGroup 6 0x4a40a481c7034a0322007c869018a20641ad800f021e07940278148801f21a40628819003e008c007810b000a0d6c112860d037a050c096862f029206d40e281c100f6010c06d806a808702ac15980c510320b4c434835b016e008c1808c19039a019c05c8043064e01ae230802480870acc05b8023044a178c19d837f024e1af40218a5280cf0b4c1ad860d105a2f541a9824904ba294435d86bd0d321a241348231045a019c0358043015202440b68377035a2012007c00f000a0d6c3068129189a2c5409e81b101350316011886915ca1ef401180c50e5e1ca444b88d106fe0abc48b808c818b1ef430386390c6e2a3c2c9808d02660abc08f837f018a1ae20dfc6530c31037e21f8b5501bd06ce21481c3087d05ae0b5810a835715fc5198984831713ec0f48938822b0454412416f889e1fba089c1bf1181040600387f481fb06143fb40f581ea042a074c1ab0215032e074810a813b23ac065406f805601ba043c39f128a03f200ac32b00aa00c40438083013a044c00a818b020224fa061c1cd0636029202ec1b30215005602e801502dd021644380c280c3021430380608217001c08587a681c70b5c07181de834714040d1857282fb03cc0c0851481bf037c180817d0235002e0ee85108003002c00041ef873a000200ec01d000104a6094800083db312c00041838306000204cc099000107ae1328bd083430684000412182420002001c0030001013e02780008137099404d41418282000206fc0df0001027e04f800081430284000417582ea0002087c10f00010236046800083cf09ec00041e593be00020efc9e9000107763ab800083970d1400041bd84ca0aea0a1c265028506ee132847c83532554000407b84ca01ea0d2c2570001068e12a8000833b09942c841958b0a0002038c0710001064e129800083230da4000418d8b1a00020c0c58b000105fe1af800082fb07dc000415f83f600020adc2b9000105361ae800082970d8c000414583e6057a0a0c501146904c6280821104b6072a08ec5fd03a21c4201dc1590881006e05f803a801707e4077839f021a1dec0058bad00361452016c02d0ee504362ea84170299030e38c80c281ef0d9400040f383f20002066c1fd00a62762042c059010901a62fd888d0045009603480250f16067401140698046009429a80690eee056c547406f95a20002034c023019a01bc00082af01e6009429a859701ee01a462140f78c1a14d405e85750a7d03ce01180250a6a165c06685f90bf6181c3c587770bca1c3c333806f00020abc2d88575017a01a60158575019a0094079876d00d20d8400081a30eed03ce01180250a6a03cc000836506be1dcc3bb80590bc903ce01283f3004502f60d7862e8163029c29a80b0816f150c01140b583ce000200dcbff04c61764215842907ea006a052c1ef00010196157854115c100b600384610fe9007601581b1106d00060a080a502fa008c1cf811d0f1e000443e8445117a17540c680fd02fd00061cf801d004600043ef87cd0e7a06dc52c802d135e1eac06a8a22805b121c00087df004600b43e487cd0e7a15d430e872101aa1a942f28917032a064c070401d87be0f4c01180010b2200742f289170a66150401887d11322029200ec00101e61f7a000c0750fae00743e5860d0046178c01680010f8e064403281af0c5e04c42c480bd028603dc3e8814b0d9a175c05b833a80cb00743e580010f8e0b4c0c880ef060207a4086400180ca00b43e480230f9a1cf403185330a6a15042a180310fa21eac4c886210001019600e87cb0c1a01940be882702610076011802d0f92007416586b911420c1c35e88d111b61ac40a28cc7016a26742ca81bd049a1a443408a2300f9051601181810039023e35c88a10d7a23440c0808e803b00b43e480230f9a1cf40a287df003a1f1c05280a7004623bc2a085350f561f440f980e0814f1804165888d0afa029a00ec02d0f92008c0a287df0f9a1cf400e853500c505160a281af014905161bf82b30f5602f40a287d0832b008c29a807e828b01d43eb8023028a00020c9c1cd13ee1f1a0c6c02d0f92008c05f80ef00761f1a0c4c02b02ed05fe2a187aa818723ac2f680c3172e06a2016c02315ca00b2097c32b00aa020c043818b07ca04045db402d814a1eac01181370ee200b4097417d817a1f420a8c59b040e2f64319863a829707a459241418ee204de2308022816f13ec05b41318b06080a097c45d0fa104b62c485830021043608881af005e111205ec45d00450066011811500321fbc01680a388ba1fa2042c2c50c0e1c1c38886b111b6225c0c98639016a077202cc7110d4a225c38386b11925014629a805107e61f4402c87e90bca1c1c358808505ba0374086890f02620cac0978813017a028c096412f8c0e2b9a096c14112ea024202cc32b03d608ea028c5350656165c03a8845025a1b1c02880ed0bca1c1c38788db0cce2a3c409812f014601641f285c903ea08f415085b1075224b202cc21700b104b629a85e50e0e1c4446d8897151e204c39288770fa10496051805980b20242016c05d16ca005600a802c823710ac0a9410b821611843b64111835e22f2085c929021603cc3d4410b92521c4444b870711b6045422c810b0f4221dc3c7806f0e6a1e5461481dd13f1042e08a8018809700c404189b50096) (ReplayFast.packedGroup 6 0x62200cc011001e00fc0468181034e00942f287110d1a00cc35288970032009c02c87b1101e075200cc06700da01ba008c031001e00640468181034e008c013802501462b940084027801e0604015817f0179004604585e50e0e033c450801d0e221a9446d86b10f62269405d8b3e801f003c0118011004e06143e282a915be0102013c01f005204ea008c023003e003c0138035107a1da400880410e22018444b8821025e23bc3e24035803e003c01380110046015401885fb006e04ec01280690aea15f42bb85e503da1c4438486a50d1a1c6401a80330e3e004c2ed843f02c6021c5d180bf00b217b416382c905de203c3d881d903c100de00f8029034e04642ba818d032a30b456040118fca0042013c0ef01e6315a007c00f07160e3441c87fb107a17ec01387b3006e12943f24037803e00dc07788230a8e17943838711019e225c52881e4804f20f42fd838d0716007c01387e50586061c0df869d0aea27dc0e68102808716242c1805e802710a408d81cb015e02d40a08012807f00c400c802b007e072c16d80af016a05040498088807f00c40c081ed0032015408d86e705ba062201ac2dd02c20b6428a888b09b500660c081ed003205f2016c1af034e0464075858301cd00660c0802b01ee038c3178159087606a2007c0110046003c406876900e2018a007c01f0022003c00c802d039a00d405f81aa806b07342fd80350afe020415781ab029e1a6a01ac031010e017403c85cb0856098c28583af033e04d2016c019001e008c07080650ffd00660078023007e003c3a280230062038400c87ff075215040248959012a15d40d087ae801f0b0c021802d009e010c0828575130a1c5c39088a1003a003a016c2c3006200d40168105036615d405f805b1309010e0218022809300c4065808700ba06cc2ec85d10236012401681dd00f5013e0e68c74808714cc125404180e2179201fc745014a02d40af87af023602140434035839a02d40af811b080a121c45e8159087900b628980a110b100962a1819a8033144c28a853300ed00460038011003200d401280ef01a2315c1d781e902360244479802c804b00fc0124035834e0384029818b008603cc08d8091006a15ac0ce403f80d6008a016c0550062010401f80d90ade168200cc0110fee00b400c81990f59004609b80110fee21d43c5803708ba213201bc0ef027100460c28010804f03bc0188083136a0cc40f9802700e6144a008c023009e04dc01280ef03ca01fc04b8011032e008c39c87b1011e00da04bc1990f5d01fe07980ef0062020c4da83310242009c039c09705fd013e07e8101009e1fa403987ad0a8e092a039c101034215d40bc406b80fe0452027c119034e01fc0f740479276011c0b5844500e601ac0278158812f0b540ac4009836e002204ac02303a21a2a042ca23010a1c22023c2df008d023e300808f013a14d408b8720812710a4537407d8e821f94058810080e3150442685430f8a01c4014801680e304dc3c5403b8046179438888970e0e236c35888a10e821f8c5638a8f11da227c1bf81cf004a0a441598681003201f43f0401181ea01c402e80de8013070c0778009002600440a9803a812300c406940878196017421f407b8346025c0a0407981960174222405b91622262023c0150326011c02d835280e7059c08540718296042a036c191021501ae038810a80cf12f4085405b827e042a027c13d0215013608e8022809310ac0ba400b816a002a023c2df0131010e01880cc806f1f0c3e287390f66029c3d8403581821ed2014c10d010d007601a8037140e1d1200bc075000900560a6810a801f225c352865b06fe0e0444c89f70eb61d3c04a80ad002e05c414281b9008d00160028023049600142fd800f0b5616b4095400f8bf60dfc17586b90b4a2932002c023105a1d640628819001e1ef4002801503d600743f78137004a00a4402806306fe16a435c88a111b605cc3ad402980460fcc097401f826e009200ac01f018a2064434817f001e1ef430681c9014a00540a4815b013e00a40c1401f818a2064434817f036218340e44005800a0a8400787bd10d2031440c81eb002b043c05281e70291001600f8533001e1ef443480c5103218340118005030216242c181d70a6a150401888450212057400a814900861fbc1ad81f300f2050c4cf830101f21c545c9805b028e0dec2e581128087031440c88690c1a003c3de80050b0616240eb801f004614d42a08845006204240ae8015100a11cc0c08575105a1d64172846106fe2dfc35c86bb0d7e076c0e988a111b61a6444386670eb6180c0b785b3020e078406b85990c961a440364015806204cc02a85a100920a641ba8354800b21a400f8533001e1ef406288190c1a008c00287ef0a6a040c04680e501f6073401782e116fe201400a813300aa00940dd8177018601cc085836106a50016434800f0f7a031440c80050099007e011801d0fde179438786670b6e16d42ba85930b2e003c3de8023020604cc0e68889100900760118869001e1ef4062881906b60fbc035400583e6007c0a481b50c42013c27c81650a2200145eb400f816e008c434882d0eb2003c3f785e50e220744085801d03d62b72007c869018a2064011800f05c6010a027c2d306b605240e381b10192097c38a81fd0125010e169835b021e))) (q (q (ReplayFast.packedGroup 4 0x1c1c3888709112e1c64009801b00061f140bd80148007007c0078011019602fc48b87110d4a225c384871900260bbc0e68535167e16f400d80dd01da055c00380171836008400184870aea21f4288800d08ba0092009c7e50e8202743fb4011801e2bb400881af04c6004c22e87b68027003c00f81af0366111442c843f0b962d54009811100ae05a429a802b03c604c401e80450345004600785350bca1c2438c80110f8a011438f800b803e003c0d9800704c622f402b896d001a002c0b44011803e003c29a85e50e0e05ec008801581e20092008c00f0a6a179438388a1060a005400e8011107a018a008c00f0a6a179438886a5002a27dc0e687070e121c6438f800f003e2284182801d058605ec29a81b3117a015c2228b5502d221640988125046e05040328010802b007c3f287410fee03f403e80d50fc601740748015008d009e1988144804b007c00780510ffd005e00785350afe005c59f4019801e008c2de8278802f16f4010400f802e001c0078022802700ac02140118fd2208c03187fe801f003c01683af0026009402280108027007c0d78057022200c404180130032040c072802f0a1d004e041801f07be06cc0aa804b018e078c00940198b12160c05940138b420a4c0914011801e00c40c081ed0022015400c883b0026) (ReplayFast.packedGroup 2 0x1c1c37480390b2e0e240264013801e007c009801f001e00443a087e500060acc29e80cb0fee288c45987070e221c240c786e911b6225c38c815101fd000e0078011017e14d40018019167d000e001801f001e004e29a80110196004c157800f15be245a009c1af021e00ea001c01f001e00440658535122e)) (q (ReplayFast.packedGroup 1 0x14011800f07e6003c00f8003002203bc003800101e6002c00680a10011004600f80ef004d000e00f800f002202fc06580030a7a004c59f8a230b82) (ReplayFast.packedGroup 0 0xea))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478241 : (runProg 6 (evenMask 217) (s2478241,get4 s2478241 0) p2478241).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H4 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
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
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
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
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h30 h31 h32 h43 h44 h56 h58 h63 h114 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u107 := (R u43 Z2170 43)
  have u108 := (R u44 Z2223 44)
  have u50 := (R u114 Z2541 114)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u63 (R u57 (R u43 Z3011 43) 57) 63)
  have u127 := (R u63 Z3211 63)
  have u64 := (R u63 (R u56 (R u32 Z3273 32) 56) 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478241 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4039,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z917,(R u37 (R u7 Z1974 7) 37),(R u57 Z3112 57)⟩,⟨(R u71 Z320 71),Z1128,(R u101 Z2320 101),Z3501⟩,⟨Z496,(R Z1339 u122 122),(R u121 Z2532 121),Z3837⟩,⟨(R u71 Z739 71),(R (R u32 (R (R (R Z1629 u28 28) u30 30) u31 31) 32) u64 64),(R u56 Z2769 56),Z3950⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4063,(R u65 Z64 65),(R u65 Z64 65)⟩,Z966,Z2064,Z3198⟩,⟨(R u71 Z367 71),Z1182,Z2356,Z3566⟩,⟨Z583,Z1392,(R Z2616 u59 59),Z3879⟩,⟨Z780,Z1753,(R (R Z2856 u120 120) u127 127),Z3971⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4103,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1019,(R (R Z2167 u108 108) u122 122),(R (R (R Z3314 u96 96) u120 120) u127 127)⟩,⟨Z443,Z1235,Z2377,Z3618⟩,⟨Z637,(R (R Z1469 u30 30) u31 31),(R u56 Z2664 56),Z3903⟩,⟨(R u65 Z840 65),Z1867,(R u57 Z2927 57),Z3994⟩⟩,⟨⟨⟨Z189,Z4129,Z189,Z189⟩,(R Z1072 u69 69),(R u44 (R u43 Z2233 43) 44),Z3384⟩,⟨Z473,(R u121 Z1280 121),Z2475,Z3763⟩,⟨Z694,Z1536,(R u37 Z2703 37),Z3929⟩,⟨Z892,(R u101 (R Z1904 u69 69) 101),(R u121 Z3040 121),Z4017⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4045,(R u65 Z23 65),(R u65 Z23 65)⟩,Z926,(R u101 (R u71 Z2000 71) 101),(R u121 Z3136 121)⟩,⟨(R u71 Z328 71),(R u7 Z1141 7),Z2332,Z3510⟩,⟨(R u43 Z512 43),(R (R (R Z1364 u28 28) u31 31) u59 59),(R u114 Z2580 114),Z3859⟩,⟨(R u71 Z748 71),(R u37 (R u1 Z1672 1) 37),(R u114 Z2796 114),Z3957⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4083,(R u65 Z68 65),(R u65 Z68 65)⟩,Z974,(R u121 Z2096 121),(R Z3205 u122 122)⟩,⟨Z386,(R u32 Z1193 32),Z2362,Z3574⟩,⟨(R Z595 u108 108),Z1424,Z2641,Z3883⟩,⟨Z795,(R u114 Z1758 114),(R u56 Z2865 56),Z3978⟩⟩,⟨⟨⟨Z160,Z4109,Z160,Z160⟩,Z1023,(R u43 Z2183 43),Z3321⟩,⟨Z452,(R u57 Z1245 57),(R u63 (R u43 Z2394 43) 63),Z3665⟩,⟨Z653,Z1487,(R u114 Z2675 114),Z3907⟩,⟨(R u65 Z856 65),(R u37 Z1876 37),(R u121 Z2936 121),Z4000⟩⟩,⟨⟨⟨Z262,Z4138,Z262,Z262⟩,(R Z1097 u30 30),(R u44 Z2238 44),Z3390⟩,⟨Z479,(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z2483 u108 108),Z3784⟩,⟨Z703,Z1546,(R u101 Z2729 101),Z3935⟩,⟨(R u114 Z899 114),(R u101 Z1932 101),Z3085,Z4022⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4052,(R u65 Z32 65),(R u65 Z32 65)⟩,Z944,Z2026,(R u121 Z3150 121)⟩,⟨(R u71 (R Z333 u69 69) 71),(R u71 Z1163 71),Z2341,Z3521⟩,⟨(R Z541 u107 107),Z1372,(R (R u114 Z2589 114) u122 122),Z3864⟩,⟨(R u32 Z764 32),(R u101 (R u65 Z1698 65) 101),(R Z2803 u120 120),Z3962⟩⟩,⟨⟨⟨Z88,Z4089,Z88,Z88⟩,(R Z996 u28 28),Z2124,(R Z3210 u122 122)⟩,⟨(R u1 Z398 1),(R u32 Z1199 32),Z2368,Z3589⟩,⟨Z599,Z1434,Z2645,Z3895⟩,⟨(R Z805 u96 96),Z1814,(R (R u56 Z2881 56) u64 64),Z3983⟩⟩,⟨⟨⟨Z181,Z4115,Z181,Z181⟩,Z1051,(R u44 (R u43 Z2225 43) 44),Z3328⟩,⟨Z458,(R u121 Z1265 121),Z2435,Z3708⟩,⟨Z665,Z1496,Z2682,Z3916⟩,⟨Z866,(R u101 Z1890 101),(R u121 Z2940 121),Z4005⟩⟩,⟨⟨⟨Z290,Z4159,Z290,Z290⟩,Z1104,(R u44 Z2243 44),Z3445⟩,⟨Z483,Z1317,(R u57 Z2499 57),Z3823⟩,⟨(R u7 Z710 7),(R Z1550 u96 96),(R u101 Z2742 101),Z3941⟩,⟨Z904,(R u101 Z1937 101),(R Z3100 u122 122),Z4027⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4056,(R u1 Z45 1),(R u1 Z45 1)⟩,Z952,Z2048,(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨(R u71 Z361 71),(R u71 Z1171 71),Z2347,Z3528⟩,⟨(R u44 Z561 44),Z1388,Z2594,Z3874⟩,⟨(R u32 Z774 32),Z1727,(R u63 (R u56 Z2815 56) 63),Z3967⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4097,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1010,Z2152,(R (R u63 (R (R Z3234 u31 31) u59 59) 63) u64 64)⟩,⟨(R u65 Z424 65),Z1220,Z2372,Z3614⟩,⟨(R Z625 u5 5),(R Z1441 u96 96),(R u56 Z2654 56),Z3899⟩,⟨(R u1 Z814 1),Z1848,(R u57 Z2923 57),Z3988⟩⟩,⟨⟨⟨Z185,Z4123,Z185,Z185⟩,Z1060,(R u44 (R u43 Z2229 43) 44),Z3335⟩,⟨Z467,(R u121 Z1274 121),Z2450,Z3722⟩,⟨Z684,Z1532,(R u114 Z2689 114),Z3921⟩,⟨Z878,(R u101 Z1896 101),(R u121 Z2944 121),Z4010⟩⟩,⟨⟨(R Z296 u69 69),Z1123,(R u37 Z2291 37),Z3460⟩,⟨Z488,Z1331,(R u121 (R u114 Z2519 114) 121),Z3829⟩,⟨(R u7 Z723 7),(R (R Z1603 u96 96) u127 127),(R u56 Z2757 56),Z3946⟩,⟨(R u114 Z908 114),Z1958,Z3105,Z4034⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4040,(R u65 Z19 65),(R u65 Z19 65)⟩,Z919,(R u101 (R u71 Z1988 71) 101),(R u63 (R u57 Z3116 57) 63)⟩,⟨(R u71 Z321 71),(R u7 Z1132 7),(R u101 Z2322 101),Z3503⟩,⟨Z499,(R Z1340 u122 122),(R u114 Z2568 114),Z3841⟩,⟨(R u71 Z740 71),(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64),(R u114 Z2784 114),Z3951⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4079,(R u65 Z65 65),(R u65 Z65 65)⟩,Z969,(R u57 (R u43 Z2067 43) 57),Z3199⟩,⟨(R u71 Z368 71),(R u32 Z1184 32),Z2358,Z3568⟩,⟨Z586,Z1393,(R Z2618 u59 59),Z3880⟩,⟨Z785,(R u114 Z1754 114),(R (R Z2857 u120 120) u127 127),Z3973⟩⟩,⟨⟨⟨Z141,Z4104,Z141,Z141⟩,Z1020,(R Z2168 u122 122),(R (R (R Z3315 u96 96) u120 120) u127 127)⟩,⟨Z446,(R u57 Z1239 57),Z2380,Z3619⟩,⟨Z644,(R (R Z1470 u30 30) u31 31),(R u56 Z2665 56),Z3904⟩,⟨(R u65 Z843 65),(R Z1868 u108 108),(R u57 Z2928 57),Z3996⟩⟩,⟨⟨⟨Z190,Z4133,Z190,Z190⟩,(R Z1073 u69 69),(R u44 Z2234 44),Z3385⟩,⟨Z476,Z1282,Z2477,Z3764⟩,⟨Z699,Z1543,(R u37 Z2710 37),Z3930⟩,⟨(R u114 Z894 114),(R u37 Z1907 37),Z3052,Z4018⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4047,(R u65 Z25 65),(R u65 Z25 65)⟩,Z935,Z2011,(R u121 Z3137 121)⟩,⟨(R u71 Z330 71),(R u7 Z1145 7),Z2335,Z3512⟩,⟨Z520,(R (R Z1365 u28 28) u59 59),(R u114 Z2583 114),Z3860⟩,⟨(R u71 Z751 71),(R u37 (R u1 Z1677 1) 37),(R u114 Z2797 114),Z3958⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4084,(R u65 Z69 65),(R u65 Z69 65)⟩,Z977,(R u121 Z2100 121),(R Z3206 u122 122)⟩,⟨Z387,Z1194,Z2365,Z3575⟩,⟨(R Z596 u108 108),Z1428,Z2642,Z3884⟩,⟨Z797,Z1760,(R u56 Z2866 56),Z3980⟩⟩,⟨⟨⟨Z161,Z4111,Z161,Z161⟩,(R Z1044 u5 5),(R u43 Z2188 43),Z3322⟩,⟨Z454,(R u57 Z1248 57),(R u63 (R u43 Z2401 43) 63),Z3666⟩,⟨Z656,Z1489,(R u114 Z2676 114),Z3908⟩,⟨Z859,(R u37 Z1885 37),(R u121 Z2937 121),Z4001⟩⟩,⟨⟨⟨Z264,Z4148,Z264,Z264⟩,(R Z1098 u30 30),(R u44 Z2239 44),Z3395⟩,⟨Z480,(R (R Z1312 u28 28) u58 58),(R Z2484 u108 108),Z3787⟩,⟨Z704,(R Z1547 u96 96),(R u101 Z2734 101),Z3936⟩,⟨Z901,(R u101 Z1933 101),Z3087,Z4023⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4053,(R u65 Z33 65),(R u65 Z33 65)⟩,Z945,(R u56 Z2028 56),(R Z3155 u127 127)⟩,⟨(R u7 Z339 7),(R u71 Z1165 71),Z2344,Z3524⟩,⟨(R Z545 u107 107),Z1373,(R (R u114 Z2591 114) u122 122),Z3866⟩,⟨(R u32 Z768 32),(R u101 (R u65 Z1703 65) 101),Z2806,Z3963⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4090,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z998,(R u44 Z2130 44),(R u63 Z3225 63)⟩,⟨(R u65 Z415 65),(R u56 (R u32 Z1200 32) 56),Z2369,Z3591⟩,⟨Z605,Z1435,Z2647,Z3896⟩,⟨(R Z808 u96 96),(R Z1817 u107 107),(R (R u56 Z2883 56) u64 64),Z3985⟩⟩,⟨⟨⟨Z182,Z4118,Z182,Z182⟩,Z1054,(R u44 (R u43 Z2226 43) 44),Z3330⟩,⟨Z459,(R u121 Z1268 121),Z2439,Z3710⟩,⟨(R Z673 u30 30),Z1498,Z2683,Z3918⟩,⟨Z869,(R u101 Z1891 101),(R u121 Z2941 121),Z4006⟩⟩,⟨⟨⟨Z291,Z4160,Z291,Z291⟩,Z1117,Z2276,Z3446⟩,⟨Z484,Z1325,(R u57 Z2503 57),Z3826⟩,⟨(R u7 Z714 7),(R Z1552 u96 96),Z2748,Z3942⟩,⟨(R u114 Z905 114),(R u101 Z1938 101),(R (R Z3101 u108 108) u122 122),Z4029⟩⟩⟩,⟨⟨⟨⟨Z61,Z4058,Z61,Z61⟩,Z958,Z2055,(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨(R u71 Z362 71),(R u71 Z1172 71),Z2348,Z3531⟩,⟨Z573,Z1389,Z2607,Z3875⟩,⟨(R u32 Z775 32),Z1749,(R u63 Z2824 63),Z3968⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4098,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1012,Z2161,(R (R u63 (R (R Z3236 u31 31) u59 59) 63) u64 64)⟩,⟨(R u65 Z431 65),(R (R Z1230 u96 96) u120 120),Z2373,Z3615⟩,⟨Z628,(R Z1445 u96 96),Z2655,Z3900⟩,⟨(R u1 Z817 1),Z1860,(R u57 Z2924 57),Z3989⟩⟩,⟨⟨⟨Z186,Z4126,Z186,Z186⟩,Z1062,(R u44 (R u43 Z2230 43) 44),Z3339⟩,⟨Z469,(R u121 Z1276 121),(R u44 Z2453 44),Z3746⟩,⟨Z685,Z1533,Z2693,Z3922⟩,⟨Z881,(R u101 Z1898 101),(R (R u121 Z2945 121) u122 122),Z4012⟩⟩,⟨⟨(R Z298 u69 69),Z1124,(R u101 Z2307 101),Z3469⟩,⟨Z490,(R Z1336 u122 122),(R u121 (R u114 Z2523 114) 121),Z3830⟩,⟨(R Z728 u31 31),(R (R Z1604 u96 96) u127 127),Z2762,Z3947⟩,⟨(R u114 Z909 114),(R u37 (R u7 Z1962 7) 37),(R u63 (R u57 Z3106 57) 63),Z4036⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4041,(R u65 Z21 65),(R u65 Z21 65)⟩,Z922,(R u101 (R u71 Z1997 71) 101),(R u63 (R u57 Z3117 57) 63)⟩,⟨(R u71 Z322 71),(R u7 Z1135 7),Z2325,Z3506⟩,⟨(R u43 Z503 43),Z1341,(R u114 Z2570 114),Z3854⟩,⟨(R u71 Z742 71),(R (R u32 (R (R Z1631 u28 28) u31 31) 32) u64 64),(R u114 Z2786 114),Z3953⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4080,(R u65 Z66 65),(R u65 Z66 65)⟩,Z970,(R u57 (R u43 Z2076 43) 57),Z3200⟩,⟨(R u71 Z369 71),(R u32 Z1187 32),Z2359,Z3570⟩,⟨Z593,Z1422,(R Z2619 u59 59),Z3881⟩,⟨Z788,(R u114 Z1755 114),(R u56 Z2860 56),Z3975⟩⟩,⟨⟨⟨Z153,Z4105,Z153,Z153⟩,Z1021,(R (R Z2169 u108 108) u122 122),Z3317⟩,⟨Z447,(R u57 Z1242 57),Z2382,Z3620⟩,⟨(R Z647 u69 69),(R Z1473 u31 31),(R u56 Z2666 56),Z3905⟩,⟨(R u65 Z847 65),(R Z1869 u108 108),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3997⟩⟩,⟨⟨⟨Z258,Z4135,Z258,Z258⟩,Z1076,(R u44 Z2236 44),Z3386⟩,⟨Z477,Z1288,Z2481,Z3769⟩,⟨Z700,Z1544,(R u37 Z2716 37),Z3933⟩,⟨Z895,(R u37 Z1908 37),(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64),Z4020⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4048,(R u65 Z26 65),(R u65 Z26 65)⟩,Z940,(R u56 Z2023 56),(R u121 Z3138 121)⟩,⟨(R u71 Z331 71),(R u7 Z1148 7),Z2336,Z3515⟩,⟨Z522,(R (R (R Z1366 u28 28) u31 31) u59 59),(R u114 Z2586 114),Z3861⟩,⟨Z758,(R u37 (R u1 Z1678 1) 37),(R u114 Z2798 114),Z3960⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4085,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z992 u28 28),(R Z2112 u107 107),(R Z3207 u122 122)⟩,⟨(R u1 Z389 1),(R u56 Z1195 56),Z2366,Z3577⟩,⟨(R Z597 u108 108),Z1429,Z2643,Z3885⟩,⟨Z799,(R u43 Z1773 43),(R u56 Z2872 56),Z3981⟩⟩,⟨⟨⟨Z178,Z4112,Z178,Z178⟩,(R Z1046 u5 5),(R (R u43 Z2196 43) u59 59),Z3324⟩,⟨Z456,(R u57 Z1250 57),Z2412,Z3668⟩,⟨Z659,Z1493,(R u114 Z2677 114),Z3913⟩,⟨Z864,(R u37 (R Z1888 u5 5) 37),(R u121 Z2938 121),Z4003⟩⟩,⟨⟨⟨Z267,Z4150,Z267,Z267⟩,(R Z1100 u30 30),(R u44 Z2241 44),Z3412⟩,⟨Z481,(R (R Z1313 u30 30) u58 58),(R Z2486 u108 108),Z3789⟩,⟨Z705,(R Z1548 u96 96),(R u101 Z2736 101),Z3939⟩,⟨Z902,(R u101 Z1934 101),Z3096,Z4024⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4054,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z947,(R u56 Z2030 56),Z3158⟩,⟨(R u7 Z342 7),(R u71 Z1167 71),Z2345,Z3525⟩,⟨Z546,Z1374,(R (R u114 Z2592 114) u122 122),Z3868⟩,⟨(R u32 Z770 32),(R u101 (R u65 Z1704 65) 101),(R u63 (R u56 Z2808 56) 63),Z3964⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4093,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z999,(R Z2142 u58 58),(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨(R u65 Z418 65),(R u56 (R u32 Z1202 32) 56),Z2370,Z3596⟩,⟨Z609,Z1436,(R u56 Z2652 56),Z3897⟩,⟨(R Z809 u96 96),Z1818,(R (R u56 Z2884 56) u64 64),Z3986⟩⟩,⟨⟨⟨Z183,Z4119,Z183,Z183⟩,Z1056,(R u44 (R u43 Z2227 43) 44),Z3331⟩,⟨Z460,(R u121 Z1270 121),(R u44 Z2442 44),Z3715⟩,⟨(R Z676 u30 30),Z1499,(R u114 Z2687 114),Z3919⟩,⟨Z875,(R u101 Z1892 101),(R u121 Z2942 121),Z4007⟩⟩,⟨⟨⟨Z293,Z4165,Z293,Z293⟩,Z1120,(R u37 Z2278 37),Z3449⟩,⟨Z485,Z1326,(R Z2511 u50 50),Z3827⟩,⟨(R u7 Z716 7),Z1590,Z2753,Z3943⟩,⟨(R u114 Z906 114),(R u101 Z1939 101),(R (R Z3102 u108 108) u122 122),Z4031⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4060,(R u65 Z62 65),(R u65 Z62 65)⟩,Z961,(R Z2060 u120 120),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨(R u71 Z365 71),(R u71 Z1174 71),Z2349,Z3563⟩,⟨Z574,Z1390,Z2610,Z3876⟩,⟨(R u32 Z777 32),(R u114 Z1750 114),Z2845,Z3969⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4099,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1017,(R (R Z2164 u108 108) u122 122),Z3302⟩,⟨Z436,(R (R Z1232 u96 96) u120 120),Z2374,Z3616⟩,⟨Z631,(R Z1446 u96 96),Z2656,Z3901⟩,⟨(R u1 Z823 1),(R Z1865 u108 108),(R u57 Z2925 57),Z3990⟩⟩,⟨⟨⟨Z187,Z4127,Z187,Z187⟩,Z1064,(R u44 (R u43 Z2231 43) 44),Z3341⟩,⟨Z470,(R u121 Z1277 121),(R Z2459 u64 64),Z3756⟩,⟨Z690,Z1534,(R Z2698 u120 120),Z3925⟩,⟨(R Z887 u50 50),(R u101 Z1899 101),(R u121 Z3027 121),Z4014⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1126,(R u101 Z2311 101),Z3488⟩,⟨Z491,(R Z1337 u122 122),(R u121 Z2525 121),Z3832⟩,⟨(R u71 Z733 71),(R u32 (R (R (R Z1627 u28 28) u30 30) u31 31) 32),(R u56 Z2767 56),Z3948⟩,⟨(R u114 Z910 114),(R u37 (R u7 Z1971 7) 37),(R u57 Z3110 57),Z4037⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4043,(R u65 Z22 65),(R u65 Z22 65)⟩,Z924,(R u101 (R u71 Z1999 71) 101),(R u63 (R u57 Z3118 57) 63)⟩,⟨(R u71 Z327 71),(R u7 Z1139 7),Z2329,Z3508⟩,⟨(R u43 Z509 43),(R (R (R Z1363 u28 28) u31 31) u59 59),(R u114 Z2579 114),Z3858⟩,⟨(R u71 Z745 71),(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64),Z2788,Z3955⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4082,(R u65 Z67 65),(R u65 Z67 65)⟩,Z971,(R u57 (R u43 Z2080 43) 57),Z3204⟩,⟨(R u71 Z370 71),(R u56 (R u32 Z1191 32) 56),Z2361,Z3572⟩,⟨(R Z594 u108 108),Z1423,Z2627,Z3882⟩,⟨Z791,Z1756,(R u56 Z2863 56),Z3977⟩⟩,⟨⟨⟨Z157,Z4107,Z157,Z157⟩,Z1022,(R u44 (R u43 Z2177 43) 44),Z3319⟩,⟨Z450,(R u57 Z1244 57),(R u63 (R u43 Z2388 43) 63),Z3663⟩,⟨Z652,Z1475,Z2667,Z3906⟩,⟨(R u65 Z849 65),(R Z1870 u108 108),(R u121 Z2935 121),Z3999⟩⟩,⟨⟨⟨Z261,Z4137,Z261,Z261⟩,Z1089,(R u44 Z2237 44),Z3388⟩,⟨Z478,(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z2482 u108 108),Z3773⟩,⟨Z701,Z1545,Z2722,Z3934⟩,⟨(R u114 Z897 114),(R u37 Z1913 37),Z3083,Z4021⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4051,(R u65 Z31 65),(R u65 Z31 65)⟩,Z943,(R u56 Z2025 56),(R u121 Z3149 121)⟩,⟨(R u71 Z332 71),(R u71 Z1161 71),Z2339,Z3519⟩,⟨Z525,Z1369,(R (R u114 Z2588 114) u122 122),Z3862⟩,⟨(R u32 Z761 32),(R u101 (R u65 Z1692 65) 101),Z2799,Z3961⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4086,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z995 u28 28),Z2117,(R Z3209 u122 122)⟩,⟨(R u1 Z392 1),(R u56 (R u32 Z1197 32) 56),Z2367,Z3579⟩,⟨(R Z598 u108 108),Z1430,Z2644,Z3886⟩,⟨Z802,(R Z1813 u107 107),(R (R u56 Z2880 56) u64 64),Z3982⟩⟩,⟨⟨⟨Z179,Z4114,Z179,Z179⟩,(R Z1049 u5 5),(R u44 (R u43 Z2224 43) 44),Z3325⟩,⟨Z457,(R u57 Z1251 57),(R (R Z2434 u107 107) u127 127),Z3670⟩,⟨Z663,Z1495,Z2681,Z3914⟩,⟨Z865,(R u101 Z1889 101),(R u121 Z2939 121),Z4004⟩⟩,⟨⟨⟨Z287,Z4151,Z287,Z287⟩,(R Z1102 u30 30),(R u44 Z2242 44),Z3443⟩,⟨Z482,(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z2487 u108 108),Z3801⟩,⟨(R u7 Z707 7),(R Z1549 u96 96),(R u101 Z2740 101),Z3940⟩,⟨(R u114 Z903 114),(R u101 Z1936 101),(R (R Z3099 u108 108) u122 122),Z4025⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4055,(R u1 Z43 1),(R u1 Z43 1)⟩,Z948,(R u56 Z2031 56),(R (R Z3179 u58 58) u64 64)⟩,⟨Z360,(R u71 Z1169 71),Z2346,Z3527⟩,⟨(R u44 Z559 44),Z1384,(R (R u114 Z2593 114) u122 122),Z3873⟩,⟨(R u32 Z772 32),Z1712,(R u63 (R u56 Z2811 56) 63),Z3966⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4094,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1004,Z2148,(R (R u63 (R (R Z3233 u31 31) u59 59) 63) u64 64)⟩,⟨(R u65 Z421 65),Z1209,Z2371,Z3613⟩,⟨(R Z621 u5 5),Z1440,(R u56 Z2653 56),Z3898⟩,⟨Z811,(R u44 Z1829 44),(R (R u56 Z2885 56) u64 64),Z3987⟩⟩,⟨⟨⟨Z184,Z4122,Z184,Z184⟩,Z1058,(R u44 (R u43 Z2228 43) 44),Z3333⟩,⟨Z462,(R u121 Z1271 121),(R u44 Z2448 44),Z3719⟩,⟨(R Z678 u30 30),Z1531,(R u114 Z2688 114),Z3920⟩,⟨Z876,(R u101 Z1895 101),(R u121 Z2943 121),Z4008⟩⟩,⟨⟨(R Z295 u69 69),Z1121,(R u37 Z2285 37),Z3452⟩,⟨Z486,Z1328,(R u121 (R u114 Z2516 114) 121),Z3828⟩,⟨(R u7 Z720 7),Z1591,(R u56 Z2755 56),Z3944⟩,⟨Z907,(R u101 Z1941 101),(R (R Z3104 u108 108) u122 122),Z4032⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4062,(R u65 Z63 65),(R u65 Z63 65)⟩,Z964,(R Z2061 u120 120),Z3186⟩,⟨(R u71 Z366 71),(R u71 Z1175 71),Z2351,Z3564⟩,⟨Z578,Z1391,(R Z2615 u59 59),Z3877⟩,⟨(R u32 Z778 32),(R u114 Z1752 114),(R (R Z2853 u120 120) u127 127),Z3970⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4100,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1018,(R (R Z2166 u108 108) u122 122),(R (R (R Z3312 u96 96) u120 120) u127 127)⟩,⟨Z440,(R (R Z1234 u96 96) u120 120),Z2375,Z3617⟩,⟨Z635,Z1447,Z2657,Z3902⟩,⟨(R u1 Z827 1),(R Z1866 u108 108),(R u57 Z2926 57),Z3992⟩⟩,⟨⟨⟨Z188,Z4128,Z188,Z188⟩,Z1067,(R u44 (R u43 Z2232 43) 44),Z3382⟩,⟨Z472,(R u121 Z1279 121),Z2469,Z3762⟩,⟨Z691,Z1535,Z2700,Z3926⟩,⟨Z891,(R u101 Z1901 101),(R u121 Z3029 121),Z4015⟩⟩,⟨⟨(R u71 Z319 71),Z1127,(R u101 Z2313 101),Z3500⟩,⟨Z493,(R Z1338 u122 122),(R u121 Z2529 121),Z3833⟩,⟨(R u71 Z736 71),(R (R u32 (R (R (R Z1628 u28 28) u30 30) u31 31) 32) u64 64),(R u56 Z2768 56),Z3949⟩,⟨Z911,(R u37 (R u7 Z1973 7) 37),(R u57 Z3111 57),Z4038⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478241 ok2478241)
