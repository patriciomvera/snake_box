import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2157844 : Store4 := (node (node (node (node (node (lf 548899) (lf 1417261) (lf 57731139018789) (lf 10469802012)) (node (lf 927837191354318982) (lf 12752183462) (lf 1958111) (lf 548928)) (node (lf 84628054252200188107210760) (lf 98530627489893313900199942) (lf 3326271) (lf 84628054252200188107210760)) (node (lf 2617548835) (lf 12544200348022960848916) (lf 3441021) (lf 2617548835))) (node (node (lf 1409392645) (lf 4228259887) (lf 7047274597) (lf 126455112319016)) (node (lf 10134659219) (lf 105015911211163) (lf 3547567) (lf 14362894422)) (node (lf 1286173) (lf 1679555) (lf 3244363) (lf 1286173)) (node (lf 55528894341157) (lf 48934106603545) (lf 12482723847) (lf 55528894341157))) (node (node (lf 1122439) (lf 4362477615) (lf 7449927727) (lf 1597492)) (node (lf 46732801187861) (lf 11732412989545260630046) (lf 3424537) (lf 14362992726)) (node (lf 2214846491) (lf 14832738445) (lf 3318163) (lf 2214846491)) (node (lf 127005338443943) (lf 6510321749) (lf 819207) (lf 127005338443943))) (node (node (lf 110512261177481) (lf 3959840787) (lf 811091) (lf 12214501430)) (node (lf 100615985504407) (lf 1441187618644951072) (lf 3457325) (lf 15435874404)) (node (lf 1318945) (lf 101553310987325458780586000) (lf 3285391) (lf 1318945)) (node (lf 97318121824393) (lf 14967038111) (lf 10201235480) (lf 97318121824393)))) (node (node (node (lf 1335429) (lf 97318390292645) (lf 1603336999258325028) (lf 100066832859176)) (node (lf 3288473609) (lf 31339772813353) (lf 3162371) (lf 1695808)) (node (lf 720660063086346376) (lf 8486430125394151096454) (lf 3440961) (lf 720660063086346376)) (node (lf 11476967587) (lf 103367511432038939215151174) (lf 3383707) (lf 11476967587))) (node (node (lf 10000343173) (lf 7449468967) (lf 7047274537) (lf 11543273516)) (node (lf 1220629) (lf 104466155389082) (lf 3195149) (lf 1597540)) (node (lf 88521223397517) (lf 1925327) (lf 3375445) (lf 88521223397517)) (node (lf 95119098552453) (lf 53332287332377) (lf 1105987) (lf 95119098552453))) (node (node (lf 1122313) (lf 4362477609) (lf 202317522337872) (lf 688180)) (node (lf 83572884127876) (lf 12819325103) (lf 3244315) (lf 1695844)) (node (lf 4228112407) (lf 647239) (lf 3490145) (lf 4228112407)) (node (lf 127005875364007) (lf 6241820749) (lf 85772107743256) (lf 127005875364007))) (node (node (lf 95117487743109) (lf 11363446580124630417428) (lf 7986798679) (lf 126456051843126)) (node (lf 118209782145171) (lf 811075) (lf 3424565) (lf 118209782145171)) (node (lf 35736342732825) (lf 5839167571) (lf 3457393) (lf 35736342732825)) (node (lf 92919873962120) (lf 53332287299617) (lf 126454038577176) (lf 92919873962120)))) (node (node (node (lf 1335443) (lf 6936768500368374268044) (lf 108203214782563847118798886) (lf 13087604776)) (node (lf 11879456905) (lf 31339772715033) (lf 3252619) (lf 819264)) (node (lf 87971199090824) (lf 114362699792580) (lf 3178821) (lf 87971199090824)) (node (lf 55528088969251) (lf 122609976533143) (lf 10470088732) (lf 55528088969251))) (node (node (lf 13221666949) (lf 12819243183) (lf 7047028777) (lf 117659287601196)) (node (lf 46731190509587) (lf 12684984476) (lf 3211535) (lf 13893173320)) (node (lf 121506572230797) (lf 5436448837) (lf 3490133) (lf 121506572230797)) (node (lf 56628540153895) (lf 6107586587) (lf 1105999) (lf 56628540153895))) (node (node (lf 79791760605864921497911300) (lf 97318457409680) (lf 202317119488048) (lf 15435874356)) (node (lf 30238650343447) (lf 35738356228145) (lf 3178789) (lf 786516)) (node (lf 12819112095) (lf 1695943) (lf 3391845) (lf 12819112095)) (node (lf 1384489) (lf 14832844956) (lf 100065759117336) (lf 1384489))) (node (node (lf 112711552966797) (lf 65425170161687) (lf 1007707) (lf 109963645616186)) (node (lf 7896026205551422750854) (lf 55531042054213) (lf 3359031) (lf 7896026205551422750854)) (node (lf 53328528744465) (lf 51132995624981) (lf 3424627) (lf 53328528744465)) (node (lf 32438747488291) (lf 12986944728738332016672) (lf 10469507100) (lf 32438747488291)))) (node (node (node (lf 1089541) (lf 8707709976289488437388) (lf 15973802182) (lf 11274977320)) (node (lf 14027202705) (lf 35737953443865) (lf 3350935) (lf 1695939)) (node (lf 102815008792731) (lf 630851) (lf 3342663) (lf 102815008792731)) (node (lf 29139809902597) (lf 14430027926) (lf 425991) (lf 29139809902597))) (node (node (lf 73735) (lf 12819226791) (lf 130857723322538) (lf 12214255668)) (node (lf 29138736029701) (lf 35738356244511) (lf 3326223) (lf 13422592072)) (node (lf 8117414157133615939724) (lf 15906513101) (lf 3490135) (lf 8117414157133615939724)) (node (lf 88859811084653856798556166) (lf 1810525) (lf 14362001415) (lf 88859811084653856798556166))) (node (node (lf 110511187370117) (lf 3557187619) (lf 974899) (lf 13087719478)) (node (lf 84023517546408279781031942) (lf 1441187619047669808) (lf 3457321) (lf 14362116182)) (node (lf 14966579355) (lf 6510223437) (lf 3539301) (lf 14966579355)) (node (lf 89464347826477860678582308) (lf 53332690001951) (lf 13087473688) (lf 89464347826477860678582308))) (node (node (lf 1433745) (lf 93696104703966975552176150) (lf 3113082) (lf 117660227125306)) (node (lf 31338296188949) (lf 112713432342661) (lf 3522871) (lf 31338296188949)) (node (lf 87046200935750735069642768) (lf 51132995510293) (lf 3219847) (lf 87046200935750735069642768)) (node (lf 102815948431523) (lf 6778806307) (lf 13892812828) (lf 102815948431523))))) (node (node (node (node (lf 9518817198302440767492) (lf 1351106279510458404) (lf 1603338648727339076) (lf 126454307012636)) (node (lf 1187857) (lf 12752183446) (lf 1958079) (lf 1597504)) (node (lf 84628054252200188107194376) (lf 98531217785703672605851654) (lf 3350935) (lf 84628054252200188107194376)) (node (lf 2885984291) (lf 12544200349672429617172) (lf 3473789) (lf 2885984291))) (node (node (lf 2483134469) (lf 7449485359) (lf 57731273498697) (lf 11543150636)) (node (lf 10403094675) (lf 104466222637226) (lf 3178761) (lf 786499)) (node (lf 51129505521685) (lf 1794253) (lf 3260747) (lf 51129505521685)) (node (lf 55528894275589) (lf 53332287348809) (lf 12483354682) (lf 55528894275589))) (node (node (lf 1237127) (lf 35737416605737) (lf 16040943847) (lf 13422362676)) (node (lf 46732801122309) (lf 105015911309487) (lf 3490073) (lf 786511)) (node (lf 2214846487) (lf 8707854109071898083468) (lf 3342687) (lf 2214846487)) (node (lf 127005875314855) (lf 53332555767837) (lf 1106020) (lf 127005875314855))) (node (node (lf 110512261243017) (lf 31339638464533) (lf 811059) (lf 117659958689846)) (node (lf 118208171548823) (lf 565315) (lf 3522861) (lf 118208171548823)) (node (lf 35736342749213) (lf 114912724066449) (lf 3375473) (lf 35736342749213)) (node (lf 792726454291169416) (lf 1004422578034032798) (lf 117657945423896) (lf 792726454291169416)))) (node (node (node (lf 1597573) (lf 103915728511147) (lf 1603338648727093284) (lf 102265856147496)) (node (lf 3288604689) (lf 31339772813337) (lf 3187075) (lf 688192)) (node (lf 87971199107220) (lf 8486466157489704943750) (lf 3473729) (lf 87971199107220)) (node (lf 93469629776035) (lf 103367511432038939215151126) (lf 10200743943) (lf 93469629776035))) (node (node (lf 11074084997) (lf 7449600047) (lf 7047258185) (lf 109962706092076)) (node (lf 29138736029715) (lf 103916399599773) (lf 3244301) (lf 15435874371)) (node (lf 103914654638235) (lf 1794243) (lf 3391829) (lf 103914654638235)) (node (lf 94569074278532) (lf 48933972287513) (lf 13422362631) (lf 94569074278532))) (node (node (lf 40133852209157) (lf 4362477585) (lf 202317522337840) (lf 14362001460)) (node (lf 85771907383428) (lf 12819325087) (lf 3277083) (lf 15435874383)) (node (lf 6375858207) (lf 778319) (lf 3514795) (lf 6375858207)) (node (lf 8486285992611741450374) (lf 6241820701) (lf 92369177608216) (lf 8486285992611741450374))) (node (node (lf 95118293082253) (lf 1387137825643986964) (lf 7986798647) (lf 12482773050)) (node (lf 118209782210711) (lf 1614019) (lf 3473717) (lf 118209782210711)) (node (lf 35736342732817) (lf 6107603027) (lf 3482023) (lf 35736342732817)) (node (lf 96768366002312) (lf 12986944728738600517712) (lf 92369446043676) (lf 96768366002312)))) (node (node (node (lf 1597587) (lf 8707709976289488486564) (lf 108203214755541699262988326) (lf 109962437656616)) (node (lf 14026940553) (lf 35737953542185) (lf 3260675) (lf 15435874368)) (node (lf 1269787) (lf 110514207752328) (lf 3227973) (lf 1269787)) (node (lf 29140078338083) (lf 14899929286) (lf 11274616839) (lf 29140078338083))) (node (node (lf 13221798021) (lf 16040468655) (lf 1925227) (lf 11543511084)) (node (lf 46732801122323) (lf 1564735) (lf 3244303) (lf 13422461000)) (node (lf 6936696433977169445004) (lf 5167947789) (lf 3539285) (lf 6936696433977169445004)) (node (lf 56628003266595) (lf 14832853147) (lf 1695879) (lf 56628003266595))) (node (node (lf 92918464454789) (lf 97318457376912) (lf 1007735) (lf 102266795671606)) (node (lf 47832447000599) (lf 35738356228129) (lf 3309863) (lf 819284)) (node (lf 14966595743) (lf 1827023) (lf 3424613) (lf 14966595743)) (node (lf 26940786663461) (lf 14832730268) (lf 102264782405656) (lf 26940786663461))) (node (node (lf 385041) (lf 93694038668630720082395158) (lf 1007675) (lf 12482895930)) (node (lf 1253401) (lf 55531042086981) (lf 3408183) (lf 1253401)) (node (lf 53330676293657) (lf 46734814781461) (lf 3252619) (lf 53330676293657)) (node (lf 58827831861283) (lf 12986944727638820388896) (lf 10469531676) (lf 58827831861283)))) (node (node (node (lf 872488965) (lf 1433647) (lf 15973802150) (lf 117659019165736)) (node (lf 7674638256168252833928) (lf 11585104751532957909034) (lf 3449251) (lf 688195)) (node (lf 102814874558611) (lf 876611) (lf 3408201) (lf 102814874558611)) (node (lf 55528894308389) (lf 122060220711062) (lf 1105972) (lf 55528894308389))) (node (node (lf 188423) (lf 1450033) (lf 15906717900) (lf 12482723892)) (node (lf 46730922074117) (lf 35738356211759) (lf 3277079) (lf 126457259802696)) (node (lf 8117414155484147122316) (lf 14832738501) (lf 3539287) (lf 8117414155484147122316)) (node (lf 100616656707747) (lf 6510321755) (lf 14362402902) (lf 100616656707747))) (node (node (lf 110512261111941) (lf 3557187603) (lf 1007715) (lf 109963377180726)) (node (lf 87421443301523) (lf 1441187619047669792) (lf 3522857) (lf 126458199326806)) (node (lf 12819095703) (lf 6510223433) (lf 3359079) (lf 12819095703)) (node (lf 89464347790445215167578120) (lf 12913153249393756454942) (lf 109961363914776) (lf 89464347790445215167578120))) (node (node (lf 1695889) (lf 93696104730989123407757334) (lf 25502367836) (lf 12483035194)) (node (lf 48930482233365) (lf 112163408068740) (lf 3359035) (lf 48930482233365)) (node (lf 88521357631641) (lf 12544200349672429731908) (lf 3375485) (lf 88521357631641)) (node (lf 129205167038635) (lf 7181492323) (lf 10469670940) (lf 129205167038635))))) (node (node (node (node (lf 1106053) (lf 1351106279510458380) (lf 1603338648727339044) (lf 94569274638376)) (node (lf 2214731789) (lf 12282282134) (lf 1827007) (lf 13422362688)) (node (lf 88520954929289) (lf 127008023060679) (lf 3375425) (lf 88520954929289)) (node (lf 6644080675) (lf 1761367) (lf 3506557) (lf 6644080675))) (node (node (lf 2483200005) (lf 4228243499) (lf 57731273498665) (lf 100067101294636)) (node (lf 10403111059) (lf 104466222637210) (lf 3227913) (lf 1597536)) (node (lf 10478164982626875818004) (lf 1925325) (lf 3342667) (lf 10478164982626875818004)) (node (lf 88255274378863047984037892) (lf 53332287348761) (lf 524295) (lf 88255274378863047984037892))) (node (node (lf 1368199) (lf 4362477613) (lf 16040911023) (lf 647220)) (node (lf 86321931657363) (lf 105015911309471) (lf 3522841) (lf 1695840)) (node (lf 4228128799) (lf 1695823) (lf 3375457) (lf 4228128799)) (node (lf 100617059360931) (lf 6510321741) (lf 15435874311) (lf 100617059360931))) (node (node (lf 9887797112474236461060) (lf 1387139475112869924) (lf 679987) (lf 12214599734)) (node (lf 118209782161559) (lf 581699) (lf 3375413) (lf 118209782161559)) (node (lf 35736342749209) (lf 114912791199944) (lf 3408241) (lf 35736342749209)) (node (lf 96768366002340) (lf 53332689952801) (lf 10201333784) (lf 96768366002340)))) (node (node (node (lf 1204359) (lf 103915460059301) (lf 1892455) (lf 11274813480)) (node (lf 5436219409) (lf 35737953558569) (lf 3195139) (lf 14362001472)) (node (lf 84122707067016) (lf 1646665) (lf 3522881) (lf 84122707067016)) (node (lf 1351717) (lf 103367511405016791359471638) (lf 10201653272) (lf 1351717))) (node (node (lf 13221568645) (lf 11879702699) (lf 7047258153) (lf 13892943916)) (node (lf 46730922074131) (lf 12685099180) (lf 3326221) (lf 15436636262)) (node (lf 121506840682651) (lf 1925339) (lf 3424597) (lf 121506840682651)) (node (lf 1368103) (lf 53332287234073) (lf 13422878792) (lf 1368103))) (node (node (lf 40133852274697) (lf 97318524526761) (lf 202317522141232) (lf 786484)) (node (lf 1237015) (lf 12819292335) (lf 3522845) (lf 15436734566)) (node (lf 10805829787) (lf 909391) (lf 3539297) (lf 10805829787)) (node (lf 8486322024707362447494) (lf 6241755165) (lf 94568200896536) (lf 8486322024707362447494))) (node (node (lf 112711552868493) (lf 1387139475112755220) (lf 7986667575) (lf 12482797626)) (node (lf 6715326495144419672198) (lf 1630403) (lf 3506485) (lf 6715326495144419672198)) (node (lf 53330676293661) (lf 5704933395) (lf 3539313) (lf 53330676293661)) (node (lf 96768365985928) (lf 12986944728738600517664) (lf 10469408796) (lf 96768365985928)))) (node (node (node (lf 1597603) (lf 8707709976289488486540) (lf 108203214782563297027211302) (lf 11274936360)) (node (lf 11879587985) (lf 35737953542169) (lf 3285391) (lf 13422362691)) (node (lf 32437539397651) (lf 114362699792520) (lf 3211591) (lf 32437539397651)) (node (lf 55528894275619) (lf 122060220711062) (lf 11275395112) (lf 55528894275619))) (node (node (lf 7231862348606289805445) (lf 12819226795) (lf 13355992209000575549482) (lf 11543543852)) (node (lf 29139004497941) (lf 35738356244535) (lf 3260687) (lf 117661166649416)) (node (lf 8117288054694580748428) (lf 14027432133) (lf 3359063) (lf 8117288054694580748428)) (node (lf 56628540137507) (lf 14967070875) (lf 688135) (lf 56628540137507))) (node (node (lf 110510650499205) (lf 3691421747) (lf 974947) (lf 12214337590)) (node (lf 47832447049751) (lf 35738356162593) (lf 3408169) (lf 15435874388)) (node (lf 10671579287) (lf 1958095) (lf 3457381) (lf 10671579287)) (node (lf 22542605918217) (lf 1826911) (lf 10201071640) (lf 22542605918217))) (node (node (lf 9961593105864873607174) (lf 93696104730989123407855654) (lf 8255266875) (lf 13893058618)) (node (lf 31337759301653) (lf 55531042021381) (lf 3424567) (lf 31337759301653)) (node (lf 53330676293649) (lf 51133264076821) (lf 3449251) (lf 53330676293649)) (node (lf 10994736881380318601250) (lf 6913040483) (lf 13087506460) (lf 10994736881380318601250)))) (node (node (node (lf 1409359877) (lf 3288719403) (lf 15503769766) (lf 11275075624)) (node (lf 1543675923) (lf 11585104751532957909018) (lf 3482023) (lf 1597524)) (node (lf 120409073885339) (lf 12175328519692063703106) (lf 3162443) (lf 120409073885339)) (node (lf 55528088969221) (lf 53332287348821) (lf 12214255623) (lf 55528088969221))) (node (node (lf 319495) (lf 35737416622121) (lf 1957999) (lf 524340)) (node (lf 46732801155093) (lf 35738356211743) (lf 3375385) (lf 688207)) (node (lf 8117414157133615890572) (lf 15906480325) (lf 3211615) (lf 8117414157133615890572)) (node (lf 127004935774371) (lf 6241869909) (lf 786439) (lf 127004935774371))) (node (node (lf 92919001391241) (lf 3691405331) (lf 1007699) (lf 12214460470)) (node (lf 100615582834835) (lf 1441187619047604256) (lf 3195179) (lf 819296)) (node (lf 14966579351) (lf 5436416017) (lf 3408231) (lf 14966579351)) (node (lf 89464347826477860678582280) (lf 12913148743045081579550) (lf 10201194520) (lf 89464347826477860678582280))) (node (node (lf 1433759) (lf 105015642742935) (lf 25502367836) (lf 12483067962)) (node (lf 84628054252200188107210772) (lf 1630279) (lf 3391803) (lf 84628054252200188107210772)) (node (lf 88521223381137) (lf 12544200349672429731860) (lf 3391869) (lf 88521223381137)) (node (lf 1053937981860438178) (lf 6913024035) (lf 117658213859356) (lf 1053937981860438178))))) (node (node (node (node (lf 1204357) (lf 1351106279510409228) (lf 13134550210374361710628) (lf 11274715176)) (node (lf 2214731785) (lf 35737953558581) (lf 15973728446) (lf 647232)) (node (lf 88520954912905) (lf 7896134315035445444742) (lf 3408193) (lf 88520954912905)) (node (lf 11208532131) (lf 65427317907479) (lf 3539325) (lf 11208532131))) (node (node (lf 4630683653) (lf 4228243495) (lf 7047274569) (lf 11543248940)) (node (lf 84672462880915) (lf 103366643761306) (lf 3178765) (lf 819267)) (node (lf 10478164982626875768844) (lf 1794255) (lf 3178833) (lf 10478164982626875768844)) (node (lf 95119098552483) (lf 53332287332425) (lf 1105984) (lf 95119098552483))) (node (node (lf 1630343) (lf 35737416572945) (lf 1076488969238724782) (lf 1695796)) (node (lf 86321931657349) (lf 12819325111) (lf 3195163) (lf 819279)) (node (lf 4228112411) (lf 663631) (lf 3408225) (lf 4228112411)) (node (lf 127005875298467) (lf 6510321693) (lf 15436144742) (lf 127005875298467))) (node (node (lf 9887797121270329483268) (lf 1387139475112869908) (lf 13651140118577370775602) (lf 12214632502)) (node (lf 100615985488019) (lf 680003) (lf 3391797) (lf 100615985488019)) (node (lf 53330676293663) (lf 114912791199888) (lf 3441009) (lf 53330676293663)) (node (lf 792726454291169416) (lf 53332555800657) (lf 10201366552) (lf 792726454291169416)))) (node (node (node (lf 1335431) (lf 130303739125925) (lf 108203214782563847118798918) (lf 11274838056)) (node (lf 10805715081) (lf 35737953558553) (lf 3227907) (lf 786496)) (node (lf 87971199107208) (lf 99135754527527676485877828) (lf 3547567) (lf 87971199107208)) (node (lf 29139809902627) (lf 103367511432038389123694614) (lf 10469212167) (lf 29139809902627))) (node (node (lf 11074183301) (lf 11879702695) (lf 57731139051561) (lf 11543412780)) (node (lf 29139004465171) (lf 12685099164) (lf 3162383) (lf 13422420040)) (node (lf 103914386186389) (lf 1053962173398220994) (lf 3473749) (lf 103914386186389)) (node (lf 30239724216359) (lf 6376087579) (lf 1695751) (lf 30239724216359))) (node (node (lf 79791760533807327459983364) (lf 97318390276241) (lf 1657385142991847472) (lf 819252)) (node (lf 30238247673875) (lf 12819292319) (lf 3178785) (lf 14362001492)) (node (lf 10805829783) (lf 1712335) (lf 3375461) (lf 10805829783)) (node (lf 8486322024707295297670) (lf 14832845004) (lf 10200973336) (lf 8486322024707295297670))) (node (node (lf 95118293049477) (lf 1499191) (lf 1007723) (lf 13087752250)) (node (lf 7895918115861830975622) (lf 1613893) (lf 3522869) (lf 7895918115861830975622)) (node (lf 35736342700049) (lf 6107619411) (lf 3359091) (lf 35736342700049)) (node (lf 1400875) (lf 12986944728738600452128) (lf 100066027552796) (lf 1400875)))) (node (node (node (lf 873787397950718084) (lf 8707709974640019669132) (lf 131407143297191) (lf 13892911144)) (node (lf 14027071633) (lf 31339638497305) (lf 3326211) (lf 1695811)) (node (lf 10404368998033204142098) (lf 114362699776136) (lf 3227975) (lf 10404368998033204142098)) (node (lf 29140078370853) (lf 14899929238) (lf 11543085063) (lf 29140078370853))) (node (node (lf 1105927) (lf 16040452267) (lf 16040943787) (lf 126455380754476)) (node (lf 46731190542357) (lf 35738356244527) (lf 3293455) (lf 13422559304)) (node (lf 8117414157133615939732) (lf 14832771277) (lf 3408215) (lf 8117414157133615939732)) (node (lf 56628540203047) (lf 122060556427418) (lf 1106004) (lf 56628540203047))) (node (node (lf 92919001325701) (lf 3959857203) (lf 974931) (lf 12214362166)) (node (lf 84022336846697872777953286) (lf 35737953509409) (lf 3424553) (lf 14362083414)) (node (lf 12819095707) (lf 1712209) (lf 3506533) (lf 12819095707)) (node (lf 89462576903014139050622984) (lf 53332690034775) (lf 10201096216) (lf 89462576903014139050622984))) (node (node (lf 1302673) (lf 93696104730989123407855638) (lf 25502367836) (lf 12482936890)) (node (lf 31338296188951) (lf 97926681079912863791333380) (lf 3506487) (lf 31338296188951)) (node (lf 87045020344130017658339344) (lf 48933972254741) (lf 3187075) (lf 87045020344130017658339344)) (node (lf 102816082665643) (lf 7181475939) (lf 109961632350236) (lf 102816082665643)))) (node (node (node (lf 2483101701) (lf 3288719399) (lf 130857387475110) (lf 11275108392)) (node (lf 1812111379) (lf 11585104749883086422042) (lf 3514795) (lf 14362001475)) (node (lf 981871590655615122) (lf 1695949) (lf 3195211) (lf 981871590655615122)) (node (lf 29140078338053) (lf 48934106603593) (lf 12214919222) (lf 29140078338053))) (node (node (lf 581639) (lf 3288719401) (lf 7449960551) (lf 548916)) (node (lf 29139004465157) (lf 11732417495893935505438) (lf 3408153) (lf 1695828)) (node (lf 1302559) (lf 15906611405) (lf 3277151) (lf 1302559)) (node (lf 100617059377319) (lf 6241869853) (lf 1106016) (lf 100617059377319))) (node (node (lf 110511187435657) (lf 3959840803) (lf 1007667) (lf 13893025846)) (node (lf 118207768879251) (lf 11806208975238511067168) (lf 3440941) (lf 15435874400)) (node (lf 14966841503) (lf 6510223377) (lf 3359083) (lf 14966841503)) (node (lf 89464347826477860678565896) (lf 14967070935) (lf 13892780056) (lf 89464347826477860678565896))) (node (node (lf 1695903) (lf 104465886920854) (lf 3113052) (lf 126456320278586)) (node (lf 84628054252196339615170568) (lf 56630687899719) (lf 3277119) (lf 84628054252196339615170568)) (node (lf 88521290514576) (lf 12544182333624451366932) (lf 3416479) (lf 88521290514576)) (node (lf 1053944579064422562) (lf 55531981545509) (lf 10469769244) (lf 1053944579064422562))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b8e143828f0b9d 0x1042372c24505b1 0xdea373c1b70882 0x19c433e867705e2) (w 0x139e2bf84e68dd3 0x1482375c49b09d1 0x1bb618e848f0ae6 0x15fc29546ef8006)) (q (w 0x1436250850c8de3 0x1552379c25504cd 0x1bde27586f58ad6 0x124424746f9880a) (w 0x12ac248c003091f 0x49c0928067022a 0x12342bc84b0822b 0x142237dc00300ea))) (q (q (w 0x162427846fd8aea 0x156a37fc50509e3 0x15fc2be47018b12 0xb6c382c5070e07) (w 0x8540c481fe8e0f 0x95c13341898432 0x1c2624f853083ff 0x992385c6eb0b01)) (q (w 0x684132470d8336 0x1c460cb82648e1f 0x126603a84990971 0x128a25cc06b0431) (w 0x1d402884af0aee 0x1c4e2b784668947 0x13b238ac3cb08f5 0x10041bd47178e12)))) (q (q (q (w 0x126c274852d04ca 0x15ea38cc47f0b02 0x11ec2b7871b8b12 0x15fc25f456f88ce) (w 0x1c7e25084ee8e3b 0x13d2390c1c30839 0x29407644f58aea 0x128427c472382aa)) (q (w 0x1c9606e828289f3 0x151a393c7030ac9 0xfb4394c57d0afe 0x15262a585488e57) (w 0x147a396c70505c1 0x1d418e84b10af2 0x1cc62c485628e5f 0x168e33785a3002d))) (q (q (w 0x202337c5750aa5 0x5a399c5b70d7e 0x15e426e469d8d3a 0x1cd6273850689bb) (w 0x137e274857509bd 0x1072263c579098d 0xf1c0934737860a 0xc4c19a82fa8e73)) (q (w 0x61c0d5473b862a 0x15420d5c1ed03d6 0x1cfe2b2873d8afe 0x160c270c56b09c1) (w 0x133625084cc8e83 0x20224ec49d09d5 0x1d0e118815182a2 0x14ba3a2c54b0b09))))) (q (q (q (q (w 0xc4a3a3c5550ad6 0x5c3a4c2eb05da 0x1d360dd82848e97 0x11ea3a7c56b0b05) (w 0x11ea3a8c38108ba 0x8bc0f4475388e6 0x1d5e18283988eab 0x9b23acc2cf0505)) (q (w 0xb823adc2e10e6a 0x6fc040475d8e6a 0x156e398855a8ebf 0x7b2398c3c107e5) (w 0xa0a3b0c1eb030e 0x9340404763858e 0x46416282a48ecb 0x1d9e0fc82a6858b))) (q (q (w 0x1da616482cb0101 0xc723b5c2c30545 0x1cfc228476d8a3e 0x29e08d80a68edf) (w 0x2023b5c1f70ed5 0x11ea162c76b058a 0xa1c3ad477188be 0x5fe0a7817e8ee7)) (q (w 0x127c2c085310ea1 0x126e27484ed0936 0x160424fc5750a59 0x11ec38282dc8a5b) (w 0x101c37b82648ea3 0xe2a3bac45b08be 0x15d42c0477786d2 0x1dee38584788ef3)))) (q (q (q (w 0x11423bec25704d6 0x10123bfc24b06be 0x95c132478187ea 0x1e1607287568f07) (w 0x122e245851d0639 0x8ce04a82330101 0x20238dc71b09f5 0x13fa0a9c153012a)) (q (w 0xb0427fc4b50ac2 0x162429a478780ea 0x1e2e05e826c8f13 0x19428e8577094d) (w 0x14761ac835f063a 0x1e360b9872d08f1 0x1e3e21281b103b1 0x10143c8c45b08f1))) (q (q (w 0x15462a8857d0f27 0x1e5601d803d04f1 0xad423c870505b1 0x6c413a479788e6) (w 0x394142479988d6 0x1e7612b87108f37 0x130a37ec6fd0981 0x1254291479f8a96)) (q (w 0x86c03a4495863a 0xa02291c4b10102 0x2f41bf47a18376 0x1e9607282828f47) (w 0xe0a3d3c2b30501 0x3f23d4c3a705e2 0x102a3d5c3a902e6 0xe623d6c2f10856)))))) (q (q (q (q (q (w 0xfd420147af81ca 0x1ece39e84d48f63 0xc7238ec71d0a55 0xd6c1f945218a42) (w 0x135e2ba84d68f6b 0x4323dbc1c30501 0x12c403a47b981ca 0x128625084c48963)) (q (w 0x130a260c5750981 0x1d3c2aa44c38e8a 0x100a2aac477098b 0x11b413b4745898a) (w 0x1c9c228474f81a6 0xdf23dec4790f77 0x13623dfc47d0a5a 0x11941be449d893a))) (q (q (w 0x1ec23e0c26909b3 0x33c37d47b185e2 0x95413247c381a2 0x1f1e22e837c8f8b) (w 0x1bba3e4c3c106f9 0x18c18947cb887e 0xdfc3a384028f9b 0x1d1e1b4839f05e2)) (q (w 0x11f43e7c4c50809 0x11ea3e8c45f08c6 0x1f4e3e4852d8a5a 0xa14141823902a1) (w 0x1f5612a827882a3 0x9543ebc0bd04cd 0x15462bf85508fb3 0x10943c787b30809)))) (q (q (q (w 0x10b40ef442587ea 0x1bfc16d41df8336 0x1496292831c8f67 0x99c3edc71706f9) (w 0x1f7e2c2847e8fbb 0xdec3f0c5310a96 0x1a2c1b4839d0782 0xf042be847e8fc7)) (q (w 0x1f9e03183168fcb 0x76a252c5730949 0x106c18b81ad0092 0x154c20283f50d26) (w 0x66c23f85810aea 0x2f42ea87e70c1a 0x1f843e441db8d0a 0xd5c21e81db0fd3))) (q (q (w 0x13542b284510896 0xf0411d87e50afe 0xf0405e87e883b7 0x43c066838c8fd7) (w 0xfcc23b816108a6 0x152c29a85470b0a 0x14ac29885890afe 0x8bc20d45358a52)) (q (w 0x17c40bd80810466 0x1f2405480c10222 0xd5c04c82fd0a6a 0x17543f387cd00c6) (w 0x10b4349860d0fd6 0xf0434281db0842 0x1a241788369073a 0x18f43f182ef0b4e))))) (q (q (q (q (w 0xdea0edc68f0d16 0x14d62bf82ef0a56 0x3fa0edc1db0d21 0x70c024865501a6) (w 0x9a40c681e503da 0x1614276847708be 0x14c42bf854b097e 0xda405e87c90a56)) (q (w 0x95438c452b8782 0x18c0f581c30caa 0xf041b4852b0baa 0xaac06381aa8a57) (w 0x4640bd82a50222 0x28407847e38596 0x2040be810f0222 0x1c2c13547e38fc6))) (q (q (w 0x1fb6060847f0fd7 0x4442a3816107e5 0x1df42be80a90afe 0x1f8c33584730ea6) (w 0x195412a87ed0be2 0x7ac0c681c30382 0x169c344806303da 0x120c140457d8782)) (q (w 0x19543f1c1c30836 0x14ac2be85d50516 0x10b434986850c1a 0x14ae1c284210856) (w 0x1fa405e80c102ed 0x1d42578577099e 0x11441ec82230116 0x15941f583f30892)))) (q (q (q (w 0x14ac3f2857f0a8e 0x1a440ed86870b4a 0x18f434783c106d2 0xe7434541778d16) (w 0xbbc3f385d483b7 0xf043e4837b017a 0x10b430687e10447 0xf041b4863d03b6)) (q (w 0xf043ef452b8d16 0x15e40bd85228afb 0xf64066851f0216 0x11bc1c4838d063a) (w 0x1bb218ec45308e2 0xfe41c4800307ae 0x154c202845507ee 0xc7423b85810aea))) (q (q (w 0xc5c0cd82fd00be 0x18342ea85f10622 0x2cc06180c105de 0xdec11180a9017a) (w 0x15f42a585310f92 0x14ac3f2857f0a6e 0x1a2c31e83690782 0x1a2434386810b4a)) (q (w 0xd641ab81db0b4e 0x88e1ad868506be 0x5da18ec5730a25 0x1a3c0ed86910446) (w 0x1ac0be813c82ef 0xdbc1eb838883b7 0x144e12b826a8447 0x69c0de81f90315))))))) (q (q (q (q (q (q (w 0x69c0fc82108a3f 0x14ae21b81fc8a47 0x11ea298c2ef062d 0x99c274c4e90ef2) (w 0xf4c19183d08aa7 0x704222841a87a3 0x11161ad845087a7 0x11fa2bec3690719)) (q (w 0x39408746ed8b02 0xb3416780808ef3 0x1c4612a87108fbf 0x1d7a3f0c0c70221) (w 0x1d7e141828101c2 0x107e1aa8351083d 0xe5a3f2c36906f9 0xdcc20347ed81be))) (q (q (w 0x12740ec440788c2 0xbac17d449d84d2 0x954277826685f7 0x1ac09944ef8a1e) (w 0x1fc612a87988fdf 0x12d23f9c33706cd 0x13fc03a44b58ac2 0x3042a942bf857e)) (q (w 0x12bc2bb84ce89ff 0x101c1bd44cf80ea 0x154e0fd82a2880f 0x11413f47f58556) (w 0x1fe604087f78086 0x8521cac0e50729 0x99a1a0c33f0682 0x2406544d989b2)))) (q (q (q (w 0x3ae07582828197 0x45c001848f0991 0xdea264c0c3091f 0x7e415147fb85de) (w 0x1c4e2c487128ffb 0x694244857709a1 0x3a414141a58006 0x134623184048913)) (q (w 0x13ea3a1c0950e85 0x14c0f144fb8b12 0x123624680028fff 0x96c12c81990921) (w 0x200e21e84869003 0x1d227fc3cb09fd 0xc143e644b5896a 0x201e1828418900b))) (q (q (w 0x1c8a404c7c708f5 0x8dc29547238086 0xc2617683088a57 0xc2a183c2ed060d) (w 0xd4c1f1430b85da 0x73e02281ce87c7 0x72a223c355088d 0x1140e641cb808a)) (q (w 0x3b602180ec839b 0x3ba078c04301e1 0xd3c1b240ef8086 0xd9e1a7836686cb) (w 0x8ca0a9c35302a5 0xb1c243423386aa 0x1fce1a787f29017 0xd8206cc03b01b1))))) (q (q (q (q (w 0xfc1804361868e 0xc0e01f83028603 0x142027c039009d 0xd2c1ed40518072) (w 0xf761a583dc87b7 0x6e217bc2e305ed 0xec06b41b9807a 0x5fe04b817e81af)) (q (w 0x128a373c46b0dcd 0x1d2439d44a38072 0x14761a3851c8e77 0xa3a4c03b0f85) (w 0x124c0014497892e 0x124e25980748007 0x1d2257c4af00e9 0x157c21a4075896e))) (q (q (w 0x119e2b88466886b 0x15a221ac5890869 0x152c29c44b38ad6 0x13f62bf84fc896f) (w 0x138a233c57508cd 0x143c26d44e38a1e 0x12be2bb84ae89b7 0x1232254c5790951)) (q (w 0x15e43b6448d8af2 0x145e2b985168a1f 0x1d2001c5610005 0x140c25640758a82) (w 0x14062818500895b 0x5a24bc503092d 0xc8400b42eb85d6 0xbb617680168643)))) (q (q (q (w 0x5a195c32b002d 0x184400b45038d32 0x150635480168a73 0x5a2a5c5f5002d) (w 0x1a8400b455f8d5a 0x15a632080168ac3 0x5a2b5c683002d 0x176400b45718cb2)) (q (w 0x5e35280168ae7 0xcba009c013065d 0x54197400b8016 0xc061728300802b) (w 0xc02172c2e50605 0xd2417243018692 0xc0e2d9850285cb 0xc1a184c3510611))) (q (q (w 0xd44185430786a2 0xbb602382ec8617 0x1502197c5950a71 0x16442a545038b86) (w 0x15062e3855e8a73 0x1a722a5c5bb0ac1 0x166c2b4455f8b6e 0x15a62d3856a8ac3)) (q (w 0x15ca2b5c59f0ae1 0x16fc00b45718b1a 0x15ce239877c802f 0x202162c2ab0589) (w 0x15d60fb81f90606 0x7ec00580130abd 0x9d22bbc6bf03f2 0x95413b457984aa)))))) (q (q (q (q (q (w 0x16261fc87128aff 0x26a2c8c3f70e25 0xb1c15145a780a6 0x96412d84908b6f) (w 0x176616382a88b77 0x15fc13384e709e5 0x28c15245f584aa 0x184608d82a48147)) (q (w 0x7e40d381bb0315 0x93c12687f88c83 0x110e22184388cb3 0x84225cc2ab0971) (w 0x3c2341c2ab00d6 0x1bea34cc155014a 0x40a34ec6150c1e 0x91422846a18dfa))) (q (q (w 0x5400985388d4b 0x5400985a28a73 0x1aa61ac872e8b47 0x54009800b0ad1) (w 0x1bf61b6837c8d5b 0x168a3b6c35708a1 0x145c17245a38016 0x8e40e5477d8926)) (q (w 0x112a0e5c283050a 0x1e2425e47c38e7e 0x5cc0b485fe897b 0x203e37a8404901b) (w 0x1d6a28dc73d0a35 0x1d740ff4811832e 0x14e600585389027 0x1012356c6890d59)))) (q (q (q (w 0xba4389481587ee 0x2f40ff481785ce 0x8f415b82d89033 0x206e19883f2847b) (w 0x20761a3834b07e1 0x144412f858905ed 0x1626292848b092e 0x207e0ec801f03b9)) (q (w 0x1012410c16d05b5 0x16ec29041918322 0x209618084129047 0x204a413c43f081d) (w 0xfe40c8482982de 0xb9c171837a8323 0x20ae0b782e085cf 0x1a8c397482d848e))) (q (q (w 0x63c246482f8b7a 0x1cba419c4b11063 0x11c41e481650456 0x11fc17082d908de) (w 0x1242416c82d08f2 0x104a41ac52107f2 0x50414e483788c2 0x20e623987148283)) (q (w 0x50615c814105b5 0x20b6124882d0895 0xdea417c6c3105d 0xe0a41dc581093e) (w 0x1e3241ec581093e 0x1cb423d483f8492 0x1cb623981730492 0x1cb2420c3a90f91))))) (q (q (q (q (w 0x1cc2396c2990782 0x5c61d4835f02e2 0x11da421c3a10fc9 0x20f61d483c1107a) (w 0xef4422c83b08f5 0x11841bd484786d6 0xbc421788498806 0x212e3858752885f)) (q (w 0x66c23c870b04c9 0x11e43938448909b 0x1bd42c18478909f 0x141c381847e90a3) (w 0x12c242ac2e110a7 0x160441648578576 0x139c37584b30a0e 0xa640cd878b09d6))) (q (q (w 0x2166393844a905b 0x51c03384a90961 0x20ca0a3c125024e 0x1f0c20148338332) (w 0x21760d1826890b7 0x1d6c170801f0d41 0x145418046a18172 0xda41b68413091a)) (q (w 0x584088441388ae 0x1f241f980a910bf 0x16042c2849f0a92 0x1c5c13348618782) (w 0x95405e828b0f92 0x59c16d48638752 0x1602433c2bd10cb 0x11cc329446788ce)))) (q (q (q (w 0xe2c25e80fc90d3 0x21ae38984e4897b 0x5a41be871d01f9 0x21b605e85f48e3b) (w 0x103a437c6f10a6d 0x954386440f8ab6 0xb8439a82668e1b 0x1e1a438c16d0182)) (q (w 0x11842044873844a 0x21de04c81ec90eb 0x192354c35f0d51 0xb82253c4af094e) (w 0xfc2257c54d0a1a 0xf0423f43f186b6 0x11fa43dc67710f3 0xb94111487d898a))) (q (q (w 0x88c3c2867890ff 0x19fc172857b0f12 0x19c428a852108ee 0x115422d83f505e6) (w 0x1eb440a848d0922 0x2cc2e984050816 0x19cc05e80c30336 0x6441e085a10cda)) (q (w 0x19da339c63b085a 0xe5a440c67b0752 0x220e0728283090a 0x174c33b839d0cf2) (w 0x1ef2440c67b1102 0xbc0f448858856 0x1cac23d40298052 0xda405e87c88e57)))))))) (q (q (q (q (q (q (q (w 0xda41e087d2910f 0x9b440082668fa7 0x222623784789003 0x113a445c2410e5e) (w 0x762220c4290882 0x104a227c42d0336 0x6540f487c9035a 0x101417a818d04c6)) (q (w 0x19fc21083f50806 0x174c30580630fc6 0x168433682950526 0xd5c4304413861a) (w 0x2f42e980630fce 0x160424f83c106fa 0x11941b982668b43 0xfd420182ef0b42))) (q (q (w 0x22043f1867f0842 0x1c7c33e863b0cee 0x16862c0866f0b0e 0x182c339819b04d9) (w 0x127c33784130b42 0x161c2c087010e3e 0x220433d887b0af6 0x104e33e863b0cee)) (q (w 0x66c205877510a1 0x1f8c33f45a18526 0x19ea336c66f0f62 0x182c336858110f6) (w 0x19c421582f10b42 0x19f431d86770826 0x10b441644138cd6 0x1f5c22e87da8cdb)))) (q (q (q (w 0x19ce05e877108f6 0x160438f849f09b1 0x136605e86730b0e 0x11da211c4230f61) (w 0x1bd42c0840308b6 0xf04374852f093e 0x19ce178842b061a 0x1e02374c7bb08fd)) (q (w 0x134413247758336 0x77c26a84e70e7a 0x2ac13344d18336 0x12c4249848d0b76) (w 0xf641eb872e8f03 0x91c0ba82e08f77 0xaec0ba872e8fb7 0x20b616c82e110ce))) (q (q (w 0xeec1e2846f0a1a 0x114437487bd0ada 0x9d40e9826490c3 0x22061e2847e83a7) (w 0xeec446c47108f5 0x11c41e2888a911f 0x1d12448c47908fe 0x19cc449c47f08c2)) (q (w 0x10ac17883c1074e 0x225637586ec8ce7 0x19ce33d86730cf9 0xc3e201851b061d) (w 0x19da28dc6730ced 0x2152339c67b0782 0x44411d889782c2 0x99c0c680a903da))))) (q (q (q (q (w 0xa1c2c3871f04ca 0x18ec12a866b10f6 0x174c03184130ca6 0x19cc33d851b0ce2) (w 0x13ac22d880e8a37 0x10b40cd870d109a 0xa3431d82550cfa 0x182c20986530cd6)) (q (w 0x74c16c451b8a36 0xa34286871f09f2 0x2ec24641d384aa 0xf041f645d3815a) (w 0x3fa338c1730752 0xf14287467383aa 0xea426c480f8776 0x146c31d887b8782))) (q (q (w 0xb8233bc67b0cee 0xaf4448489982e6 0x1c0c28282db1123 0x19aa44dc4f309e2) (w 0x194c28d8677051e 0x654248428f8826 0x2be05782668827 0x6540d185bb091a)) (q (w 0x2340a584928a37 0x23611083f307da 0x194e088814f0219 0x20d21dfc3bf1119) (w 0x118420143f787ee 0x9e21bfc37f0cef 0x8e40c546738ce6 0xa4c16c4235846a)))) (q (q (q (w 0x17e429c42398492 0x1c0c3b882648a73 0xa5416d45f989ce 0x22361e3872a906b) (w 0x2d606080b50bc1 0x22760f2809103d1 0x20220bbc1770d19 0x1bac44fc7090b02)) (q (w 0xa4c34248a189da 0xe7430d48a38c26 0xbea452c6190c3a 0xa2432a402d805a) (w 0xa1c30448a78526 0x1752454c8a70c1a 0x172a455c293052e 0x22ae455860d052a))) (q (q (w 0x12e05c804b0205 0x1bea077c15501dd 0xb5414d8183043a 0x1840f6421d82ea) (w 0x22be03181ec915b 0x15c404080e70eb1 0x177c2e881bb037e 0x16c0228295050e)) (q (w 0x22ce37186389163 0x175245ac0e70505 0x22de32a863d0516 0x17842f2839d0bc5) (w 0xea41d086d69173 0x1b441d286ce9177 0x104245cc8b91176 0x202208c3f50842)))))) (q (q (q (q (q (w 0x6fc3ef8561116a 0x11414a88b30376 0x1d640738568916b 0x22ca073c1bb116a) (w 0x2023acc8b7052a 0x1d640df804501ce 0x191c14a868881cf 0x79445680e71167)) (q (w 0x39e11d81ed00b6 0x22b42ea88b10b9d 0x39c11d81e503da 0x22c637185d081cf) (w 0x22d61fa84210809 0x172416382ab0c21 0x11fc23983cb051e 0x22d4337858108f2))) (q (q (w 0x6a40d385e70ae2 0x1b8c12285d10b9a 0x39c2f085d5031a 0x22f61e0887c916f) (w 0x7ac03087df0501 0x175437185d10386 0x163411d88b70bd2 0xf5433848b78bbe)) (q (w 0x230614a868a917f 0x22da461c3050625 0x1f8c32848c58eb2 0x11fc2c0866f116a) (w 0x63432683c10c9e 0x21bc3bb48c78c92 0x2326450826a90df 0x227a465c8a10a25)))) (q (q (q (w 0x227e45a85570cde 0xa040e186930d22 0xf04465828f058e 0x1a2c05e868f0752) (w 0x39c0c688c7052a 0x18d2073c8c5116e 0x18da45bc691048a 0x18ba462c693048a)) (q (w 0xbea463c68b048a 0x3d442148cb867a 0x151c3c486f10eee 0xe941e083ed0a8a) (w 0x3dc43787c89087 0x3de1b4884301f2 0x3e61e082630fd1 0x179c45a87e30bd1))) (q (q (w 0x173c2f0837d04c6 0xdf62ea86e30ba2 0x6540d182f30f95 0x108445a84030896) (w 0xdb42f387e30bd2 0x162c2ee846106d6 0x1e9a3f4c5e10bae 0xfa418b82dd03c2)) (q (w 0x100c37482ef06ae 0x1f8c2f483f50842 0x12cc3f4837d0bce 0x16042c1850d093e) (w 0x173c073847f0b0e 0x1b8c2e885e10782 0x1f7c07541e18baa 0x22b445c81bf0102))))) (q (q (q (q (w 0x22d40c680f903ca 0x177c2c687e30bd2 0x160c25987e903c2 0x17841e085e708fe) (w 0x173c2ea86e30ba2 0x17841e0887d01ce 0x112c393847683c3 0x7842f2437d8782)) (q (w 0x193c14a869083c3 0x194414a86928b1b 0x1e9e46086488e4f 0x1242052c0a501dd) (w 0x1d640f040ef8326 0xa3c23987508fd3 0x10d23a8c2b3058e 0x124417b83f903e6))) (q (q (w 0xadc3dd8493063a 0x7ce1ec828f05ba 0x29422384370551 0xa0414181c3037e) (w 0x121c21e81f3086b 0x5cc1c280e7061a 0x7ce3f483d503c2 0xb9417b81b30821)) (q (w 0x10f428a85110922 0x143c24585210d52 0x114c237857d090e 0xf641eb835903e6) (w 0x3d405680bb07aa 0xdec33881710e62 0x143424f85491082 0x16042c287890e02)))) (q (q (q (w 0xea4186857b0b0e 0x7840b9875106d2 0x3d607387e90782 0x11cc2438435051d) (w 0x6cc1ea80f68367 0x1d4407a847b08a6 0x39c1c2863d02e6 0xf0432285990c7e)) (q (w 0x7843f486490752 0xc4c29a854681eb 0xf041ea83910ce2 0x156c22540f78752) (w 0x121c17e843d082a 0x114c22e80f70726 0x152445f848681ef 0x11dc1be8585087a))) (q (q (w 0x6fc040806101ee 0x3ac1408283035a 0x5cc1fa84210ea2 0x193c3f1863d0e4e) (w 0x39c1e080f50c96 0x1924323859b03c2 0xdf207ac64d0fd2 0xdac1b683590f96)) (q (w 0x6540d186e908ba 0xf04210889f01f2 0x163439380bd0752 0x1e9c34085a50d0e) (w 0x78414a80e70fc6 0xa5434787e901ea 0x1a3a073c1e101ea 0xe3207ac64d052a))))))) (q (q (q (q (q (q (w 0x6a40f640f7906e 0x78612780530367 0x190a0f9c8511169 0x1ec21bec685052a) (w 0x1c9c1be8421117a 0x3d43f187a70b1a 0xa0207ac0e70eb2 0x11fa1bec1bf059a)) (q (w 0xe461f9838d8e52 0x104602180450509 0xb5c2c285490e61 0x109c1e086e908fe) (w 0xe9c2ea835b0bd2 0x17942f080e70bb6 0x1b8c2e887e301ea 0xe4207ac0f50baa))) (q (q (w 0xd6c16bc3c702da 0x103e20784488723 0x19bc1bf82630f59 0x105621582f1093e) (w 0x212221ac1a104d5 0x11f42c0849f0cde 0x144625b855688fb 0x14d63ac88b10ba9)) (q (w 0x106a2adc8b30bbd 0x68445a46e3837a 0x6fc16182808e4f 0xc1e02383068587) (w 0x1ffa394c71f0a99 0x4b408f47518352 0x83c152809b0686 0xcc015820d0412)))) (q (q (q (w 0x221a096c069000e 0x5cc41a42098742 0xd0e3d98578841f 0x1d6626a84e704c9) (w 0xf1c23f47a783b2 0x1ece1d187b48f63 0x44418a817f0219 0x7ec153417f80c6)) (q (w 0x1fa632980f08f97 0x1dd241bc19b0809 0x7dc15147758852 0x1d763ae82649087) (w 0x1c7605b83cb0e39 0x766214824903b1 0x14642928301104d 0xc061b5836d092e))) (q (q (w 0xb8415b81750925 0x11c184449785b2 0xc2e023830a8613 0x1d4228cc6750b45) (w 0x11c442345a3849e 0x8fe11f84408ea3 0x1a720a8c41102a1 0xe743e944418b26)) (q (w 0x1a8614a86a08d3b 0x1aa21a5c34b0f75 0x207404646a9868e 0xa461488672811b) (w 0x1622339c24b1115 0xa5440c458985c6 0x1c36144870c8f77 0x13423e9c28b10d9))))) (q (q (q (q (w 0x4741db44d1885a 0xda41ce87dc876f 0x156240cc3c30182 0xaac152481d89f2) (w 0x5e62678178904f 0x17d413a8143035e 0x1bcc27284f104aa 0x6640c78490835f)) (q (w 0x12d425d80d8831f 0x133e08e82a481b3 0x144a423c1f70421 0x2022274c47309d2) (w 0x862289c6f10e06 0x67c2dd480980de 0x21b605686fc9093 0x1d9e155811d0ecd))) (q (q (w 0x99a05fc0bf0b75 0x21be27387030ee2 0x1ae243ec45308f1 0x1ff2443c42d0862) (w 0x20743cc488b8556 0x1084310479984aa 0x10a4370481d8c3e 0x1da2214c81d085a)) (q (w 0x1d3a40ec00f00d6 0x10ac30f474f84aa 0x92430e489f910e 0xb642fc8506915b) (w 0x181c21286509163 0x22c6458864f0c72 0x199a459c2490c0d 0x1c7c13282550fa2)))) (q (q (q (w 0x22cc45ec47f0b0e 0x1dd2458c4291162 0x18f434886550f32 0x1d9245fc6930f33) (w 0x1d960078523049e 0x2076155881d0ff9 0x10b411c85510a0d 0xb9c059848c9183)) (q (w 0x233615987fc85cf 0x18e209cc33f0271 0x229e453863d051a 0xaac15184830835) (w 0x110c00a48cf83f2 0x2302221c1f90ece 0xaac2db48d1919a 0x127c3e048d383f2))) (q (q (w 0x11dc2c385810e3e 0x1f0605e83c10752 0x13c4381887d04e9 0x6b416c85050a0e) (w 0x2356108818b0476 0xf242bf81430e5d 0x222443e824108e2 0xb6416d847908fe)) (q (w 0x1bac27885090b02 0x23540c6826509ca 0xa8c15987690106 0x183c30a81f9001e) (w 0x182412a851f0b26 0xaac40e86190c1a 0x235e28f88d31152 0xf3a0c3c187119d)))))) (q (q (q (q (q (w 0x2a404a813d067e 0x6b4117849d04a6 0x61c10882170316 0x195412a851f1152) (w 0x1a4446b842d11a6 0xaac3b381f9103a 0x8ec0c3821084a7 0xaac0fc881d04a6)) (q (w 0xaac0c3821684a7 0x1e4a24ec81d03f2 0x13ac37586f50b02 0x9b41bc8660919f) (w 0x22f42d088cf0e1a 0x22a446b8253085a 0x8e21bcc8d30a3e 0x9943758509119a))) (q (q (w 0x94c1bc866704aa 0x147c46988a90556 0x233446a425391ae 0x66c348866704aa) (w 0x22a446b8253031a 0x147c15581f9103a 0xde6327825391a6 0x9ce13d845904e5)) (q (w 0x10b40ce82f50815 0x9ee1e0864c833b 0x1594378873d085d 0x19341d3835b08a2) (w 0x10be3248249085a 0x9ec21783170c85 0x24400488cb0c92 0x61c10882530132)))) (q (q (q (w 0xa8c3b4881d06f2 0x61e00781f90556 0x9ee37088c10ca1 0xde6369878f0cc1) (w 0xde445a83c10db9 0x141c284873d09ae 0x16dc45382df1162 0x1d0c108818d04f6)) (q (w 0x9243fe82b302c2 0xa9c08c8765030e 0xaac40e81f9001e 0x1d6c23581ae85bf) (w 0x1b4c32786670782 0x6be45386c70b82 0x23041bcc4250c71 0x2a406480f3035e))) (q (q (w 0x20c45883b9027a 0x9ec2db8769114e 0xacc0088121031a 0x1d940c382490ffa) (w 0x3c00482a70232 0xb7c155881d03f2 0x1b840cd86508013 0x8d42db81cc8107)) (q (w 0x61c00480c98316 0xa9c08c87650ffa 0x26155881d03f2 0x992064c1f90191) (w 0x1c7c0f988a908be 0x22d430385590b6e 0x7e431080c9031a 0x94c30340c98c3e))))) (q (q (q (q (w 0x1ff400481af8192 0x7e415381190eca 0x1e62004c2ab103a 0x94c34985b7114e) (w 0x1ff415981f90c7a 0x2430680090556 0x7e415381190eca 0x1ff2004c2ab103a)) (q (w 0x46440e8765035e 0x6be0fc82ab054e 0x194211ac0090885 0x112a13dc64f06f2) (w 0x9ec11c850b0966 0x10a42db88a7117e 0x8ec21e81af046a 0x85c10a8439031a))) (q (q (w 0xacc08c87650012 0x207400a87fd054e 0x26155876703f2 0x6be46688a7117d) (w 0x6c412a875903b1 0x9ec46886670dc2 0x229c15581af0492 0x8c40e6818a835f)) (q (w 0x6340e882110546 0xaac0fc881d035e 0x6be29180c88317 0x222c0c582ab0191) (w 0x85c08c81388193 0x1d0c06481a70eca 0x20740c5888b035e 0x24155800f03f2)))) (q (q (q (w 0x2615581f90b6e 0x18f2064c14901f9 0x24129849d030e 0x2428f82530c0e) (w 0x95414382648013 0x1c9c21087c28273 0x10ac1ad876e830f 0x97406782788317)) (q (w 0x6be1448710819f 0x73612181970405 0x10620ecc2b3090d 0x1462108c35106aa) (w 0xc7c1aa84731016 0x856193832906a6 0x108a118c2890fe1 0x84a11ac3c10aaa))) (q (q (w 0x1ec1818575034e 0x2022129c5b300fe 0x1bc2ba425d8352 0x5b410982190a72) (w 0xc7c16c82db0476 0xc9c03f807b0652 0x65c136407b8b66 0x84e06e828480ff)) (q (w 0x7661a9835503b1 0x148213dc2f11089 0xd4c1ca4289831e 0x213436442df86a2) (w 0x19d410a829304ae 0xd4c1aa880b0d12 0x1bfc11c42158c8e 0x197c32381d90462))))))))) (q (q (q (q (q (q (q (q (w 0x1b3210ac689042a 0x9b2108c2150422 0xf3423f40bf817e 0x8c612482d8842b) (w 0xc0e14381d905b1 0x11e423888810a41 0x2740c084910d8a 0x16bc1a2857f0af2)) (q (w 0x76401288890d2e 0x4e4379887d050e 0x141c27884e70e06 0xde632f82870a0a) (w 0x185c12981a900f5 0x5b429c82ab0422 0xc7c193832905b6 0xca40ec86c50876))) (q (q (w 0x60437d407b863e 0x15e404e814304a7 0x16bc1a282db0afe 0xf3601282870d2e) (w 0x18b411d828700f5 0x197c1bc8303048a 0x1ee1aa83531016 0x14e408d82ab026d)) (q (w 0xca418f83b90246 0x48e0548161064e 0x13c438f83cd0271 0x48c23f857b0b0e) (w 0x91431682410496 0x1ec0ec82db0606 0x202c32f828706f2 0x19ca091c35506a6)))) (q (q (q (w 0x11fc36283c50776 0x17d437581430b02 0x16bc1a281230de6 0x76416d83030d2e) (w 0x202c32f828706f2 0x177a091c35506a6 0x1b141cd817301be 0xb6c091846d0d82)) (q (w 0xa1c1bc807b03b2 0xd4c1aa880b0cbe 0x70c20f407b86a2 0x191a091c2110c2e) (w 0xda435f407b80f6 0xfd423c857b0e26 0xb7c36084690d92 0x11cc143855b0cbe))) (q (q (w 0x191c03d867504ae 0x1ac411a86be8287 0x84430b834f0fce 0x1604337840305de) (w 0x19d4239847907ea 0x1e020ecc42100f6 0x7642ef88990482 0x1a5c2d783450efe)) (q (w 0x7cc0ca81a30842 0x5042c184b30e3e 0x50c12b85870a1a 0x11cc23c857b09f6) (w 0x1b14323807b0cea 0x27c37d41438d92 0x92c1208025032a 0x1bcc09c8141053a))))) (q (q (q (q (w 0xd1414382b50f2e 0x13ec12b86970b5e 0x161c38f850d0af6 0x19d423986c908f2) (w 0x197a03dc64700f6 0x50c366807b0246 0x27e06987d280f7 0xb8203dc07b0d11)) (q (w 0x1e8a091c1750496 0x1164426414385e2 0x10b420241d988a6 0xb7e38b82688423) (w 0x9a2181c7170fad 0x11640cd842d0df2 0x2640f5431f88aa 0x14b442040938126))) (q (q (w 0xca637a8402864f 0x15417c8363062d 0x17bc23685fc80ab 0xc7e05e831e868b) (w 0xd3e32a846d0d19 0xd4632a846b0d25 0xd4e02d82f91185 0x115c22983c104f5)) (q (w 0xd8e37c826486ab 0xb12040c07b0101 0x1ec0a842c580f6 0xde603d87f882a3) (w 0x1da21cdc07b0ebd 0x1ec3ef43cd80f6 0x106603d8742880b 0x196200ac07b0029)))) (q (q (q (w 0x1ec009441f80f6 0x2e03d800a8027 0x402004c07b0011 0xb6c1388891009a) (w 0x1e7c28485811132 0xeb40b984ed0dd6 0x1ee229883e809b 0x1ee03d887b0c31)) (q (w 0x9c6229858108f1 0x1b6a212c4690cc5 0x1092217c66908da 0x11a4370442588d6) (w 0x11a436b44398db2 0x11a430d44438dbe 0x11b436c449d8c42 0x11b435a44d78cce))) (q (q (w 0x76421c44ed8cb6 0x11a435a4505893a 0x11a4349450b8d76 0x109421745198d1a) (w 0x1b842358666884b 0x147e2358608885f 0x1b520a1c3ab0285 0x1b3a291c66108d6)) (q (w 0x2262296c6d508d2 0x11ac3324539848a 0x11ac35d45558dbe 0x15d605282a48ab7) (w 0x20d43c0814b07e1 0x1614286871f0a92 0x65412582410b0e 0x7cc442887d0346)))))) (q (q (q (q (q (w 0x1a6c2da86d30daa 0x114c1ad887b0d7a 0x1b7a1f8c173052a 0x1b722d7c6dd0846) (w 0x1b4418186d10286 0x1a420a1c45708b2 0x1872181c68b063e 0x1ec18fc6dd03b2)) (q (w 0x19822d9c17700f7 0x1f5c2dbc6cf08da 0x1f8c23c85870e3e 0x16ce22984590b66) (w 0x16cc2efc0f51155 0x19b436e45b381e6 0xc0e181860c8c2f 0x18b63eb870b10f9))) (q (q (w 0x22ac03dc07b0605 0x219c3c0430381e6 0x92c286804b032a 0x161c26082650482) (w 0x9c41d6804d0f1a 0x1b44359887d02e6 0x1a6c2da86d30cc2 0x12e22984590d7a)) (q (w 0x12a026c1430d6d 0x1952025c04d10f6 0x134025868b10c6 0x12041c9404b88ae) (w 0x9c618288070287 0x16cc13887e30095 0xc0c07980f50606 0x10c02383988097)))) (q (q (q (w 0x18409f87328607 0x92c38f81ed0f02 0x68c0ca823b0482 0x7cc3c68587031a) (w 0x1b4c36a837d10fa 0x1af434d85230b6a 0x18b402584530da2 0xf04193413f88b2)) (q (w 0x4fc345868f017a 0x1ee03d845708a6 0x21ec35983ad07e1 0x1a12026c04b009a) (w 0x1a44349868f046a 0x12c229804d0d16 0x12e07985df00f6 0x992026c51f0c41))) (q (q (w 0x115441b407b919e 0x2c00a8016827f 0xf841cb42358026 0xb121d6c081064f) (w 0x1d1443e43f183b6 0x198432d82f10856 0x179a240c4550cce 0x12c2e588ab03b2)) (q (w 0x147e42c84788983 0x16ce30981d90d71 0xd6c22982490f79 0x187c1aa86188c5b) (w 0xc7c2d9889f0c5a 0x19660be81108c8f 0x38432fc05f0101 0xa0414181110392))))) (q (q (q (q (w 0x8e417082b302c2 0x11ec05485870a1a 0x1b6436983c10d3a 0x114c0ec82490dba) (w 0x1ac01a46758822 0x374040832f00be 0xa0c0e481c701c2 0x872344c4110502)) (q (w 0xb6c147821d82ce 0x1a2415982c705b2 0x1c3c1328605031a 0x13ec286871f05de) (w 0x17ac05480c30166 0x15ec2c3871908fa 0x21f41e084ff0d3a 0x187430f8619114a))) (q (q (w 0x185430785930c36 0x115c22984590cea 0x196602f86588ceb 0xa0c0e480e10101) (w 0x1a2620884050502 0x30405486590bd5 0x186c30e86190d3a 0x1a2422986750526)) (q (w 0xe8c35946758982 0xe9c35a46898d9e 0x1b72344c689073a 0x22943448697909a) (w 0x191e22984590c8e 0x187c30c88a506a9 0x191c45182930c3a 0x20c20bbc1770cea)))) (q (q (q (w 0x99c13280250166 0x220c260464788b2 0xd520bbc1770983 0x19d63428355874e) (w 0x1a262f184690bd1 0x127428c82930a09 0xd9a0bbc1770982 0xc417c817f0cb2)) (q (w 0x18c3e683150e76 0x14b41aa850b02ff 0x1a2421c84430616 0xe6a17cc7e30096) (w 0x3aa21cc411080a 0x7b2221c081080a 0x110c030c061049e 0x17342ed841106fa))) (q (q (w 0x6342f3870f06aa 0x11ec2c3871f04ca 0x114c22c85e10782 0x12c2f2804b01ea) (w 0x5dc17c888305f2 0xbe6401844c82ef 0x186a1f8c2ab07e1 0x135a24ec60908da)) (q (w 0x161c38f82650336 0x11642db83c108f6 0x127624e88a908a6 0x1306332846d0dad) (w 0x191c42b449d893a 0x1c7c139812310ce 0x15ec2c384f10a1a 0x33436983c108f6))))))) (q (q (q (q (q (q (w 0x170436384530eae 0x1416333861f0d4e 0x66c124842d0f4d 0x2cc30c450b88b2) (w 0x124c01281950922 0x219c13382650576 0x143438f82730246 0x21f42bd858709e2)) (q (w 0x185430785930c12 0x14140d684590a16 0xc7c3ab80cd035a 0x9ce0bb849d1152) (w 0x9cc306884d0d21 0x22a422984590e6e 0x10ba139c177093a 0x22a4139804d03b2))) (q (q (w 0x221c316404d82ee 0x5dc02688a90b66 0x9cc0ec86dc84e7 0x18620ecc1771152) (w 0x1604337840305e2 0x184c44f861f10fa 0x766026845503b2 0x1a4409f86f70e19)) (q (w 0x183432a86850862 0x136026817703b2 0x178a09fc55b0cb5 0x2020ecc5d108da) (w 0x1964329810d0086 0x13fc13383450152 0x12c0ec845308b2 0x9ce0be80808087)))) (q (q (q (w 0x3043298111068a 0xc7e02581d90152 0x198c18f869d0cc9 0x1c7c02182870b3e) (w 0x16dc43e83d30b0e 0x12c0ec845300c6 0x13041aa84d68087 0x10e2db804309da)) (q (w 0xd542f041d984e2 0x12c2f285e70bb6 0xaec12082d8863f 0x38c02e8080868b) (w 0xeb2218c10b0222 0x8ec0f6805d020a 0x634218816105c2 0x1c7c13382650152))) (q (q (w 0x41618184590a1a 0xf4c082858710f9 0x10c18f8481050e 0x10e026817703b2) (w 0x1a4434782710ce9 0x5dc021834f0d16 0x174423585e88087 0x6343aa88ae83b3)) (q (w 0x1c7c22c8265020a 0x1db43f3410580c6 0x100c45782ef0476 0x22d42108271831a) (w 0x115408282870cd2 0x12cc2c0866f0b0e 0x1094217887d0b06 0x148a025c04b03b2))))) (q (q (q (q (w 0x1554025813f06aa 0x1340218351085e 0xf7c1db404382ee 0x13602f81108097) (w 0x11e2082c33b079d 0x654246413f8f9e 0x7660be815082ef 0x157a181c2431021)) (q (w 0x152a18fc0c5018e 0x1ea219dc0c5018e 0xbc439e86f1080e 0xd46037855e869f) (w 0x16e205fc0bf04c9 0xd5601d803f0afa 0x2fa1d6c3490ef9 0x5ac24943b7831e))) (q (q (w 0x31c2b0440782c6 0xf0c06087e4884b 0x10c60b6888c885f 0x3408d87ef0101) (w 0x1156020865e88a7 0x35a22cc08702f1 0x117c34e40d78976 0x9ca240c0c11032)) (q (w 0x5f4084427382f6 0x5ec040448d80ba 0x15c063848d0212 0x31c06280168213) (w 0x12ee0df81e2893b 0x78c126824f0101 0x91c24944c1834e 0x42c0478150848f)))) (q (q (q (w 0x2ba0a8c0e5021a 0xe2a057c3b704b6 0x4406543b78292 0x117c22d83628197) (w 0x7660ec810e86c7 0x20ca26bc0310e75 0x684136423d847a 0x13fe40784b089db)) (q (w 0x4cc01a83b30209 0xca2082c06f027a 0x29a194c52f08b6 0x30437943b381be) (w 0xece06283b28a0b 0x13e0ee881f009d 0x77639d80330625 0x4a285c36d0fb9))) (q (q (w 0x47a28cc11b0f96 0xe9c3da411f82ae 0x148e05986fc82af 0x47e151811f054d) (w 0x15aa296c24d108d 0x1eb22a5c1a9034e 0x62e0d082450316 0x142a2aac0c310b9)) (q (w 0x1c5c1c1450b8166 0x156e06182f50aaa 0x1a920dcc1810371 0x4e22d9c42b06b6) (w 0x21d41bd45b98dd6 0x2fa2f1c66f093e 0x2fe25884930a36 0x8ec457451b82c6)))))) (q (q (q (q (q (w 0x2bc123462d831a 0x91e286871f05c2 0x15e4045821f04a5 0x27414382d905b6) (w 0x992012c0250afe 0x96c285408b8b76 0x94e22f826a813b 0x1e2a285c1c303c9)) (q (w 0x208a323c7d71092 0x139c4378267077a 0x6b402481e68cbf 0x19d6267823483cf) (w 0x1a9a344c86f097d 0x1a9617482e30812 0x12c206cc03b01b1 0xef423d46b182de))) (q (q (w 0xbc4428840a8d7f 0x109606284248d83 0x181a362c2450895 0xe02364c8a9114e) (w 0xd5c3f346778cee 0x127c337837e8d9b 0xdfe17884790b02 0x13a360c42b0d81)) (q (w 0x1643f0404f894a 0x1c0c444865e8def 0x130e26180fc8cbf 0x100a2d0c42d0b41) (w 0x1c5237cc2e305d2 0x5a60b480b70986 0xb6c12582410a35 0x130e286871f05b2)))) (q (q (q (w 0x116228dc1650d61 0x14408044598072 0x93404040518176 0x5ae0b582e08d63) (w 0x96c13346fb8496 0x1740f146fd8166 0x15e602185788e1b 0x21ea2bfc0430afd)) (q (w 0xaac28c4711852a 0xfe01f83ac8a33 0x27a1d6c0430fa5 0x3c260409f88da) (w 0x42600281088983 0x114a2fac0430be9 0xba41fb44538556 0x74e02181d285d3))) (q (q (w 0x4b21a1c0430685 0x115c180412d80ee 0x9613180248603 0xc0a131c39d085d) (w 0x66c46043038526 0xd0e143834287ef 0xb9a1a7c3a7069d 0xc8c09642e78186)) (q (w 0x91e1498246825b 0x19da180c3690601 0x18442a0432385e6 0xa6414a8606885f) (w 0x115e39a80ae8533 0xbaa001c00301ad 0xd7444240d78066 0x1edc36f435d8496))))) (q (q (q (q (w 0x205c27246778c3a 0xef41b587be8e2f 0x17b415586228e33 0x2428c85408e6b) (w 0x2414745198c6e 0x15bc12f85d28e6f 0x6d43a445d38f7e 0x6d613a8277036e)) (q (w 0x192a0dbc0c104d9 0x99213ac651060a 0x64e24885bb0326 0x67e061819f04d9) (w 0x242a042778326 0x95c43581fe8a83 0x1afe23886be8e87 0x1cbc3a2c3c908fd))) (q (q (w 0x1c723a4c6bf1112 0x11fa0b4c16908ba 0xccc0a347558796 0x49c1c180890036) (w 0x1284266849f0206 0x2dc3aa85870b02 0x2260b4803b0796 0x1bc438187c70e29)) (q (w 0x2dc04482e10a0e 0xf543bb40898796 0x80c0118064816f 0x19cc4154023840a) (w 0x22243a280658e5e 0x1c641e480648207 0x49e44480bd09b2 0x1a84170865f0a0d)))) (q (q (q (w 0x2f40b7824b028f 0x12f2102c4d90792 0x51a0a4c1450292 0x51e26c83c9017a) (w 0x196238846f00c9 0xcce31c87110cc9 0x18442b0805b0365 0x190c2f687350012)) (q (w 0x8ec45986230112 0x152444c853902ae 0x11ec2c385850a1a 0x19340b983a90782) (w 0x3cc29a82b30c8a 0x16e19982bb051e 0x1afc339882b105d 0x14242c088890e8a))) (q (q (w 0x1b0c35185bd0dd6 0x14d402d87110fb2 0xccc15e82bb01e6 0x1963a2806480b7) (w 0x15342a3850d0e06 0xea41e086a907e6 0x166431f864d02e6 0x12f6238846f0c8a)) (q (w 0x1bac284858100c9 0x1f6436186a30b7a 0x14d402d84bd0e22 0xccc15e82bb01e6) (w 0x19cc414872e80b7 0x1d4c35f83c91112 0x195c32e80f30a6a 0x1bac2c080bd0b3a)))))))) (q (q (q (q (q (q (q (w 0xae415a86390f76 0x111a02dc05b056e 0x1cd43db876b0aa6 0x22412288b30c46) (w 0x19141598221048a 0x22635f86ee80cb 0x32225ec0f50531 0x160433940c9828a)) (q (w 0x14242c081028a6b 0x195e35f8103852a 0x1e1c08186eb0f75 0x5260a581488207) (w 0x13641de82050205 0xe343384103852a 0x19442a414b8782 0xacc0a583d5090e))) (q (q (w 0xf041d4817300b6 0x1eaa032c28f0c9a 0x55c06c84a500a2 0x2264091886d011a) (w 0x1434250849f0a92 0x11ec2c385810b0a 0x11cc15b82b90e5a 0x191402d826f00ca)) (q (w 0xf041d481730b32 0x14607984bd0c9a 0x65c0e684df0f15 0x103433b4065852a) (w 0x86c112844700ca 0x9140a381650f0e 0x81402d826f0566 0x1c442de86a30d86)))) (q (q (q (w 0x185c33b408d852a 0xb1403c8447081a 0xacc192808d0c66 0x16f435185bf0d86) (w 0xf2c2ff805b051e 0x1e6388829509b2 0x138428d82250045 0x12b412284eb028e)) (q (w 0x149428786330c8e 0xacc21987f50a42 0x1a8c3618205051e 0x17fc1e483bd0b7a) (w 0x1c4414a84d90796 0x61c36e408d80a2 0x8ac11280650cee 0x9140a381650f0e))) (q (q (w 0x81402d826f0566 0x1c442de86a30d86 0xce42d340d9852a 0x52e036841f04ba) (w 0x52c12ec6170c39 0x1e1c110814702c2 0x6432f84bf0192 0x241558611002e)) (q (w 0xf8406c8633058a 0x9bc1598079090e 0xa3c36b85bf017a 0x1a8c361820500b6) (w 0xf2c2ff83c90b7a 0x144388829509b2 0x6402582348033 0xee41e585ff011a))))) (q (q (q (q (w 0x1c4436b829509b2 0x5a00cc051051e 0xa0c1bc805501d2 0x21ca025c2c30f42) (w 0xc0c032816502de 0x3ac0254055817a 0x1a8c36182b304ba 0x16c14786d70b7a)) (q (w 0x1c4400c83ab0d6e 0x233c3c5401980a2 0x5c0f086330342 0xde436e80e90842) (w 0xb0c3d080eb0506 0xa3c36b861d0cee 0x1c0c3a2865e8097 0xb843ad85070332))) (q (q (w 0x1fd433a40658492 0x18cc032880d0556 0xa3c00c804b00aa 0x2f414a826f0566) (w 0x1c442de86a30d86 0x195a00cc05b00a2 0x1eec375804b8b02 0x16f400c82b70572)) (q (w 0x14438886c30d46 0x1cd412288548033 0x3340528169054a 0x14607980f50506) (w 0x14414c88b310a9 0xacc31d83c102e6 0x641d0838500b6 0xfe42e940518c9a)))) (q (q (q (w 0xc74248838705ee 0x124c25880f50202 0x55c0b886070946 0xdec1f983310e5a) (w 0x1614250849f0a92 0x2b405d85870b02 0xae434e872b08f6 0xf040288473056e)) (q (w 0x166431f864d02e6 0xe841b480f30c8a 0xaac29540518032 0x1c742ec82a50bfe) (w 0x1e843b180cd014a 0xcb40fe406581e6 0x176415283e30556 0x1d8c24380a502ba))) (q (q (w 0x19607980650f42 0x8d41f18079090d 0xb141558077099e 0x187402a86330fea) (w 0x86c1e585ff00ca 0xacc33d810309b2 0x16fc361838504de 0x52438885bd0d46)) (q (w 0x641b483a1017a 0x16c0288043052a 0x14242c0812680ab 0x11cc15b87bb0dd6) (w 0x1a8c2de814900aa 0xa5438880bd0d86 0xda41d080510086 0x3cc25e40198032)))))) (q (q (q (q (q (w 0x1561e1812480a3 0x16e21b8237088d 0x199203bc35f07e5 0x19ca03cc67b056a) (w 0xb6a046c7450d7e 0x5cc052c3c110a6 0xb640b2808c815b 0x1c1c23c40bb85b6)) (q (w 0x40e163828081b3 0x2b600c80ad0c99 0x1eb2092c4730e85 0x18cc35b86dd0342) (w 0x27e04f86d6824f 0x51e20c808f03d5 0x27e332809f0c99 0x2ea0a4c7110159))) (q (q (w 0x1564337850d0b02 0x1c4432740bb8032 0x14241a2414b8dba 0x1b0c2de86eb0096) (w 0x1f641d680d10d46 0x6405683330e22 0x63403086328097 0x16bc45a87270d6e)) (q (w 0x110c3f180618dbe 0xfdc05d861d06fa 0x1a8c36185bd0b7e 0x52c0258149015a) (w 0x116c1bf404b8032 0xa3a068c42b0e8e 0xfd4202812500ca 0x2f402186df00c2)))) (q (q (q (w 0x1b5c1b485bf1176 0x1b0c0a5866d0c3a 0x19638886a30b7a 0x2274147818d0ae5) (w 0x1edc0e182c7080a 0x18742ff837d00ca 0x136405d866d0796 0x1b0c2de85bf0296)) (q (w 0x1c4445d809f0d46 0x2b405e804b0032 0x6a401a401980a2 0xd3c2a3404b80a6) (w 0x11dc22d821080a3 0x1961ef839680a7 0x15fa04fc1a30825 0x1b42056c2db0dfe))) (q (q (w 0x6340f340bb8032 0x4e408082790476 0x1c7c25084f905c2 0x40612a80430a1a) (w 0x49644c81231121 0x1e34273845f0e1d 0x52629c82450a0e 0x19220a5c1a10271)) (q (w 0x6436986d10292 0x52400c862e8293 0x1d4c38581fe8293 0x5be437854682d3) (w 0x66644e86b103c9 0x79e1d883af0715 0x14d206cc47301b1 0x204c37583c50776))))) (q (q (q (q (w 0x7fa0fec1ff02d2 0x45a0ffc4730ef6 0x60c389829f06de 0x12c43c084c7030a) (w 0x1c7c17082650496 0x15ec2c384fb0a1a 0x1b42102c2570086 0x64324421182e6)) (q (w 0x5cc09288348437 0x1a6c2da86bd0da2 0x1bcc37585810a12 0x49600c821b0cc2) (w 0xde407481e10abd 0xb0c3b180eb0f42 0x7f2074c28f058e 0x5cc07480d90572))) (q (q (w 0x1a6c2da86bd0da2 0x52400c86190436 0x1d8c155857481d3 0xf1c34441fd858e) (w 0x7f406685fb01fa 0xe940ff828f0ec6 0x3a436780bb02e6 0x524079821b024a)) (q (w 0xcf42bb40bb8032 0x93c25c804b0d06 0x1cca074c06f0352 0x14b403280e9064e) (w 0x18442af81a900de 0x4ca032c0090556 0x19439180ed029e 0x24308855f00de)))) (q (q (q (w 0x6343ff40658556 0x139c05381390abe 0x141c06681ad049e 0x83c05683430e66) (w 0x19415982c90596 0x2d42fd80090da2 0x3cc05486610436 0x19600c82110032)) (q (w 0xad4053c21101b1 0x18640a48065051e 0x19600c86610176 0x12c0fd833d0875) (w 0x6a412784b90d06 0xd641a5404b80de 0xfcc1f6888906be 0xee4080854d0b0e))) (q (q (w 0x12c39981190276 0x157c0d4806f0a5a 0x22e415982bb0c22 0x16d407986d1015a) (w 0x1b3c10d80d30d36 0x84415580090032 0xad406c404b8032 0x3ec0f3848e815b)) (q (w 0xa740c180ad02ca 0x13f425b81390536 0x1d3c27984f709ce 0x12c1478473056a) (w 0x2e405582550bf6 0x16dc069821b016a 0x3cc33080650d9e 0x186434d85b50292))))))) (q (q (q (q (q (q (w 0x12e05d80a90032 0x110c30880e90abd 0x241558411099e 0x19616382c303fa) (w 0x2b612681bf03c9 0x6a405681e10885 0x1fdc3d084890abe 0x1b440b980d90566)) (q (w 0x2b600c86190292 0xadc15c820508f1 0x11cc34d85b50d7a 0x6414780ad0d9e) (w 0xa3c05380190422 0x52432485fb00ca 0x2ac07980190c32 0x12c32480b50172))) (q (q (w 0x6407980bb0152 0x1961e387b48097 0x29e15982d505f1 0x55a055c7e90219) (w 0x10ac0b683c300a2 0x2b60dd84c080a3 0xe2c1c480d5007d 0x7cc4678252807f)) (q (w 0x2e60b682e0816b 0xb6416d81630ce5 0x9040bc40bb877e 0xe743e440d58496) (w 0xa9410582a881b3 0x3b6072876281d3 0x1ec1b18463027d 0x3ee0ea81b880f7)))) (q (q (q (w 0x130c0a080d505b5 0x15ec2c384fb0a1a 0x954239879708f2 0x19cc0b540d5850e) (w 0x22241df82150e5e 0x49606f83988203 0x1d417f84d301f5 0xa4400f80870946)) (q (w 0x3fc07e80c9044e 0x1d3c13c857d04d2 0x13c43c4871f0942 0x95402185290a66) (w 0x148200fc0d3017a 0x1d644487450d7e 0x222043c06303d1 0x10ac20140898dfa))) (q (q (w 0x3ee031865281a7 0x17a407ec0f50095 0xa1c27740ff8c42 0x10e423f86690b0e) (w 0x93404080fb0152 0x18dc09dc5c7049e 0x1b7c1e088af0342 0x3fc32886e10daa)) (q (w 0x11e207fc18d0c42 0x10e209fc29d0e36 0x10e20a4c0dd091a 0x26a0b1c1bb0e1a) (w 0x1afc41641658056 0x133a0b5c8890e8a 0x1ac0388519079a 0x18dc15585c700de))))) (q (q (q (q (w 0x5ce3ed823c80e3 0x60e33482870d25 0x194414b80f50c41 0x92444c41b98bd2) (w 0x6434941d58096 0x15020f3c6d50bd2 0x1b6a0fdc0c5018e 0xf54184869d0726)) (q (w 0xd6c289854707d6 0x7f61e086bb074e 0x117446480f90fb9 0xf0405481fd08be) (w 0x7f635d83a70ca2 0x7fe328808304d5 0xf043288255112a 0x19a407281ca840b))) (q (q (w 0x72e31086db040a 0x1204102c2930d25 0x32c0e5420b8ca2 0x1b5405486030416) (w 0x81413640cb8c42 0x65c23f85870e3e 0x2a406581fb0c6e 0x188432886d50782)) (q (w 0x161c38f81fe8197 0x32c33f82570ea6 0x19441e080a90c42 0x3fc34940cb8daa) (w 0x72e0e886510ae6 0x3b407f81390cd1 0x72c33f86510d26 0xf0423f85870e3e)))) (q (q (q (w 0x135c18941cb83a2 0x32c03181cb0616 0x1b5405481e703fa 0x72e12480b88197) (w 0xae415b84ff0ea5 0x1960b6806483f7 0x19a20fec08301fd 0x1e0c09c867f01da)) (q (w 0x11fc2c3871f03fa 0x1ea0ffc6510d26 0x20e31084290106 0xe9c36d81ff0d75) (w 0x82e36a83c1073a 0x1b52041c0830ca1 0xfa442a420f874e 0xaac09e421187ce))) (q (q (w 0x1b52038c63700e2 0x18c3dc421b8752 0xa4c14386210cd2 0x1b541ce86db0d26) (w 0x1aec10d85e90416 0x82e0658651041e 0xbbc072830b0f99 0x3fc03185e3021a)) (q (w 0x11fc2c084150d76 0x82c06586e10782 0xa1c33482930c42 0x10e2107c6510d26) (w 0xf043a9421b80ba 0x92426886e0846b 0x1944024821b0c42 0x442024c20f0d26)))))) (q (q (q (w 0x12bc3da4237912e 0x32c1248236847b 0x1a4c1e08049041e 0x32c42f823c84a7) (w 0xf04024820f0416 0x30c10e423d8d26 0x11cc0b487830e62 0x13ec38f854904ae)) (q (w 0x15ec2c385850cfe 0x171c2e2887907e2 0x27406586cb0d56 0x1a4c107820b0782) (w 0x8f4462835b0ca2 0x3040b78064847b 0x83c105823d0c06 0x19632886930782))) (q (w 0x22bc0b7c30b03b9 0x8dc086823b01ca 0x94c31080650d76 0x83c34980cb0782) (w 0x498092 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1338772741642229448518014897012740),(4,102815948365981),(5,128657491853445),(9,128657491853459),(10,128657491853475),(11,89070240825440),(12,5704785945),(15,56660128387804419816789369322922516486),(17,742845024405263641821975904272),(18,29233489522750069109102477161628479718023365828614),(20,92919873839237),(22,13691822217),(31,465525886129820184426455963180521574744080),(33,974901),(36,69521352019476461042540629),(37,35737886326809),(38,905311496300560529),(39,65968943141582421989660605837077577744),(40,30528955996465791177621533),(41,14021128833018114678820),(42,85837312243812533516058644),(45,16040902827),(48,881482827441471171297299570741),(56,569518915891156676887553294380),(58,1783634365352886338),(59,12986944727638819995665),(60,837769592692023359),(61,468429890342264868),(63,11363446580124294914068),(64,95668115996806),(65,1035920280117878840),(67,905316444975431833),(68,4237560833210860135186837211595472976362913796),(69,983017480915924713164624674820),(70,940860122408545168604809904134),(73,114910307860625),(78,3394597273062768812051),(79,119989614136321549866778630),(81,855787295843983507),(82,3579051192006268616736),(83,13577803481352333942817),(85,7896026202802442354824),(86,6752287546632903573640),(87,983017480915924713164960407558),(90,3837386693622100164628),(91,103371385356380809277906966),(92,11806353092075854364701),(93,63144820363998290651821485116369379334),(95,419244659132234345646705926842945898676230),(100,84628054283738580041015316),(101,126453837250657),(103,93696104703966974746763283),(104,3726638667490998689812),(105,1603336999258366020),(106,137490028554199935047026381096812221235206),(107,887299847174111366),(108,12544222867120810770452),(115,110512261234745),(116,855786745417277594),(117,118210252169375),(118,118210050842777),(119,982944340424173133789904551940),(120,963870386419851410),(122,11342643257),(123,59489889687644719326815724927050891286),(124,29319698135462782496579621),(125,905316444505579668),(126,761191904271728665),(127,8486407553510950633509),(128,63144820363995268300338419201529323526),(129,12550856870),(130,465517746864254034512584966277),(132,6420228132309881241733),(138,25942680000359466078481550488527759928556655788036),(143,8043627195683057139858),(145,1441205211435040785),(146,118210788794515),(147,13134982594971117985845),(150,4219248810406530747288944932692101),(156,1387144423049437220),(157,38219382081429731516151220144748109877),(159,549473243359494170),(160,792376530320781444725915140127),(161,16040779974),(163,7047417435764345151622),(164,6752269525636653154451),(165,11363649248705267540013),(168,118209782161556),(169,1004400035360940166),(171,12986944727638619004960),(177,6752301057431852834969),(178,62870636617056572025176197),(180,414363605069635604),(181,517282368807262066036624846816079484682246),(183,1035945575529619592),(184,1585320400852819985),(185,29231114438939253028096805382097484339169475051526),(187,973051398690463094309457543172),(188,1947304454500553425822304321011718),(191,110514207531161),(193,1035927976698912821),(195,4058747622506614882349),(196,584378427639960483573290868876),(197,30528955996465791177760813),(199,119988322805682997972582406),(200,1603338648726872099),(201,8052879203663255250249553943773188),(204,6383334649111002726534),(206,1603336998385688581),(207,11363577186163293003781),(210,2028404381750012634529708617285636),(213,792728103759708292),(215,1387138925357015081),(217,792728653515522181),(218,3456776136164825906999493341162072378068566020),(219,11363577186163292930077),(220,126454038577209),(229,11806353092075854307357),(230,11068339207341588430889),(231,1035927981531652258),(233,15975173135896802664489),(234,1441205211435040793),(236,824245053740466312),(237,66497856833785376866992273),(238,110514207498376),(239,89464237146016167670128648),(240,95119098388613),(243,15436284006),(249,67077122334756),(253,63140479975385435150105018715305279494),(254,1035938422059442213),(255,69521167633100517239652408),(258,1035883993213870121),(260,12544222867120810532889),(261,126450683093081),(263,8486191380730984702009),(264,3579069215201072447536),(265,100616455266451),(266,25501999133),(269,100616656593033),(270,234973840262091569683185329389895085664624758602383364),(273,103367511445551387431854150),(280,1441187619047669801),(281,1076457628526428294),(282,208913719533627),(284,1441187619047645225),(287,1657381293090267177),(291,589382020818824303714407374620712511971334),(305,12544222867120810532893),(312,7464808208206544031008270878261285),(313,783714856385847430),(314,905332933354242100),(315,8052879209406021841815715455320070),(317,36875964154928629092597833),(324,17614096554156082120614530692296097798),(327,1523770),(351,193137991266184144307630505990),(353,102816619552937),(363,436897547735801885),(367,12580931688989460824084),(370,179227241021511),(371,7971828801270361396126752725704710),(372,250093812170447533423001124868),(373,887298196832829572),(374,109412279795844),(381,13691822212),(384,32702258914241896325796158089501491219058447663108),(387,14362935495),(388,15436677319),(389,15436792007),(391,257522057164262565765324521540),(399,729669461565677652),(400,923326993851793540),(401,881516070503235680685217390612),(404,1535795099878596676),(405,986377388634980484),(407,756693807639068712),(413,7895936133009253769302),(416,8154384221869138354346),(418,1441187618645008431),(424,6383303118964600709204),(425,8523364148687129616517),(426,12618536781614682906631),(430,549494684775882769),(432,12396644407632368042000),(434,14027423944),(435,14027423888),(446,12282355881),(456,436897547266039837),(458,999917328065290393),(461,7010586999660439797894),(473,968376734759198867),(475,846786653651262990050518360095),(479,25502113821),(486,105015910989958),(488,1810588),(489,15503581353),(493,1576312652513886238),(494,1576312102422495262),(497,122610177982622),(507,454899300653506601),(514,105015642554502),(515,119686534126683053747314694),(519,35667370430758769427873862),(520,1499271),(522,127243169153106111319449653),(524,105015240040582),(529,1603338098971418697),(530,729669461565677620),(532,15436415081),(535,569509848984524655255484399718),(536,4501442454831938150429),(538,11363649242107862163476),(540,100616656593040),(544,415961757322706005379592093700),(546,1657381843987144752),(551,89464237146016167670128678),(553,463042169349179571497212215443),(554,905319193217540233),(555,983021409924838460709778202630),(556,237708063293524588113074257929),(563,14056968488198980911154),(574,36876074875927667220848708),(576,3579060210200236957725),(581,14352044320389790793794),(582,6235706646178032681105),(584,14647012050793696116740),(585,14610172612439680614406),(586,14794766178158820032578),(587,65803276402610448316462843953429069830),(588,15089787958356128956422),(589,1391662868097171476),(590,729669461565677664),(591,3449173),(595,1582216129874555527191914881269764),(596,3219725),(600,14462598659850004201478),(601,3481969),(602,14794640053176776130566),(603,3514711),(605,6752301060730723270792),(609,71946513988367136242530323624720834566),(610,3121509),(611,3219739),(612,122515776477763327340115357399514867712006),(614,3547421),(619,905332389974286472),(621,3547433),(622,3219755),(624,3481901),(625,3547437),(627,3416373),(628,414363604868169748),(630,11363649243757330931732),(632,3383607),(634,3449143),(637,3383611),(640,3350847),(641,89070240825444),(642,11363577186163427287069),(645,1040432131049070756),(646,3547457),(648,2924887),(649,1878051628054650900),(651,3252551),(654,262472608100405034159400132612),(655,67077592121392),(656,14610298737421724516418),(657,12544200349672429494291),(658,15053020595190753755202),(662,56826413392396192471875724),(664,114362699284549),(676,3514721),(677,6715394058485618589750),(680,229255154540580),(681,1058450378654703789),(682,93091014735466093991051269),(685,250091696476507745731731668997),(687,89070240825428),(688,89070240825396),(692,89070240825408),(693,819744202422255670),(695,4501537032623404761138),(696,729666712316706840),(697,32439150084116),(699,8043699253277296517204),(700,11437260579666835972134),(702,103367511405016791560798230),(703,11437260579666835972118),(708,309054435489316316998789229652241035658715513474826244),(710,6711353369),(712,124826092412248034099478578),(720,454900950122274857),(721,779215655408902277),(723,62870636635070970534658181),(729,13577258555143807836205),(732,1896051180942303268),(733,14647012061241271173124),(751,10201014325),(762,2287648496959243862036),(764,1878051625906905124),(776,855787295844049043),(790,905316444102074405),(800,842273747243442339),(809,87421443276936),(812,905309847033118865),(823,3449189),(827,855784541360226344),(843,4501437930339240919081),(844,117659959255191),(846,549492486692315156),(850,23891304484),(854,128657491853376),(863,25502113877),(864,549494685581254692),(866,1657385142991724589),(868,12215189561),(870,905331288583643217),(881,130857387237539),(882,1441187619047669805),(883,13208337187768711438383),(884,57180779315248),(885,3449141),(886,3440732),(887,2150158270771006118228631549427716),(889,1387139475247112212),(890,3481957),(891,905311496569036933),(892,195720049893443),(893,1441187618644795409),(894,1387155418232823827),(896,3383655),(897,3416445),(898,3121473),(900,3514709),(903,11363649243757330972717),(907,1391679362986172466),(911,3547445),(912,127006882062505),(914,104465886814355),(915,1603338098971156525),(916,2892085),(919,2150158270771006118235229424582662),(920,12986944725439595806752),(923,95118695833658),(924,10478187500625012621324),(925,110514207260804),(926,3416421),(927,3023205),(928,3121453),(930,25502064717),(932,940860122408545158158174257158),(933,7416320781044350500996),(934,100616656674966),(936,50033685340228),(937,25502122043),(938,25502064669),(939,127008023060630),(942,19647110842792250821607456),(944,96768365977736),(945,12550856854),(952,25502122035),(953,19647073949303003085537300),(954,1603338098971156521),(956,968374535937269896),(957,2531450),(959,1657381843987079185),(961,1387141124581662756),(962,1040449724912951449),(963,193137688850243785514731831302),(964,3383639),(968,3113059),(969,1711563578450681892),(970,11437512781245968695303),(971,292766415130648624),(973,118209782268057),(974,11363460092572981370921),(976,104465886945443),(978,118210252169369),(983,118210789040281),(984,25502162973),(985,12986944727638753222688),(987,127006345191593),(990,67077189271600),(991,4501419933535065227284),(992,36875816549433247690686489),(994,1387139475247112228),(995,12544339963460102823956),(996,12544222867670566584340),(998,905332389907341465),(1000,468429892758167588),(1002,93696104703966975753502742),(1005,11806353092075854307345),(1009,15503646889),(1011,936859236566376601),(1013,1715900598442033172),(1014,122060220342419),(1017,14832771216),(1021,12544673229832528240722),(1024,983017480915924713164960333830),(1026,8523364146487770816665),(1027,130857387614409),(1029,130856783405239),(1034,1603340298196131876),(1035,1860053724232704050),(1037,106389051208817216424812576),(1040,11806353092076257083421),(1042,7261909810680061145035885890830374),(1043,855786745148711066),(1046,3568263527607189239452275158109088103233093638),(1052,208912914014237),(1053,14056833363716612964420),(1054,4501442449882793320468),(1057,855787295844196525),(1061,20737392699),(1063,67077592121424),(1064,2924666),(1065,2629724),(1066,414366903604477984),(1069,4058752126109262315568),(1072,17281931537029443334186926415242723334),(1074,11806353092076257083423),(1075,11806353092075854422047),(1076,102266796204086),(1080,240186059693359544502181036061),(1083,941345241860022408),(1084,25502163029),(1085,436895896857649177),(1086,3113079),(1087,6937391257021560604250989111468104),(1088,25502163021),(1089,14429905049),(1090,549494685245710384),(1092,3113067),(1095,25502163035),(1096,63140297386653653977865409110961422342),(1097,468429892758429764),(1101,423327382921287717470523785368797085564934),(1104,1391662868298637332),(1105,900812289283137589),(1107,12214280233),(1109,92369177747509),(1110,92365419716657),(1111,905320293467455641),(1113,92363339235377),(1114,195719982784548),(1115,11543543857),(1116,14362542169),(1122,126455380754481),(1123,11543412785),(1124,27808540860928552639692820),(1127,169881526640676)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2157844,get4 s2157844 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2157844 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19606088a10a09 0x5aa11bc8a10de5 0x14242c08867011a 0x2240c08578811b) (w 0x13d444487451122 0x92c04686eb0272 0x9416a81568113 0x1614286854910ce)) (q (w 0x3fc35d80890b0e 0x30c1e080430492 0x234375813909ea 0x19442e286ab0d96) (w 0x64c038867e8113 0xb8424982b502c2 0x48c4338345004a 0x10c36586ab0b8a))) (q (q (w 0x22442980cb0ca2 0x23437584f50272 0x19430182370186 0x12433483c1013a) (w 0x1aac2e28693041e 0x1b54328820b0d96 0x1c243e3402583ce 0x16142ab80528093)) (q (w 0xee442981d480a7 0x5ba032c693004a 0x10ac35d81ff00c6 0xee40c686e100f6) (w 0x194403285e9004a 0x7b409d86ba80e3 0x1942f4807b0856 0x22632880250772)))) (q (q (q (w 0x10ac374823b03d9 0x2240fe86bb06b6 0x1a4c01283b90dc2 0x24217407180e2) (w 0x219c05f40898556 0x904286871f0c06 0x1ba42c380890496 0xd6c370842b08fe)) (q (w 0x18c33483cd0d76 0x171410d805700ba 0xee436586ab0b8e 0x1942f48693004a) (w 0x2e2038c0710ca2 0x14343018693118a 0x941dc847f0b0e 0x231405382d88113))) (q (q (w 0x1cc41f583d50d26 0x161c28686d5074e 0x16142a485830966 0x1c401283b908fe) (w 0x442053c6bb06b6 0x19a405482c304e6 0x1c3c0d0825504da 0x22405380630dc2)) (q (w 0x18dc23f85870e3e 0xee432885c700e2 0x1c603285e9004a 0x444126827307a1) (w 0x1b52044c063115e 0x10c2b780d306e6 0x29e32880250772 0xffc36a83a708f9))))) (q (q (q (q (w 0x22435d842b014e 0x11cc03285e90b8e 0x63433781690152 0x95c38786370f06) (w 0x160437085870e3e 0xee4038867f0ea6 0x1b82032c651004a 0x2152032c0650106)) (q (w 0x814032407182da 0x233c13540838ca2 0x2643f940898fa2 0xc2c0ee8315115e) (w 0x29e03181d901ca 0x1aec1d384150dd9 0xee436a83d1014e 0x20c3708621004a))) (q (q (w 0x1940c1865100ca 0x1b7c03281b90ca2 0x139c0578520804b 0x141c1df8889042a) (w 0x1960e982390b0e 0x167a041c3c905d1 0xbc42d040a78822 0x14006855f0b86)) (q (w 0x15a42cd85ad001e 0x32e007800d000a 0x1402380410e75 0x16e404640478196) (w 0x157c0c6859b050e 0x16a42d8803703d2 0x15a405380450082 0x5c007800d000a)))) (q (q (q (w 0x1400680470b2a 0xca41bd4005801e 0xbc41d383c104f6 0x3e2068308801b) (w 0x9201bc40d0615 0x10340e74041883a 0x11e0e18024808b 0x92046c3050049)) (q (w 0x6f401240a7838e 0x3fe20b80248197 0x9209dc1c10049 0x1d5c012416b8392) (w 0x60e390802482df 0x920dcc3d30049 0x1f8c01241bd900e 0x70e3c280248383))) (q (q (w 0x920e3c40d0851 0xd4c01241c98836 0x74e4028024839f 0x920eac50b0049) (w 0x1b8c01241d98f6e 0x1862068060804b 0x3202dc40d00b5 0xf0421582f11126)) (q (w 0x117c23287be801b 0xf2c06088c903cf 0x15c400c855e83fb 0x206002808083ff) (w 0x8ca0a9c00502a5 0x141cd4205800a 0x83e00283cc8417 0x1062119c0050809)))))) (q (q (q (q (q (w 0x141904237800a 0x94e002874a847b 0xbaa12ec0050655 0x140cc4269800a) (w 0x51e00281468333 0x9ca06bc00501ad 0x2408f4005800a 0x3da08fc01103f2)) (q (w 0x108a07bc7890e02 0xbfc234857d0a22 0xa5c073861c84d7 0x91c057840684e7) (w 0x115c29042478e3e 0x22241df82150202 0xaf415d82470b0e 0x3d430e406580ca))) (q (q (w 0x21a123c5e5052e 0x120c0e44279808e 0x9fe070827e8523 0x3f2092c08d0249) (w 0x1a3c07ec0f303a2 0xa361468230852b 0x1b7214cc6e50d1d 0x142414c429f8e1e)) (q (w 0x954319829f0dd6 0xa7e143868e8533 0x2143a442998532 0x1604368820705c2) (w 0x13ac37584e10a12 0xaec36e81a10e1e 0x1a3c1438245057a 0x95436186a30b7a)))) (q (q (q (w 0x187214cc6330532 0xe1401b4295852a 0x1ec21682948587 0x9cc2f242958342) (w 0x1b74123829484e7 0x1872123c6330bca 0x1ec21684210382 0x18cc0d082990cca)) (q (w 0x2a432c85fe852b 0x117c2c084350eaa 0x10840f9866f119e 0x1b440e08439116a) (w 0x68434782930c3a 0x33413586d6858b 0x1d8c07683750cee 0x10d433d847f058e))) (q (q (w 0x19bc22f84730b02 0xa4c36881270d82 0x1adc21588cf0d1e 0x19940d08295058a) (w 0x1b7431982470532 0x91e02e81ec824f 0x1e0a093c1270c99 0x11cc0c6864d0ef6)) (q (w 0x19bc030426b8cf6 0x93c23c81d50b02 0x49c21c86d10dba 0x1794135867b08e6) (w 0x1b720eac0fd0c9a 0x1b0c35185bd01aa 0x199433d864d01fa 0x1d8a03cc1d500f2))))) (q (q (q (q (w 0x14b400240d581ba 0x41602b806f020a 0x76c1078611002e 0x17fc00482ab093a) (w 0x49c23f87550772 0x20c06941d58da2 0x160424f866f06f6 0x1ec3a8818d03aa)) (q (w 0x10ac17880c30166 0x1e436185bd01a2 0xda432680fd0bca 0x20e36e86d1073e) (w 0x1964040820f1085 0x412068c2ab01f6 0x1b5c1d980170352 0x127406886b70106))) (q (q (w 0x1e409380090556 0x1b72041c0fd0bca 0x40c023843900c2 0x1c7c33785050cca) (w 0x17fc3aa85870b02 0x179403c86d10106 0x186347864d01fa 0xbc41c0846101a5)) (q (w 0x10e4143866480f3 0x22bc041c24f0d1e 0x63403c86b704e6 0x1604274849f0cde) (w 0x3041e581271072 0x1992068c0610dba 0x9cc347828701da 0x127c33780790d6e)))) (q (q (q (w 0x18436e847f0b02 0x3041e580d10cf6 0x34614f866480f3 0xbbc3e680370382) (w 0x1842c0849f0702 0x1adc3aa86d706d2 0x1e436b88b9073e 0x193436883cb0182)) (q (w 0x3d607a806080f3 0x184332829f0c99 0x116c37a80d2820b 0xe0c23e80d38a5e) (w 0x22bc35b82f10856 0x3d403c81fd031a 0x1b4432680c10796 0x49c36e8439049e))) (q (q (w 0x20203cc0f5020a 0x182082c24f049a 0x20e093864d0106 0x5220b1c1a702c5) (w 0x4240b18017093a 0x17fc093807d01c2 0x52203ec08300f2 0x9f42d14163818a)) (q (w 0x17405680170212 0x1f40b182cd0466 0x42603c85ff024e 0x2042d3833506c9) (w 0x22bc0f181bf000a 0x6a402b806f006a 0x4243d08017093a 0x17fc093807d02c6))))))) (q (q (q (q (q (q (w 0x1934068808300f2 0x1a3a00bc0f500c2 0x5c30e864d0526 0x5c30e869700c3) (w 0x1e6239864d04ae 0x187426d844f0db9 0x193400b88ad00c2 0xb1c3478281035a)) (q (w 0xb9203ec0790cf6 0xe2c1cf8361047e 0xb041ed8073071e 0x1b72039c369028a) (w 0x193400b861d07ee 0x30c04540838d1e 0x1bf4045c801031e 0x1cc170850709ce))) (q (q (w 0x140429f85270106 0x149424a848b0a2e 0x1afc3a288890a42 0x1f429d856d0b0e) (w 0x3b43b186d7019a 0x1b0c35185bd0cca 0x1e433d80610c3a 0x642f28017115a)) (q (w 0x1a3c32680430da2 0x1d14444828880e7 0x1c0c37e81390d7e 0x77c36e407989ce) (w 0xb841a282bd08b2 0x1e428384d50472 0x22b4326807300ca 0x16f4368868f0032)))) (q (q (q (w 0x5c30e86c30d46 0x66c03d401780c2 0x4744134061885a 0xfd4210840e80cb) (w 0xd241a380430d8e 0x18b42264073869a 0x1c7c259865d0272 0x1abc2c385830382)) (q (w 0xd1c343800d08fe 0x1af400b83c1069a 0x1a1a039c6c700e6 0x1cc2ee86bd0032) (w 0xa4c03086c680e7 0x1ce34380730c2a 0x1412020c08d0081 0xa4c0e54079850e))) (q (q (w 0x20e239813e80fb 0xfa00fc28b003d 0x11ac0da403f88da 0x1ce039864481a3) (w 0x3d62e680190c4d 0x124a084c0730f0d 0x1cc290412780e6 0x58e03984b0827f)) (q (w 0x12620c7c0730969 0x1cc2c441a780e6 0x72e039872e836b 0x20b20eac073057d) (w 0x1cc25341db80e6 0x8e6039889a83bf 0x87211fc07310c1 0x1cc24b421d80e6))))) (q (q (q (q (w 0x9ce039830084d7 0x2fa0bcc07302f1 0x1cc26140bf80e6 0x34603980d08513) (w 0x2ea145c0730ddd 0x1cc08040bb80e6 0x1d603980748203 0x5ca00fc073003d)) (q (w 0x1cc0fd417380e6 0x7ee2a483ee80e7 0x4dc09e811b06a1 0xcf410c42958012) (w 0x25c047812d006a 0x7dc2bb82a10102 0x4b618f8294811f 0x102214ac29300c1))) (q (q (w 0x1bac37a85810f22 0x3a214cc13909d6 0x414165848702b2 0xa8615c8864853f) (w 0x157a123c2470101 0x3240ea42bf8196 0xb1614a868a8583 0x9da16dc16b0501)) (q (w 0x10c3ea42778dfa 0x14c02487c085cb 0xea41e080bd0336 0xb7c3e34049852e) (w 0xf0405e87c108be 0x2409642978752 0x1060658040825b 0xb24165817d08a5)))) (q (q (q (w 0xaac0628611041e 0x1c0c13b80748197 0x9de239869c841f 0x6ca16fc7b10bf5) (w 0x93425d41b380ae 0xbae19d814885d3 0x1f9a17bc0370f99 0x10e417b80470126)) (q (w 0xbde00680168127 0x24c35a86d90d9e 0x159438187b08127 0x18c434680170b66) (w 0x214420142f98db2 0xc0621083f508e6 0xf1c00b43038cf2 0x100c337858108fe))) (q (q (w 0x10841fa809305de 0x442182c6d9008e 0xc14184c5fd000a 0x86c049803105d2) (w 0x8cc13f42e98c62 0xba40f185a3020a 0x24c10d80d704d2 0x1c17d41e38c62)) (q (w 0x1b4157818884ff 0x93c13f8325067a 0x354175843906fa 0x1b6049863103c6) (w 0xbbc36c80d50605 0x209206ac0470126 0x160403a887d0a2e 0x100c2a7866f0e02)))))) (q (q (q (q (q (w 0x1a7c18686cf0842 0x11c1fa81ad05de 0xc2203ac0930db2 0x1d435a820105f2) (w 0xc410d81bf00da 0x1b604980d504d2 0x84c10d80d703d1 0x1e82036c09300da)) (q (w 0x1d603681bb0522 0x1d417783010db1 0x1b40dd81030cf2 0x1094246406d8126) (w 0x1e9403640758bda 0x57c00783948127 0x1e6c0df80470102 0x394087806300ba))) (q (q (w 0x7b2007c09300da 0x1b40a88107005e 0x3e049800f046e 0xbb43f684850125) (w 0x1b400780e50e9a 0x432007c06d0f5e 0x8d2036c7cd09ae 0xf6400140d59076)) (q (w 0x97c3c4857d04c2 0x1a74218857b004e 0x11cc11a80d50ade 0x9bc036864305fe) (w 0xdc2cc863f01e6 0x18ec0238469070a 0xe741b4805d0ec6 0x1d432483c3001e)))) (q (q (q (w 0xe14281bb0466 0xf5c2a4881b0515 0x10c42c280270162 0x5b411a80d50d3a) (w 0xfec1e1839d06d2 0x18fc2cc845b07fa 0x18ec03a86490006 0x6ec00787630466)) (q (w 0xe1418285008e 0x92013c00d0c85 0x190c39d8483006e 0x1e841c2864f001a) (w 0x192421c805d001e 0x9600180dd0ac2 0x82c18a81dd10ed 0x19241c28037004e))) (q (q (w 0x15c0e0864f001e 0x51c0884027804a 0x9c13e82330052 0xe001802500ae) (w 0x9645a873f0d89 0x58a013c0310221 0x4e437e855502ee 0x1c7c1a288670246)) (q (w 0x95414385870a1a 0x189c312802988fe 0x18a42cb86230382 0x18d4319862f0782) (w 0x12cc13888b48063 0x11fc2c085830cde 0x10841e0862b00eb 0xfd4319862f001a))))) (q (q (q (q (w 0x55a018c6350062 0x84437440b182da 0x188c14a863481ab 0x189c2e680310c0a) (w 0xea400f82088063 0x3cc07a862e803f 0x222409f40318062 0x2be10a83bf015e)) (q (w 0x1de206bc14f0101 0x11c409f40e588aa 0xaf405f40f588de 0x143414486fb068a) (w 0x5d403b40bf8e3e 0xed40ac83e280ef 0x59c0ba8162820f 0xbc41798272828f))) (q (q (w 0xe741bd414f87ea 0x11fc382828c82b3 0x6f401f864a82bf 0x112c248843d06da) (w 0x12cc093819d0322 0xd7c1f287890cde 0x16042c182bb057a 0x57c37488550af6)) (q (w 0x18fc2cc847f01aa 0x92421683c10c86 0x136c0278126807f 0xaec15e835f0362) (w 0x57c374803f0b0e 0x229c216824908fe 0x5c1e080190b32 0x9bc327863d0c92)))) (q (q (q (w 0x8ec1ab86e8807f 0x63417781ed0fce 0x160433788b50806 0xfd403a404f88fe) (w 0xb2415140758842 0x44421285ec81ab 0x3620afc16102da 0x2ac32580a906d2)) (q (w 0x4603180110082 0xdec1f982ef0d99 0x6f206cc369073a 0x36432582750286) (w 0x127c2a4801102be 0x11fc03a85810b0a 0x9bc01f860700c6 0xf0400c85cf0c86))) (q (q (w 0x193c31e8649002e 0xc4c04b80268023 0xc5a013c3150e76 0x16041ab849f0ff6) (w 0x22cc1e0847f0dd2 0x193c0018607085a 0x220c325839d06d2 0x642e780110c72)) (q (w 0x18f400b86490c86 0x15840e284548007 0xa0414180dd01c2 0xc02f80590466) (w 0x173c32180110c72 0xe31e86490032 0x1922008c3c700e1 0x34c13d403f85ee)))))))) (q (q (q (q (q (q (q (w 0xe7c1b482f106f6 0x1c644481ca80bf 0x193a03ac23b0899 0xeda001c003007e) (w 0x9741e7403f87b2 0x12c2e54097847a 0x13ac27082068097 0x6e00e801b04da)) (q (w 0x11cc12b871700e5 0x81a039c0430f06 0x76a069c31903be 0x50e23c84711102) (w 0x2224039810901a6 0x59c01c801b0172 0x422039c2d905c2 0xb6427587c50f06))) (q (q (w 0xb840b38039032e 0x57e14987db0486 0x994375858100e5 0x138400d80d30b76) (w 0x2e40cb815f024e 0xa4c17081670fb6 0x80a00dc0390486 0xa2a039c19709c2)) (q (w 0xeec1e283c10d36 0x7412d82590ee2 0x13ac444807f04ca 0x65c11280730b06) (w 0xe4121829305b2 0xf4084401b8036 0x65c00d81af03ae 0xb6426d871f0f3a)))) (q (q (q (w 0x143417081670fb6 0x22240a1401b8486 0xe600c85e6803b 0x1e0a039c49101e9) (w 0x904093407f9096 0x1c0c05740b984d6 0x43c0508110815f 0x1954007860c8143)) (q (w 0x8a4115857881a7 0x4260fb803081eb 0xc20a1c0b30991 0xf0400b415f8e6e) (w 0x5d610082ac82c7 0xc20bbc2010561 0x93c01841898556 0x6be1068030833b))) (q (q (w 0xc20d4c1a90061 0x85c01841b18432 0x6fe10082508377 0xc20e2c1f90061) (w 0x934018406f80de 0x1a6034803083af 0x6aa035c06b0061 0x154c01841ab8402)) (q (w 0x7761a0803083b7 0x22da0efc6410061 0x78401841e38402 0x26004803083c3) (w 0xc20f6c54b0061 0x2b401841998332 0x7de4138030815b 0x231a082c1050061))))) (q (q (q (q (w 0x19401841f98402 0x3a6074803080cb 0xc208fc11f0061 0x23c01840cb8196) (w 0x4b60968030811f 0xc2100c29f0061 0xe434840318366 0x4c00581fe8073)) (q (w 0x4e17a814e8017 0x2a01cc0390da5 0x24c2c9400b802a 0x1aca00ac58b0b3a) (w 0x1e0a049c5db0032 0x2cc286871f02e6 0xf0411a81690b0e 0x5ce0078662829f))) (q (q (w 0x10c23983c10add 0x8940e641b384ae 0x18c1e0804e839b 0x17242fd800d0bee) (w 0xfd42f8801701fa 0x49a027c6010842 0x7fe09c86fd013e 0x17ec1e080290005)) (q (w 0x5c02781c10bde 0x18042f9858f0be2 0xa414a85ea8053 0xa600186010be2) (w 0x4fa027c4750b21 0x1afc3a288890116 0x494129408b8dfa 0x150a020c0630082)))) (q (q (q (w 0x8842bc4125834e 0x3d607a844b043e 0x222057c4e7015d 0x22a09fc3cb0182) (w 0x1dec133408b8e06 0x2d20d3c46508ba 0x219c09340b58842 0x83603780348413)) (q (w 0x85408082bd0175 0x2ee2848581068a 0x2aa080c699054d 0x1c017803303a6) (w 0x1e03181ab115e 0x3da017c0c109d9 0x34309403385fe 0x187a055c61f0c32))) (q (q (w 0x73416c40f7916a 0x161c28384e30036 0x9141e0847f0bf2 0x139c107401b832e) (w 0x58e0b1847e832f 0x8ac01183590899 0x48c0d5c127044a 0x64c25580170022)) (q (w 0x1c7c271819f0dfa 0xb840a281630b0e 0x65c283856505b2 0x177c12285d70b16) (w 0xbcc17a81b4828b 0x5ac06b416385e2 0xa206bc2810506 0xb0c18a413d827a)))))) (q (q (q (q (q (w 0x187c00781c100c6 0x193c03c807d0cce 0x141c2a3873106ae 0x1b4c1e385131142) (w 0xe6348816d0072 0x205a0dac46708f1 0x736021847304ae 0xc2ef82950095)) (q (w 0x12e36980f301fa 0x157c18f80570419 0x32c004818d05de 0xa3c3c9840305be) (w 0x116c239873d0e06 0xd6c224884f0aca 0x1e4a079c6d30856 0x1cf43818087031a))) (q (q (w 0x1124207856501fe 0x1f9c3e6835705fa 0x63403d41d3887a 0x83611d82d1115e) (w 0x116c0e982ef10b5 0x10f4021820d0a3e 0x7ac259807483a7 0x4e41ab80ff09d6)) (q (w 0xbbc20087e70f9a 0x1d62108063087a 0x414074815500d9 0x63404388af01fe) (w 0xad414780750532 0x74c21081c10cc2 0x10f407986b300c6 0xc16286190566)))) (q (q (q (w 0x5c02585e10da6 0xaa40d788ae80db 0xad41478201054a 0x121c0de8661020e) (w 0x10ac21086b30382 0xc16286190566 0xa1c392866080eb 0x1d840c6855f00f6)) (q (w 0x18c00188af0062 0x54c0ae810e81ff 0x121c07f81d7020a 0x80414740ff80c6) (w 0xd6c11d888508e6 0x464094808e82bb 0xc7c2af82a3025a 0x32c004818903ee))) (q (q (w 0xee41e3802900ca 0x161416a81fa8013 0x762032c47f0dd2 0xd740e58661087e) (w 0xa3c23982b9056a 0xacc34d85b50012 0x8ac00182c50c32 0xf5403283c50776)) (q (w 0x1acc0ae835b090e 0xb1430c82b301fe 0x3fc35980f30006 0x186400b806d00ea) (w 0x178436982b3058a 0x792004c0030096 0xb1430c8579035a 0xc143807b031a))))) (q (q (q (q (w 0x223c440807080cb 0x13cc11c870302ce 0x8fc120824b00ca 0xc34d85b5050e) (w 0xd2032c01706b6 0x157c02b806f0352 0xc7c187814905de 0x76401483f505fe)) (q (w 0x3c3d083a30722 0x5741ad80650cc2 0xc00b82c50c32 0xcdc1b240358bc2) (w 0x5f4035809b026a 0xe440898029063e 0x17405682570106 0x10e4167828f0746))) (q (q (w 0x15e18682c7001e 0xa416f80bf0b0d 0x15c032866080bb 0xb1430c815d006a) (w 0x12c2f086d3002e 0x17201ac0090006 0xa1c369869b0b6a 0x186407986d080af)) (q (w 0x12c2f086d3058a 0xd601a843d0006 0x75c022879702bd 0x63445781e90476) (w 0x1984143805700f6 0xb1430c801700c6 0x12c2f086d30006 0x9a022c0350d66)))) (q (q (q (w 0x1144418439006e 0x1acc162861900c6 0x17843698003006a 0xafc04340278096) (w 0x140c680a10dee 0x1984143805700f6 0x5c01381c10372 0x1acc162861900c6)) (q (w 0x12c2f086d3006a 0x2a42fa40278006 0x140878111019a 0x6e4330828700ae) (w 0x186403186d10382 0x10ac210842d0d66 0x1b4c0018009004e 0x352002c04b0bc2))) (q (q (w 0x15442b240098212 0x14c2013c5b30856 0x1c14c81bf0132 0x18c0e081b90cc2) (w 0x178436880270d66 0x684162861901fa 0x9e00286d30c92 0x223c3d880210a39)) (q (w 0x61c228843f016a 0x16042b382070da2 0x1c9c2ac866f09c6 0x140fc869b0342) (w 0x192436980270842 0x1f40578506800b 0x62401440218526 0xf7403b8124804f))))))) (q (q (q (q (q (q (w 0xd61b5836906e2 0xec01e82e50b39 0x11fc3a080228077 0x12a426e81f50782) (w 0xd1409182e1028e 0x21c418d83190002 0x1a9a000c255048a 0x2011c4e70296)) (q (w 0x8c28386e5056a 0x1bf407782648003 0x160400e4023833e 0x48c09380230dd6) (w 0x415d8255057a 0x1b9412280050006 0x141c00081968047 0x60018023000a))) (q (q (w 0x8e0f782b30545 0x1201ec0090101 0x1ca405840198032 0x822022c3c30a0a) (w 0x139c045404b868a 0xadc01a81b280af 0x8740d282d9030a 0x5a403f814f0186)) (q (w 0x73427d847304ae 0xfac2c3850d0af6 0x127c1d3852306b6 0x15240ab81670b02) (w 0xd61e082350b0a 0x7c41ee81430d39 0x132c263818f0a7a 0xa7414d83af022e)))) (q (q (q (w 0x148c0b3803505a6 0xe9c0ab83eb00ee 0xf04239825706b6 0x127c2bd81cd09f6) (w 0x8d42c285490b02 0x10c3ca8000806b 0x2ea000c28704aa 0x1e4375849b05c6)) (q (w 0x5e202ec3cb0182 0x1d7415e8085003a 0x6412286e5040e 0x160427584e104aa) (w 0x4e43758509068a 0x196002868a803b 0x92019c4690065 0xa8413540258842))) (q (q (w 0x1c6097802880db 0xa203ac11b0051 0x4c401440778232 0x20e095802880fb) (w 0xa2042c11d0051 0x5f40144087818a 0x23e06380288117 0xa2037c06f0051)) (q (w 0x5ec014406b80d6 0x26e09b80288133 0x5da014c1330051 0xb3404040ad8242) (w 0x21c2b440af8416 0x39c43d40b1811e 0x34437382c08177 0x20f205fc42107ea))))) (q (q (q (q (w 0x1004067835900e6 0x8ac07a8227089a 0x10c06481d50442 0x65412a855b02d2) (w 0x159425f84f3052e 0xea4289854702e2 0x5ba039c0bd0782 0x2fc039857f019a)) (q (w 0x157425f854702e2 0x144c2ad868d09e6 0x2f41d4801f02d2 0x1a042d285d501ce) (w 0x954348868f0782 0x534087401f8c7a 0x1ce08280e902aa 0x7f405ec08b0101))) (q (q (w 0x1a3401b839d0276 0x1d5205fc0db01be 0x43405480b10fd6 0x6342b480a1017e) (w 0x22bc3b0803103d6 0x18c31e82550d1e 0x1a32018c01f02fe 0xe5c058c66b04ee)) (q (w 0x43c11b815300e6 0x1cc05840bf83ae 0x2a405f815b01c6 0x1a3c018810501f6) (w 0x15f2018c01f00c6 0x43434680cd073a 0x10d445a80a9011a 0x16043c4871f0cde)))) (q (q (q (w 0x68423f857b0b0e 0x18c0bf82fd0062 0x18f40218255003e 0x7e348868f0782) (w 0x5fc1c280370381 0xc632a81d101a6 0x7c01880bb0ba9 0x1a3a00fc63d0d1e)) (q (w 0x7c3428691001a 0x41409d8246803f 0xc60c681a10332 0x183431e80490d1d) (w 0x23c0884037803e 0x13143ba404980b2 0x7c306863d10f2 0x21fc34640598d1e))) (q (q (w 0xb9c0a8828b0a2a 0x20540c882f306ee 0x30c059866f0816 0x1c2425b86c90152) (w 0x14c03080890b02 0x169400683c110f2 0x66c21680430d02 0x175400f860d0c7a)) (q (w 0x7e02c868f006e 0x1a4201bc36902b1 0xa9200fc065003e 0x2141534053820e) (w 0x16601381c5023e 0xb1c405805b0545 0xc44016831480b7 0x2e00586ac805b)))))) (q (q (q (q (q (w 0xcfc19b81650361 0x22c057406180d2 0xa92034c1110ca6 0xb2c039c02700ee) (w 0x20416680d68113 0x1bc28140af8116 0x8c402b850680df 0x4f403a806e80af)) (q (w 0x140a037c0270136 0x25a04dc0a3011e 0xf3c0ee8061038a 0x4f4014808500ea) (w 0x187c0ce802980d6 0xb2c16480570102 0x193c35385c10566 0x15e0138691000a))) (q (q (w 0x9c01480910221 0x20408481dc80c3 0x9c0428077079e 0x24601382a480d7) (w 0x8b40dd802b0221 0x9c030806b0102 0xf3c19f807d00ee 0x1d42818091010a)) (q (w 0x179c02b806f0122 0xae02c86910032 0xac04780870a05 0x1a4400c85e700b2) (w 0x18c0a7861e8057 0x13ec28681110282 0x1ae42bd85870152 0x11cc01a823502d2)))) (q (q (q (w 0xf04015867d04ae 0x5c35385c1000a 0x193c34880190bce 0x15e16381da8057) (w 0x26404080270011 0x179c01580098116 0x187a030c6910032 0xb840a7823b115e)) (q (w 0x63427d850d0282 0x1fc35c857b0b0e 0x17041e08035046a 0x642f380170d4e) (w 0x95c01581610d22 0x18433e84730c9e 0x22c014402b8da6 0x1cc04d820b020a))) (q (q (w 0x179c01381df058e 0x199c149861f0032 0x1a44015864f050e 0x2a403180688053) (w 0x11cc01a869d0d72 0x170400280290cfa 0xa1c333800f002e 0xa4c30f80190bce)) (q (w 0x16348802b0c9e 0xb1c02d807307c5 0x13cc0004029804e 0x199c35385c1032e) (w 0x1a4400b86d30c9e 0xa1c3484001800a 0x6333864f0002 0x187c00b801b003d))))) (q (q (q (q (w 0x6e36980050c9e 0x67c0c984ab0355 0x161c01f871f09c6 0x11fc3728123013a) (w 0x1a441b4839d03c6 0x14dc2b285e7001e 0xf040cb887b0a0e 0x1402186a70b82)) (q (w 0x6c00b80010c9e 0x6b4019401b8da6 0xb1c3b18281019a 0x187c14986908057) (w 0x19f2019c01b0c9e 0x1ef42b184730056 0xe8c0c18427088a 0x5c35c830706b6))) (q (q (w 0x16342f3800f070a 0xcc00d81e30002 0x3e44644005800a 0xe741b480a903ce) (w 0x18c36980690782 0x16342f3800f000a 0xcc00d80010c9e 0x17040104001802e)) (q (w 0x400b861f0d22 0x1b4a002c6a70c9e 0x193c00b8001008a 0xe8c16b401b8d72) (w 0x400d8667001e 0xd6c34880190bce 0x6e00b80050d72 0x109c01587530cf9)))) (q (q (q (w 0x15142a381830e06 0xe141d187b3060e 0x6c1438667001e 0x5c0b683c70d72) (w 0x642f380050002 0x17200dc64f0d22 0xe740078667050e 0x6c36980c10072)) (q (w 0x1400b80010b82 0x193c34880190bce 0x6d41b981a68003 0x95c1fa80430602) (w 0xa4c001400588e6 0x17c451401b803e 0x544070861b08aa 0x22ac36481110216))) (q (q (w 0xb3c07540218006 0x9c044803c8057 0x1c7c09181fe8067 0xaec15e85870a1a) (w 0x183c2c9860910f2 0xa5400140358002 0x110201cc001003e 0x4e42aa86fd0302)) (q (w 0x15e4091834510ce 0x161c278850d0e3e 0xf0423f82550af6 0x401c8609006a) (w 0x194364801f0006 0x164197403d802e 0x186c06e84810092 0xfe00180ed0ec6))))))))) (q (q (q (q (q (q (w 0x27c220824100d9 0x1e0c1508555032a 0x48c2c9860f04ae 0x12419740458dfa) (w 0x3740178727014e 0xb1c3b1803f0502 0x1c7c33780450c16 0x11fc2c385810a1a)) (q (w 0xf0400080030156 0x19401c85cb002e 0x6c017c03d003e 0x8416682da8037) (w 0x407b85730152 0xfe00180170782 0x1e9401582cd01c9 0x40c0b580208057))) (q (q (w 0x3dc01f80a9051e 0xe741b480f90f92 0x127c337802b0c36 0xc05588790b02) (w 0xbc00d85cb0782 0x19400b8001007a 0xc01a80a48037 0x58430680650d92)) (q (w 0x98c30d4021802e 0x4a015c0ed0012 0x22d418081b3032a 0x4e00083f5038e) (w 0x186c1318099015d 0xac147402f8386 0x19bc01787270026 0x15ec2c08701093e)))) (q (q (q (w 0x400180ab10f2 0x842c9860f002e 0x19400d80390b96 0x2402680328027) (w 0x6e04282a48013 0x4e0098019003d 0x196a00dc2c70035 0x2240824021915e)) (q (w 0xec04f804b0042 0xa40ec402b831a 0xa6163801b01da 0x8f2015c0270056) (w 0xcc005807503c2 0xb1c02b801b054a 0x162c04f804b0ba2 0x3403d86fd0056))) (q (q (w 0x1c7c286857b09e2 0x160433786f90b0e 0x21e42c184b30efe 0x9c02c800300ca) (w 0x23c043856a8017 0xa402c865b0012 0x39c0494009804e 0x2c14380090037)) (q (w 0x2e032800d0006 0x9e150809f0171 0xec2d582790b15 0x1bf4002818d004e) (w 0x15ec278800d00f6 0x1be42c3871f0a1a 0x12cc3bf85810cde 0x2f2002c8790b06))))) (q (q (q (q (w 0x21c050813b01f6 0x7ac0c681ed116a 0xa632d80630042 0x2a4071869d02e5) (w 0x41404c80fb021e 0x3432d80630052 0xa643c85810cde 0xfd411182fd0305)) (q (w 0xd540d9804f02c6 0xe741b480370a46 0x10c014800f070a 0x127c2bd87890782) (w 0x11cc12b88790b02 0x14143801b0053 0x34001800b051e 0x5404f400580ca))) (q (q (w 0x1e441086fd0566 0xa3c16580e88017 0x16740108115020a 0x12ac005801b001e) (w 0x68c0ca811300ce 0x1541918739031a 0x30409f826300f2 0x1be43bf800502da)) (q (w 0x133424f866f0966 0x16042c1850d0e3e 0xf0400688790b0e 0x4c00181d100ca) (w 0x16000801f002e 0x27c05480fb0d29 0x1e5402586f30062 0x13c402182550272)))) (q (q (q (w 0x1bf428681230af6 0x2e43c85870e3e 0x260048029051d 0x27c025400b8016) (w 0x2c032400d8272 0x634010400b8006 0x98c28281b7001e 0x160438f849f00ca)) (q (w 0x4423f823b0b0e 0x2e001800b078e 0x73c0f083670059 0x5cc32d8041011a) (w 0x127c0048263001e 0xa1c03288790b02 0xc00980170016 0x14210842b003e))) (q (q (w 0x48c00640098002 0x161c38f86fd0a1a 0x9c03f400b90f2 0x17440238103051e) (w 0x1c7c09186fd0016 0xf0443c85870a1a 0x39c032858b0bae 0x10ac21080090bb6)) (q (w 0x5c0008003000a 0x7c00c801f0026 0x26029805a800b 0x1bd401d86a50039) (w 0xa1c27284eb09e2 0x68400f826f0296 0x240ec400b8002 0x80a004c0ed058e)))))) (q (q (q (q (w 0x143427182dd0046 0x68412288790b0e 0x402006c0650002 0x80c393808d03de) (w 0x43c271866f0e76 0x5842c385810092 0x196c006887900c6 0x62c0d082450012)) (q (w 0x1940a28001002e 0x2600980050032 0x204102822f0391 0x1c07d8111012a) (w 0x15cc03181f30152 0x40d0865b10d2 0xda41fa81b2800f 0xa3c003800f0382))) (q (q (w 0x514000818b0012 0x2c00f801900ca 0x4c00b80050006 0x10404180488013) (w 0x36415986630552 0xb2c154401185ba 0x284038804101e2 0x5840888049021e)) (q (w 0x80c39381ef0022 0x138c24f866f0a92 0x161c2c085850a1a 0x196c43c83c100c6) (w 0x5c0c581a1048a 0x6403281450002 0x202a008c013000a 0x153c21e8789016e)))) (q (q (w 0x7640668727004a 0x3c163839d0506 0x51400481750022 0x7c00c804300ca) (w 0xc00580010342 0x260098017000a 0x1a005c1a10169 0x5b4006828f0382)) (q (w 0x5c0048005015a 0x1443b9800b0026 0xc0d0816d0182 0x400b8009048a) (w 0x192000c065000a 0xc00c8001028a 0x1f000a 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2189 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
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
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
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
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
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
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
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
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  intro h30 h54 h56 h58 h62 h63 h89 h92 h105 h113 h124 h125 h127 h128
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u127 (R u124 (R u121 Z3026 121) 124) 127)
  have u126 := (R u62 Z3158 62)
  have u64 := (R u128 Z3264 128)
  have u112 := (R u128 (R u127 (R u124 Z3296 124) 127) 128)
  have u96 := (R u128 (R u127 (R u124 Z3297 124) 127) 128)
  have u5 := Z3893
  have u69 := Z3894
  have u122 := (R (R (R u121 (R (R (R Z2945 u89 89) u105 105) u113 113) 121) u123 123) u125 125)
  have u114 := (R u124 (R u122 (R u121 Z2974 121) 122) 124)
  have u106 := (R u124 (R u122 (R u121 Z2975 121) 122) 124)
  have u90 := (R u124 (R u122 (R u121 Z2976 121) 122) 124)
  have u116 := (R u128 (R u124 (R u122 Z3089 122) 124) 128)
  have u108 := (R u128 (R u124 (R u122 Z3090 122) 124) 128)
  have good : Claims4 f s2157844 := ⟨⟨⟨⟨⟨(R u1 Z17 1),Z1076,Z2557,(R Z3974 u114 114)⟩,⟨(R u71 (R Z333 u69 69) 71),(R (R (R Z1389 u89 89) u92 92) u123 123),(R u128 (R u127 Z3245 127) 128),(R Z4065 u96 96)⟩,⟨Z571,Z1787,Z3612,Z571⟩,⟨(R u1 Z814 1),(R Z2142 u58 58),Z3876,(R u1 Z814 1)⟩⟩,⟨⟨(R u1 Z40 1),(R u7 Z1137 7),(R u56 Z2648 56),Z3994⟩,⟨(R u65 Z415 65),Z1487,Z3339,Z4088⟩,⟨Z652,(R u101 Z1890 101),Z3665,Z652⟩,⟨Z882,Z2227,Z3907,Z882⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u56 Z1191 56),(R u56 Z2813 56),(R Z4021 u90 90)⟩,⟨Z459,(R Z1579 u63 63),Z3434,Z4117⟩,⟨(R u7 Z707 7),(R u101 Z1940 101),Z3756,(R u7 Z707 7)⟩,⟨Z950,(R u62 Z2341 62),(R Z3927 u114 114),Z950⟩⟩,⟨⟨Z186,(R u57 Z1254 57),(R u57 Z2926 57),(R Z4041 u106 106)⟩,⟨Z525,(R (R Z1632 u30 30) u64 64),Z3531,(R Z4153 u114 114)⟩,⟨Z758,Z2033,Z3823,Z758⟩,⟨Z1002,(R u127 Z2427 127),(R Z3951 u106 106),Z1002⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1103,(R (R Z2566 u54 54) u58 58),Z3982⟩,⟨(R u7 Z340 7),Z1396,Z3317,(R Z4069 u96 96)⟩,⟨(R Z593 u92 92),Z1814,Z3616,(R Z593 u92 92)⟩,⟨(R u65 Z843 65),Z2191,Z3881,(R u65 Z843 65)⟩⟩,⟨⟨(R u65 Z63 65),(R u7 Z1148 7),(R u56 Z2654 56),Z4003⟩,⟨Z440,(R (R Z1499 u89 89) u125 125),Z3373,(R Z4092 u114 114)⟩,⟨Z680,(R u101 Z1896 101),Z3707,Z680⟩,⟨Z902,Z2236,Z3913,Z902⟩⟩,⟨⟨Z141,(R u56 Z1200 56),(R (R u56 (R Z2880 u54 54) 56) u64 64),(R (R Z4025 u90 90) u106 106)⟩,⟨(R (R Z490 u90 90) u106 106),(R u127 Z1594 127),Z3445,(R Z4121 u114 114)⟩,⟨(R u7 Z722 7),(R u37 (R u7 Z1971 7) 37),Z3762,(R u7 Z722 7)⟩,⟨Z961,(R u62 Z2346 62),Z3939,Z961⟩⟩,⟨⟨Z285,(R Z1312 u58 58),(R u57 Z3013 57),Z4045⟩,⟨Z535,(R u37 (R u1 Z1678 1) 37),Z3566,Z535⟩,⟨Z770,(R u57 Z2067 57),Z3829,Z770⟩,⟨(R (R Z1020 u92 92) u116 116),Z2453,Z3955,(R (R Z1020 u92 92) u116 116)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1123,Z2616,Z3986⟩,⟨(R u71 Z366 71),Z1402,Z3322,(R (R Z4073 u96 96) u114 114)⟩,⟨(R (R Z598 u92 92) u108 108),(R (R Z1865 u108 108) u116 116),Z3632,(R (R Z598 u92 92) u108 108)⟩,⟨Z868,Z2214,Z3898,Z868⟩⟩,⟨⟨(R u65 Z70 65),(R u71 Z1163 71),(R u56 Z2666 56),Z4009⟩,⟨Z447,(R (R (R Z1552 u90 90) u96 96) u126 126),Z3384,Z4104⟩,⟨Z687,(R u37 Z1906 37),Z3713,Z687⟩,⟨Z926,(R u37 Z2294 37),Z3919,Z926⟩⟩,⟨⟨Z164,(R (R Z1232 u96 96) u120 120),(R (R u56 (R Z2885 u54 54) 56) u64 64),(R Z4029 u90 90)⟩,⟨Z499,Z1611,Z3488,(R (R Z4133 u106 106) u112 112)⟩,⟨(R u71 Z739 71),(R u101 (R u71 Z1997 71) 101),Z3776,(R u71 Z739 71)⟩,⟨Z970,(R (R (R Z2378 u106 106) u112 112) u126 126),Z3943,Z970⟩⟩,⟨⟨Z293,Z1360,(R u62 (R u57 Z3111 57) 62),Z4053⟩,⟨Z545,Z1726,Z3572,Z545⟩,⟨Z776,Z2124,Z3837,Z776⟩,⟨Z1034,(R Z2460 u64 64),(R Z3965 u96 96),Z1034⟩⟩⟩,⟨⟨⟨Z35,Z1128,(R (R (R Z2641 u113 113) u116 116) u123 123),(R Z3990 u106 106)⟩,⟨(R u71 Z370 71),Z1411,Z3328,Z4084⟩,⟨Z628,(R u37 Z1874 37),Z3651,Z628⟩,⟨Z878,(R (R (R Z2220 u105 105) u108 108) u123 123),(R Z3903 u90 90),Z878⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u71 Z1172 71),(R (R Z2748 u113 113) u125 125),(R Z4017 u90 90)⟩,⟨Z454,Z1556,Z3390,(R Z4108 u114 114)⟩,⟨Z702,(R u101 Z1934 101),Z3722,Z702⟩,⟨Z940,Z2329,Z3923,Z940⟩⟩,⟨⟨Z182,(R u57 Z1244 57),(R u57 Z2922 57),Z4037⟩,⟨Z519,(R (R Z1628 u30 30) u64 64),Z3512,(R Z4141 u114 114)⟩,⟨(R u71 Z746 71),(R u56 Z2025 56),Z3783,(R u71 Z746 71)⟩,⟨Z992,Z2389,Z3947,Z992⟩⟩,⟨⟨(R u71 Z321 71),Z1365,(R (R u62 (R (R (R Z3180 u30 30) u54 54) u58 58) 62) u64 64),Z4057⟩,⟨Z558,Z1751,Z3579,Z558⟩,⟨Z780,Z2135,Z3868,Z780⟩,⟨Z1054,(R u57 Z2497 57),Z3970,Z1054⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z1098 u30 30) u54 54),(R (R Z2562 u54 54) u58 58),Z3975⟩,⟨Z334,(R (R (R Z1390 u89 89) u92 92) u123 123),(R u128 (R u127 Z3246 127) 128),(R Z4066 u96 96)⟩,⟨Z572,Z1788,Z3613,Z572⟩,⟨(R u1 Z817 1),(R Z2143 u58 58),Z3877,(R u1 Z817 1)⟩⟩,⟨⟨(R u1 Z41 1),(R u7 Z1139 7),Z2650,(R Z3999 u90 90)⟩,⟨(R u65 Z418 65),(R (R Z1495 u89 89) u125 125),Z3351,(R Z4089 u112 112)⟩,⟨Z665,(R u101 Z1891 101),Z3666,Z665⟩,⟨Z884,Z2228,Z3908,Z884⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1193,(R u127 Z2843 127),(R Z4022 u90 90)⟩,⟨Z460,Z1590,Z3437,(R Z4118 u112 112)⟩,⟨(R u7 Z710 7),Z1957,Z3757,(R u7 Z710 7)⟩,⟨Z952,Z2342,(R Z3928 u114 114),Z952⟩⟩,⟨⟨Z187,Z1302,(R u57 Z2927 57),Z4042⟩,⟨Z526,(R u37 (R u1 Z1666 1) 37),Z3534,Z526⟩,⟨Z761,Z2050,Z3826,Z761⟩,⟨(R Z1017 u92 92),(R Z2430 u112 112),Z3952,(R Z1017 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1104,(R (R Z2567 u54 54) u58 58),Z3983⟩,⟨(R u7 Z342 7),Z1397,Z3318,(R (R Z4070 u96 96) u106 106)⟩,⟨(R (R Z595 u92 92) u108 108),Z1817,Z3617,(R (R Z595 u92 92) u108 108)⟩,⟨(R (R Z859 u89 89) u113 113),Z2193,Z3895,(R (R Z859 u89 89) u113 113)⟩⟩,⟨⟨(R u65 Z64 65),(R u7 Z1149 7),(R u56 Z2659 56),Z4005⟩,⟨Z443,Z1534,Z3375,Z4093⟩,⟨Z681,(R u101 Z1898 101),Z3708,Z681⟩,⟨(R (R Z915 u90 90) u114 114),Z2238,Z3915,(R (R Z915 u90 90) u114 114)⟩⟩,⟨⟨Z156,(R u56 Z1202 56),(R (R u56 (R Z2881 u54 54) 56) u64 64),(R Z4026 u90 90)⟩,⟨(R (R Z491 u90 90) u106 106),(R u127 Z1595 127),Z3446,Z4122⟩,⟨(R u7 Z725 7),(R u37 (R u7 Z1973 7) 37),Z3763,(R u7 Z725 7)⟩,⟨Z966,(R u62 Z2348 62),Z3940,Z966⟩⟩,⟨⟨Z287,(R (R Z1313 u30 30) u58 58),(R u57 Z3014 57),(R Z4050 u96 96)⟩,⟨Z538,(R u101 (R u65 Z1692 65) 101),Z3568,Z538⟩,⟨Z772,(R u57 Z2070 57),Z3830,Z772⟩,⟨(R (R Z1021 u92 92) u116 116),(R Z2456 u64 64),Z3960,(R (R Z1021 u92 92) u116 116)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1124,Z2618,Z3987⟩,⟨(R u71 Z367 71),Z1405,Z3323,(R Z4074 u96 96)⟩,⟨Z599,(R (R Z1868 u108 108) u116 116),Z3635,Z599⟩,⟨Z869,(R (R (R Z2217 u105 105) u108 108) u123 123),Z3899,Z869⟩⟩,⟨⟨(R u65 Z71 65),(R u71 Z1165 71),Z2700,(R Z4010 u112 112)⟩,⟨Z450,Z1553,Z3385,(R Z4105 u106 106)⟩,⟨Z699,(R u37 Z1912 37),Z3715,Z699⟩,⟨Z930,(R u101 Z2311 101),Z3920,Z930⟩⟩,⟨⟨Z179,(R (R Z1233 u96 96) u120 120),(R u57 Z2919 57),Z4034⟩,⟨Z503,Z1612,Z3505,(R (R Z4134 u106 106) u114 114)⟩,⟨(R u71 Z740 71),(R u101 (R u71 Z1999 71) 101),Z3778,(R u71 Z740 71)⟩,⟨Z971,(R (R (R Z2381 u106 106) u112 112) u126 126),Z3944,Z971⟩⟩,⟨⟨(R u7 Z305 7),Z1362,(R u62 (R u57 Z3112 57) 62),Z4054⟩,⟨Z546,Z1729,Z3574,Z546⟩,⟨Z777,Z2126,Z3854,Z777⟩,⟨Z1041,(R Z2461 u64 64),Z3966,Z1041⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1129,(R (R (R Z2642 u113 113) u116 116) u123 123),Z3991⟩,⟨Z386,(R Z1469 u30 30),Z3333,(R Z4085 u106 106)⟩,⟨Z631,(R u37 Z1883 37),Z3653,Z631⟩,⟨Z879,(R (R Z2222 u105 105) u123 123),(R Z3904 u90 90),Z879⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1182,(R (R (R Z2800 u114 114) u120 120) u126 126),(R Z4018 u90 90)⟩,⟨Z455,Z1558,Z3427,Z4109⟩,⟨Z703,(R u101 Z1936 101),Z3724,Z703⟩,⟨Z945,(R u62 Z2332 62),Z3924,Z945⟩⟩,⟨⟨Z183,(R u57 Z1245 57),(R u57 Z2923 57),Z4038⟩,⟨Z520,(R (R Z1629 u30 30) u64 64),Z3515,Z4142⟩,⟨(R u71 Z748 71),(R u56 Z2028 56),Z3784,(R u71 Z748 71)⟩,⟨Z993,(R Z2406 u63 63),Z3948,Z993⟩⟩,⟨⟨(R u71 Z322 71),Z1366,(R (R u62 (R (R Z3181 u30 30) u58 58) 62) u64 64),(R Z4058 u112 112)⟩,⟨Z559,(R (R Z1763 u106 106) u114 114),Z3589,Z559⟩,⟨Z785,(R Z2138 u58 58),Z3873,Z785⟩,⟨Z1058,(R u57 Z2499 57),(R Z3971 u106 106),Z1058⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z1100 u30 30) u54 54),(R (R Z2563 u54 54) u58 58),Z3980⟩,⟨(R u7 Z336 7),(R (R (R Z1391 u89 89) u92 92) u123 123),(R u128 (R u127 Z3247 127) 128),(R Z4067 u96 96)⟩,⟨Z577,Z1799,Z3614,Z577⟩,⟨(R u1 Z821 1),Z2170,Z3878,(R u1 Z821 1)⟩⟩,⟨⟨(R u1 Z43 1),(R u7 Z1143 7),Z2651,Z4000⟩,⟨(R u65 Z424 65),(R (R Z1496 u89 89) u125 125),Z3353,(R Z4090 u112 112)⟩,⟨(R Z675 u30 30),(R u101 Z1892 101),Z3670,(R Z675 u30 30)⟩,⟨Z887,Z2230,(R Z3909 u96 96),Z887⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u56 Z1197 56),(R u127 Z2850 127),(R Z4023 u90 90)⟩,⟨Z467,Z1591,Z3439,(R Z4119 u112 112)⟩,⟨(R u7 Z713 7),Z1958,Z3758,(R u7 Z713 7)⟩,⟨Z954,(R u62 Z2343 62),Z3929,Z954⟩⟩,⟨⟨(R Z269 u5 5),(R (R Z1310 u30 30) u58 58),(R u57 Z2928 57),(R Z4043 u112 112)⟩,⟨Z529,(R u37 (R u1 Z1672 1) 37),Z3563,Z529⟩,⟨Z764,(R (R Z2058 u112 112) u120 120),Z3827,Z764⟩,⟨(R (R Z1018 u92 92) u116 116),Z2444,(R Z3953 u112 112),(R (R Z1018 u92 92) u116 116)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1107,Z2594,(R Z3984 u96 96)⟩,⟨(R u7 Z344 7),Z1399,Z3319,(R Z4071 u96 96)⟩,⟨(R (R Z596 u92 92) u108 108),Z1818,Z3619,(R (R Z596 u92 92) u108 108)⟩,⟨Z864,Z2194,Z3896,Z864⟩⟩,⟨⟨(R u65 Z65 65),(R u71 Z1158 71),(R u56 Z2660 56),Z4007⟩,⟨Z444,(R (R (R Z1548 u90 90) u96 96) u126 126),Z3380,Z4094⟩,⟨Z682,(R u101 Z1901 101),Z3710,Z682⟩,⟨Z917,Z2241,Z3916,Z917⟩⟩,⟨⟨Z159,Z1209,(R (R u56 (R Z2883 u54 54) 56) u64 64),(R (R Z4027 u90 90) u112 112)⟩,⟨Z493,(R u127 Z1597 127),Z3458,Z4123⟩,⟨(R u71 Z733 71),(R u37 (R u7 Z1974 7) 37),Z3764,(R u71 Z733 71)⟩,⟨Z968,(R u62 Z2349 62),Z3941,Z968⟩⟩,⟨⟨Z289,(R (R Z1314 u30 30) u58 58),(R u57 Z3015 57),Z4051⟩,⟨Z540,(R u101 (R u65 Z1698 65) 101),Z3569,Z540⟩,⟨Z774,(R u57 Z2074 57),Z3832,Z774⟩,⟨(R (R Z1022 u92 92) u116 116),(R Z2458 u64 64),(R Z3962 u90 90),(R (R Z1022 u92 92) u116 116)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1126,Z2620,Z3988⟩,⟨(R u71 Z368 71),Z1406,Z3324,Z4079⟩,⟨Z605,(R (R Z1869 u108 108) u116 116),Z3644,Z605⟩,⟨Z873,(R (R Z2218 u105 105) u108 108),Z3900,Z873⟩⟩,⟨⟨Z87,(R u71 Z1169 71),(R Z2722 u54 54),(R Z4011 u114 114)⟩,⟨Z452,Z1554,Z3386,Z4106⟩,⟨Z700,(R u101 Z1932 101),Z3716,Z700⟩,⟨Z932,(R u101 Z2317 101),(R Z3921 u106 106),Z932⟩⟩,⟨⟨Z180,(R u57 Z1239 57),(R u57 Z2920 57),(R Z4035 u96 96)⟩,⟨Z512,Z1614,Z3509,(R Z4135 u106 106)⟩,⟨(R u71 Z742 71),(R u101 (R u71 Z2000 71) 101),Z3780,(R u71 Z742 71)⟩,⟨Z973,Z2382,(R Z3945 u96 96),Z973⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1363,(R u57 Z3123 57),Z4055⟩,⟨Z549,Z1732,Z3575,Z549⟩,⟨Z778,Z2130,Z3861,Z778⟩,⟨(R Z1049 u5 5),(R u57 Z2490 57),Z3967,(R Z1049 u5 5)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u7 Z1132 7),(R (R (R Z2644 u113 113) u116 116) u123 123),(R Z3992 u112 112)⟩,⟨(R u1 Z389 1),(R Z1470 u30 30),Z3335,(R Z4086 u106 106)⟩,⟨Z635,(R u37 (R Z1888 u5 5) 37),Z3661,Z635⟩,⟨Z880,Z2224,Z3905,Z880⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1187,Z2806,(R (R Z4019 u90 90) u96 96)⟩,⟨Z456,Z1559,Z3432,(R Z4114 u106 106)⟩,⟨Z704,(R u101 Z1937 101),Z3752,Z704⟩,⟨Z947,(R u62 Z2335 62),(R Z3925 u112 112),Z947⟩⟩,⟨⟨Z184,(R u57 Z1251 57),(R u57 Z2924 57),Z4039⟩,⟨Z522,(R (R Z1630 u30 30) u64 64),Z3519,(R (R Z4147 u112 112) u114 114)⟩,⟨(R u71 Z749 71),(R u56 Z2030 56),Z3786,(R u71 Z749 71)⟩,⟨Z995,(R Z2408 u63 63),Z3949,Z995⟩⟩,⟨⟨(R u71 Z330 71),Z1384,(R u62 (R (R (R Z3183 u30 30) u54 54) u58 58) 62),(R Z4059 u114 114)⟩,⟨Z569,Z1765,Z3591,Z569⟩,⟨Z795,(R Z2140 u58 58),Z3874,Z795⟩,⟨(R Z1072 u69 69),(R u57 Z2503 57),Z3972,(R Z1072 u69 69)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z1102 u30 30) u54 54),(R Z2565 u58 58),(R Z3981 u90 90)⟩,⟨(R u7 Z339 7),Z1395,(R u127 (R (R Z3263 u123 123) u125 125) 127),(R Z4068 u96 96)⟩,⟨Z583,Z1813,Z3615,Z583⟩,⟨(R u65 Z840 65),Z2189,Z3879,(R u65 Z840 65)⟩⟩,⟨⟨(R u1 Z44 1),(R u7 Z1146 7),(R u56 Z2653 56),(R Z4002 u96 96)⟩,⟨(R (R Z436 u89 89) u105 105),(R (R Z1498 u89 89) u125 125),Z3372,(R Z4091 u114 114)⟩,⟨(R Z678 u30 30),(R u101 Z1895 101),Z3689,(R Z678 u30 30)⟩,⟨Z891,Z2234,(R Z3910 u96 96),Z891⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1199,(R Z2855 u120 120),(R Z4024 u90 90)⟩,⟨Z477,(R u127 Z1592 127),Z3443,(R Z4120 u114 114)⟩,⟨(R u7 Z719 7),(R u37 (R u7 Z1962 7) 37),Z3759,(R u7 Z719 7)⟩,⟨Z958,(R u62 Z2345 62),Z3930,Z958⟩⟩,⟨⟨(R Z270 u5 5),(R (R Z1311 u30 30) u58 58),(R (R u57 Z2929 57) u58 58),(R Z4044 u114 114)⟩,⟨Z531,(R u37 (R u1 Z1677 1) 37),Z3564,Z531⟩,⟨Z768,(R (R Z2061 u112 112) u120 120),Z3828,Z768⟩,⟨(R Z1019 u116 116),Z2446,(R Z3954 u114 114),(R Z1019 u116 116)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1109,Z2615,Z3985⟩,⟨(R u71 Z365 71),Z1400,Z3321,(R (R Z4072 u96 96) u112 112)⟩,⟨(R (R Z597 u92 92) u108 108),Z1839,Z3620,(R (R Z597 u92 92) u108 108)⟩,⟨Z866,Z2196,Z3897,Z866⟩⟩,⟨⟨(R u65 Z69 65),(R u71 Z1161 71),Z2663,(R Z4008 u106 106)⟩,⟨Z446,(R (R (R Z1549 u90 90) u96 96) u126 126),Z3382,Z4103⟩,⟨Z684,(R u101 (R Z1904 u69 69) 101),Z3712,Z684⟩,⟨Z922,(R u37 Z2291 37),Z3918,Z922⟩⟩,⟨⟨Z163,Z1220,(R (R u56 Z2884 56) u64 64),(R (R Z4028 u90 90) u114 114)⟩,⟨Z496,(R u127 Z1598 127),Z3469,(R Z4132 u106 106)⟩,⟨(R u71 Z736 71),(R u101 (R u71 Z1988 71) 101),Z3775,(R u71 Z736 71)⟩,⟨Z969,(R (R (R Z2376 u106 106) u112 112) u126 126),(R Z3942 u90 90),Z969⟩⟩,⟨⟨Z290,Z1341,(R u62 (R u57 Z3110 57) 62),Z4052⟩,⟨Z541,Z1712,Z3570,Z541⟩,⟨Z775,(R u57 Z2076 57),Z3833,Z775⟩,⟨Z1023,(R Z2459 u64 64),Z3963,Z1023⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1127,Z2639,Z3989⟩,⟨(R u71 Z369 71),Z1408,Z3327,Z4082⟩,⟨(R Z621 u5 5),(R (R Z1870 u108 108) u116 116),Z3645,(R Z621 u5 5)⟩,⟨Z875,(R (R (R Z2219 u105 105) u108 108) u123 123),Z3901,Z875⟩⟩,⟨⟨Z88,(R u71 Z1171 71),(R u101 Z2742 101),Z4012⟩,⟨Z453,Z1555,Z3388,(R Z4107 u112 112)⟩,⟨Z701,(R u101 Z1933 101),Z3718,Z701⟩,⟨Z935,(R (R Z2325 u105 105) u125 125),(R Z3922 u106 106),Z935⟩⟩,⟨⟨Z181,(R u57 Z1242 57),(R u57 Z2921 57),Z4036⟩,⟨Z514,Z1623,Z3510,(R Z4140 u112 112)⟩,⟨(R u71 Z745 71),Z2011,Z3782,(R u71 Z745 71)⟩,⟨Z991,Z2383,Z3946,Z991⟩⟩,⟨⟨(R u71 Z320 71),Z1364,(R (R u62 (R (R Z3179 u54 54) u58 58) 62) u64 64),(R Z4056 u106 106)⟩,⟨Z552,Z1735,Z3578,Z552⟩,⟨Z779,Z2132,Z3866,Z779⟩,⟨Z1051,(R u57 Z2493 57),Z3968,Z1051⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u7 Z1135 7),(R (R Z2645 u116 116) u123 123),(R Z3993 u114 114)⟩,⟨(R u1 Z392 1),(R Z1472 u30 30),Z3337,Z4087⟩,⟨(R Z647 u69 69),(R u101 Z1889 101),Z3663,(R Z647 u69 69)⟩,⟨Z881,Z2225,Z3906,Z881⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u56 Z1189 56),(R u56 Z2807 56),(R Z4020 u90 90)⟩,⟨Z457,(R Z1577 u63 63),Z3433,(R Z4115 u106 106)⟩,⟨Z705,(R u101 Z1939 101),Z3754,Z705⟩,⟨Z948,(R u62 Z2339 62),(R Z3926 u112 112),Z948⟩⟩,⟨⟨Z185,(R u57 Z1253 57),(R u57 Z2925 57),Z4040⟩,⟨Z523,(R Z1631 u64 64),Z3530,(R Z4148 u112 112)⟩,⟨(R u71 Z751 71),(R u56 Z2031 56),Z3801,(R u71 Z751 71)⟩,⟨Z996,(R u127 Z2420 127),Z3950,Z996⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z1388 u89 89) u92 92),(R (R u62 (R (R (R Z3184 u30 30) u54 54) u58 58) 62) u64 64),Z4060⟩,⟨Z570,Z1773,Z3610,Z570⟩,⟨(R (R Z808 u96 96) u112 112),(R Z2141 u58 58),Z3875,(R (R Z808 u96 96) u112 112)⟩,⟨(R Z1075 u69 69),Z2551,(R Z3973 u112 112),(R Z1075 u69 69)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
