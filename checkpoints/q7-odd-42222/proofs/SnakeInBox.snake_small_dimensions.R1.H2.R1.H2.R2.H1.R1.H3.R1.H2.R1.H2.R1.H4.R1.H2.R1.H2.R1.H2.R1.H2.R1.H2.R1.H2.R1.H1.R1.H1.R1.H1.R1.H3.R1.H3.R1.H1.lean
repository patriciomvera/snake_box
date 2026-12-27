import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2478455 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 138552827412566) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 7449485359) (lf 1794139) (lf 3359079)) (node (lf 82814444134824463330082835) (lf 855785096552530070) (lf 108203214782563847118798918) (lf 85772107743256)) (node (lf 102815008792731) (lf 4362592289) (lf 62129856929839) (lf 109962706092076)) (node (lf 99517145063587) (lf 14832738445) (lf 3326217) (lf 14227767360))) (node (node (node (lf 581639) (lf 17047535718) (lf 581639) (lf 581639)) (lf 35737416572945) (lf 139103053766813) (lf 3359091)) (node (lf 99516071190675) (lf 1116994424628641944) (lf 62129454243941) (lf 136349643374616)) (node (lf 8117288054694580748428) (lf 117111747322053) (lf 1007667) (lf 13087703092)) (node (lf 30239724216359) (lf 123709085524113) (lf 3326241) (lf 15033983072))) (node (node (lf 900812294652502150) (lf 12550840499) (lf 6510223393) (lf 3383707)) (node (lf 47832447000599) (lf 8389091373) (lf 136904835916005) (lf 123155772080156)) (node (lf 53330676293661) (lf 44535120453641) (lf 16712007864) (lf 109963377180726)) (node (lf 1384489) (lf 117112149942421) (lf 3506487) (lf 125357748158536))) (node (node (lf 1187857) (lf 101167217918116) (lf 1876069) (lf 1695879)) (node (lf 18143619768329) (lf 35738356244535) (lf 68726792478821) (lf 13892911144)) (node (lf 12013838499) (lf 1679555) (lf 2089198) (lf 12482895930)) (node (lf 95669055742114) (lf 6510272585) (lf 3227975) (lf 16913129596)))) (node (node (node (node (lf 1597587) (lf 15033303136) (lf 1597587) (lf 1597587)) (lf 12819243183) (lf 120960977617050) (lf 3162479)) (node (lf 14161191059) (lf 101717107974313) (lf 131407277777123) (lf 100065759117336)) (node (lf 120409073885339) (lf 811075) (lf 140203773452463) (lf 117659287601196)) (node (lf 125906229436579) (lf 647239) (lf 3260687) (lf 15435874368))) (node (node (node (lf 1630343) (lf 138555109113976) (lf 1630343) (lf 1630343)) (lf 97318524526761) (lf 139103322218701) (lf 3375481)) (node (lf 117110136283283) (lf 105015911211163) (lf 62129454243881) (lf 94568469331996)) (node (lf 990879889489035404) (lf 954875284611965122) (lf 1859763) (lf 116560312827956)) (node (lf 88859811120685952352403462) (lf 5704933395) (lf 3375401) (lf 15436636262))) (node (node (lf 112161729937549) (lf 12282388643) (lf 123709823778976) (lf 11275395112)) (node (lf 118207768879251) (lf 8389140533) (lf 136904835915945) (lf 136349911810076)) (node (lf 123705863954589) (lf 114912455614601) (lf 16712007864) (lf 117659958689846)) (node (lf 10920940892388331913224) (lf 117112082825364) (lf 3326269) (lf 17047289928))) (node (node (lf 10805715085) (lf 101167217803412) (lf 13134568226422339960868) (lf 15033171975)) (node (lf 84122774184073) (lf 34638576148511) (lf 68727060930637) (lf 125355600674856)) (node (lf 1351717) (lf 1679437) (lf 17114710206) (lf 123157785346106)) (node (lf 97318390292621) (lf 5839069209) (lf 3342667) (lf 123159530176596)))) (node (node (node (node (lf 2483101701) (lf 126459138850916) (lf 2483101701) (lf 2483101701)) (lf 12819226791) (lf 68725987057693) (lf 3309935)) (node (lf 7748434236364146507923) (lf 136901614297257) (lf 131407143526567) (lf 109961363914776)) (node (lf 981886983952621714) (lf 1859779) (lf 13577312605488510992432) (lf 11543642156)) (node (lf 125906229502117) (lf 1958095) (lf 3424531) (lf 2080832))) (node (node (lf 40134926082057) (lf 3691421747) (lf 121510330736797) (lf 3473785)) (node (lf 117110136348821) (lf 4362559541) (lf 62129454227529) (lf 10469507100)) (node (lf 10805829783) (lf 1630279) (lf 8121147479) (lf 126455917625396)) (node (lf 127005338443943) (lf 14698602707) (lf 3522857) (lf 16912449603))) (node (node (lf 9961593105864873607174) (lf 6863008549520194945170) (lf 6913040483) (lf 12214919222)) (node (lf 100615985488019) (lf 3557138461) (lf 128108474212521) (lf 98967321215016)) (node (lf 123705863938193) (lf 8560226109437932765320) (lf 2072701) (lf 12214730806)) (node (lf 6789194545579406164104) (lf 5839052823) (lf 3408193) (lf 15033172047))) (node (node (lf 11879456905) (lf 11437512784544503578662) (lf 130307497435301) (lf 15436144742)) (node (lf 6789122479188201341064) (lf 140200551866551) (lf 139104127590573) (lf 138549740404776)) (node (lf 55528357437477) (lf 7315628109) (lf 3252619) (lf 136351925076026)) (node (lf 130304007577765) (lf 6510256153) (lf 3391829) (lf 136353669906516)))) (node (node (node (node (lf 4630814725) (lf 17047519332) (lf 4630814725) (lf 4630814725)) (lf 62125695688745) (lf 139103322218715) (lf 3441009)) (node (lf 46732801155093) (lf 136901614280857) (lf 1044962122311188646) (lf 123155503644696)) (node (lf 86322065875085) (lf 55530236715013) (lf 1007735) (lf 100067638165556)) (node (lf 1026919682631049378) (lf 62128917192721) (lf 3473689) (lf 14228676692))) (node (node (lf 110512261177481) (lf 3959873587) (lf 8265136760400524181660) (lf 3391869)) (node (lf 954862087519248530) (lf 3959857197) (lf 66528037642313) (lf 10469629980)) (node (lf 12819095703) (lf 7896134315035445444742) (lf 7986667575) (lf 17047126068)) (node (lf 127005875364007) (lf 1744981) (lf 3522869) (lf 13422420040))) (node (node (lf 1302663) (lf 101716973740197) (lf 15504023779) (lf 1105984)) (node (lf 7896026205551489900678) (lf 11658630516849915559964) (lf 7449960547) (lf 11274838056)) (node (lf 1008894837821472912) (lf 647245) (lf 2072812) (lf 12482773050)) (node (lf 96218878664867) (lf 14430027926) (lf 3547567) (lf 1695856))) (node (node (lf 14027202705) (lf 105015777091751) (lf 1062975421309026468) (lf 16912449543)) (node (lf 828750302635278472) (lf 140200551833759) (lf 130307430383788) (lf 102266124582956)) (node (lf 55528894341157) (lf 14832738501) (lf 3482023) (lf 1597504)) (node (lf 1062946280693907596) (lf 8120967241) (lf 3391845) (lf 125358687682646))))) (node (node (node (node (node (lf 1204359) (lf 17047404630) (lf 1204359) (lf 1204359)) (lf 7449468967) (lf 14832853203) (lf 3408231)) (node (lf 10134659219) (lf 828762948696850582) (lf 108203214782563847118798886) (lf 92369177608216)) (node (lf 120407194837147) (lf 1441187619047604256) (lf 62129856897071) (lf 11543371820)) (node (lf 125905424130211) (lf 15906480269) (lf 3162383) (lf 14362001472))) (node (node (node (lf 1122439) (lf 16643981424) (lf 1122439) (lf 1122439)) (lf 62126769446953) (lf 123709890928845) (lf 3391859)) (node (lf 117108257235091) (lf 1116994424494424216) (lf 66527500755045) (lf 138548666662936)) (node (lf 990879889489084564) (lf 125907840344261) (lf 811059) (lf 109963242962996)) (node (lf 56628540153895) (lf 941365585509941392) (lf 3309861) (lf 15301640259))) (node (node (lf 95118293082253) (lf 12148170915) (lf 15101296848) (lf 10201653272)) (node (lf 47832446984211) (lf 8389091357) (lf 128108608659657) (lf 125354795368476)) (node (lf 53330676293657) (lf 44535120437257) (lf 2039992) (lf 12214460470)) (node (lf 10920940892388331929636) (lf 121510330671253) (lf 3522871) (lf 13422690376))) (node (node (lf 2214731785) (lf 101167217918100) (lf 13134568226422340206660) (lf 14228185172)) (node (lf 1677910025) (lf 35738356211759) (lf 59930565189677) (lf 116559507521576)) (node (lf 15235063971) (lf 1794253) (lf 17114710206) (lf 13893058618)) (node (lf 102266259734699) (lf 8120967255) (lf 3342663) (lf 2080847)))) (node (node (node (node (lf 1597603) (lf 136354475212896) (lf 1597603) (lf 1597603)) (lf 16040468655) (lf 1810525) (lf 3211631)) (node (lf 10403111059) (lf 101717107974297) (lf 128108608643271) (lf 102264782405656)) (node (lf 120409073868947) (lf 1614019) (lf 131407076245678) (lf 123156845821996)) (node (lf 99517413531813) (lf 909391) (lf 3293455) (lf 917568))) (node (node (node (lf 1122313) (lf 17047683192) (lf 1122313) (lf 1122313)) (lf 97318390276241) (lf 123709890863261) (lf 3408249)) (node (lf 99516339658901) (lf 104466155454634) (lf 66527500754985) (lf 98966515908636)) (node (lf 2214846487) (lf 1026932878649893058) (lf 1728691) (lf 117659824472116)) (node (lf 100616656707747) (lf 14430150867) (lf 3408169) (lf 1597552))) (node (node (lf 647185) (lf 12282388627) (lf 15101198496) (lf 11543830572)) (node (lf 100615985504407) (lf 4362444829) (lf 128108608430249) (lf 138548935098396)) (node (lf 123705863954585) (lf 128107132035209) (lf 8389615723) (lf 123157516910646)) (node (lf 101716705222823) (lf 990909030104334484) (lf 3277119) (lf 14227767375))) (node (node (lf 11879456909) (lf 1499191) (lf 130307766132963) (lf 15033491552)) (node (lf 101715094462613) (lf 11732417495893935505438) (lf 68727060930605) (lf 126455112319016)) (node (lf 29139809902627) (lf 5436448837) (lf 3162371) (lf 125356808634426)) (node (lf 95119232770189) (lf 8120885273) (lf 3211601) (lf 125358553464916)))) (node (node (node (node (lf 4630585349) (lf 15301738596) (lf 4630585349) (lf 4630585349)) (lf 16040452263) (lf 68725718556749) (lf 3342703)) (node (lf 1220629) (lf 136901614297241) (lf 131407143297191) (lf 10201194520)) (node (lf 1286173) (lf 1613893) (lf 111225344864161882050265136) (lf 136350985551916)) (node (lf 810742502202319010) (lf 1712209) (lf 3490067) (lf 13422362691))) (node (node (lf 79791760533807327459983364) (lf 3959857203) (lf 139103053717661) (lf 3539321)) (node (lf 810733705035423890) (lf 4362559533) (lf 62129454227497) (lf 10469531676)) (node (lf 12819112095) (lf 56630687899719) (lf 8121147447) (lf 12080513076)) (node (lf 127005875314855) (lf 14430134419) (lf 3375413) (lf 16913031292))) (node (node (lf 1187975) (lf 1482805) (lf 7181475939) (lf 12482723847)) (node (lf 118209782145171) (lf 8389042221) (lf 136904835670185) (lf 100066832859176)) (node (lf 123705863905425) (lf 1044945627757707400) (lf 8389615709) (lf 136351656640566)) (node (lf 8560118009301034123428) (lf 14430126278) (lf 3440961) (lf 15301640271))) (node (node (lf 14026940553) (lf 11437512784544503578646) (lf 1062977070778040516) (lf 917511)) (node (lf 720660063086346376) (lf 140200551866543) (lf 130307497500845) (lf 17047027752)) (node (lf 29139809902597) (lf 14027432133) (lf 3293443) (lf 138550948364346)) (node (lf 130303739076749) (lf 8120868937) (lf 3318163) (lf 138552693194836)))) (node (node (node (node (lf 73735) (lf 15435956326) (lf 73735) (lf 73735)) (lf 35737416605737) (lf 123709890977949) (lf 3457393)) (node (lf 46732801122309) (lf 136901614182553) (lf 1071984270166769830) (lf 125354526933016)) (node (lf 121506572230805) (lf 55531042086981) (lf 974947) (lf 102266661453876)) (node (lf 1026919682631073957) (lf 101553310987325458780586000) (lf 3178785) (lf 14362001475))) (node (node (lf 110512261243017) (lf 3691405347) (lf 9298167940976811278492) (lf 3416479)) (node (lf 1237015) (lf 3959857181) (lf 66528037642281) (lf 13892812828)) (node (lf 1318945) (lf 8486430125394151096454) (lf 2039929) (lf 102266795671606)) (node (lf 6715398561535624495238) (lf 51132995625029) (lf 3359031) (lf 116561655005256))) (node (node (lf 1433735) (lf 101716973740181) (lf 15369789603) (lf 1597575)) (node (lf 7896026205551422750854) (lf 11658900736126495326236) (lf 8255299691) (lf 13087604776)) (node (lf 1335331) (lf 745551) (lf 2072796) (lf 12482797626)) (node (lf 102816082665643) (lf 118211594469526) (lf 3178821) (lf 16643981391))) (node (node (lf 7674638256168252833928) (lf 105015777091735) (lf 1062977070777794724) (lf 16912539772)) (node (lf 828750302635262088) (lf 860289795624386718) (lf 138554371571884) (lf 11543248940)) (node (lf 55528894275589) (lf 15906480325) (lf 3547567) (lf 13422362688)) (node (lf 1062944631225090188) (lf 6510157849) (lf 3424613) (lf 126458199326806))))) (node (node (node (node (node (lf 1335431) (lf 125359358771296) (lf 1335431) (lf 1335431)) (lf 11879702699) (lf 14832853147) (lf 3457383)) (node (lf 10403094675) (lf 855785096552431766) (lf 108203214755541699262988326) (lf 94568200896536)) (node (lf 102814874558611) (lf 565315) (lf 13503521126143666798638) (lf 13892943916)) (node (lf 99517413499043) (lf 8707854109071898083468) (lf 3211535) (lf 15033172032))) (node (node (node (lf 1237127) (lf 16912449648) (lf 1237127) (lf 1237127)) (lf 62125695639569) (lf 139103322218709) (lf 3539315)) (node (lf 99516339626131) (lf 1531963) (lf 57731273498665) (lf 17046896664)) (node (lf 990879889489084556) (lf 125908377215173) (lf 13651140118577370775602) (lf 12080242740)) (node (lf 56628540137507) (lf 1008921229322190992) (lf 3326245) (lf 15302418532))) (node (node (lf 112710479126669) (lf 12148170899) (lf 123709823778976) (lf 10469212167)) (node (lf 87421443301523) (lf 4362510381) (lf 128108608659625) (lf 126454307012636)) (node (lf 87046200935750735069642768) (lf 114912455614661) (lf 16712007864) (lf 13893025846)) (node (lf 10920940888539839889416) (lf 120960574963908) (lf 3244349) (lf 136352864600136))) (node (node (lf 3288473609) (lf 828761849185206420) (lf 13134568226422340206628) (lf 14362001415)) (node (lf 18143619751945) (lf 35738356211743) (lf 68727060930661) (lf 117659019165736)) (node (lf 15235113123) (lf 1794243) (lf 2089150) (lf 116560715481146)) (node (lf 102266259726498) (lf 6510272537) (lf 3195211) (lf 2080975)))) (node (node (node (node (lf 106663500726406) (lf 138553498501216) (lf 106663500726406) (lf 106663500726406)) (lf 12819226795) (lf 68725718605909) (lf 3244399)) (node (lf 12013756563) (lf 136901614297269) (lf 131407277777095) (lf 10201071640)) (node (lf 837756402579759250) (lf 1630403) (lf 139654017433774) (lf 125355869110316)) (node (lf 125905692598437) (lf 1712335) (lf 3326223) (lf 16643981376))) (node (node (node (lf 22541666164741) (lf 17047715964) (lf 22541666164741) (lf 22541666164741)) (lf 97318457376912) (lf 139103322218653) (lf 3424633)) (node (lf 117108525703317) (lf 104466155454618) (lf 57731273269289) (lf 100066027552796)) (node (lf 4228112407) (lf 1026937276696404162) (lf 15168323762) (lf 123157382692916)) (node (lf 127004935774371) (lf 14698586323) (lf 3424553) (lf 16643981379))) (node (node (lf 647199) (lf 12550824099) (lf 123709823778976) (lf 12080021511)) (node (lf 118208171548823) (lf 8389140525) (lf 136904835899593) (lf 17046929436)) (node (lf 88521223381137) (lf 1044949476249747652) (lf 8389615707) (lf 125356540198966)) (node (lf 128105521160357) (lf 120960574849172) (lf 3350935) (lf 14228774996))) (node (node (lf 14026940557) (lf 65425170161703) (lf 125909316706469) (lf 15301640199)) (node (lf 101715631349911) (lf 105015911309487) (lf 68726792429613) (lf 11275206696)) (node (lf 55528088969251) (lf 7315529805) (lf 3195139) (lf 126456320278586)) (node (lf 130303739125925) (lf 6510256201) (lf 3244369) (lf 126458065109076)))) (node (node (node (node (lf 2483200005) (lf 136354743648356) (lf 2483200005) (lf 2483200005)) (lf 16040583343) (lf 68725718556701) (lf 3375473)) (node (lf 46730922074131) (lf 101716973658265) (lf 1071984270166999238) (lf 116558433779736)) (node (lf 88521223397525) (lf 55530505183301) (lf 13577312605488242360368) (lf 138550008840236)) (node (lf 1026915284316102818) (lf 62128917192781) (lf 3178773) (lf 13423370312))) (node (node (lf 92919001391241) (lf 3557187619) (lf 139103053652125) (lf 3187075)) (node (lf 954848893111279762) (lf 4362559517) (lf 66527500738601) (lf 13087506460)) (node (lf 10671579287) (lf 98530627489893313900199942) (lf 7986798679) (lf 136351522422836)) (node (lf 127005338427555) (lf 14698569875) (lf 3391797) (lf 2080835))) (node (node (lf 1302673) (lf 3557072917) (lf 6778806307) (lf 12483354682)) (node (lf 6715326495144419672198) (lf 8389042205) (lf 1049465172316979368) (lf 102265856147496)) (node (lf 725166411895472272) (lf 1044949476249747592) (lf 1711436586065690716) (lf 138550679928886)) (node (lf 8560081976655523119240) (lf 14430126230) (lf 3473729) (lf 15435874383))) (node (node (lf 11879587985) (lf 11437512780695877238806) (lf 1062977070778040484) (lf 1106032)) (node (lf 828750302635278484) (lf 140200551866527) (lf 139104127393965) (lf 98967589650476)) (node (lf 55528894308389) (lf 14832771277) (lf 3350935) (lf 17047175226)) (node (lf 792728653582860428) (lf 5704851481) (lf 3514795) (lf 17047388244)))) (node (node (node (node (lf 188423) (lf 136354877866086) (lf 188423) (lf 188423)) (lf 62125695672361) (lf 139103053766869) (lf 3482023)) (node (lf 83418980732527781374738436) (lf 833265998702641304) (lf 1071983720075411622) (lf 126454038577176)) (node (lf 88521223348365) (lf 55531042021381) (lf 974899) (lf 12080119860)) (node (lf 1368103) (lf 123709085556937) (lf 3211553) (lf 14362894422))) (node (node (lf 756688309946753158) (lf 3691405331) (lf 9298154428528259072156) (lf 3441021)) (node (lf 30238247673875) (lf 8389091381) (lf 62129453998121) (lf 116558702215196)) (node (lf 53330676293663) (lf 8486466157489704943750) (lf 206716307161192) (lf 12214337590)) (node (lf 8486285992611741450374) (lf 12544200348022960848916) (lf 3408183) (lf 117661166649416))) (node (node (lf 1433759) (lf 99517816152213) (lf 15504007331) (lf 13422878792)) (node (lf 1253401) (lf 11658900732827557789724) (lf 1941613) (lf 109962437656616)) (node (lf 11208532131) (lf 876623) (lf 16980476124) (lf 13087752250)) (node (lf 102815948431523) (lf 8120885333) (lf 3227973) (lf 16644694136))) (node (node (lf 1204243) (lf 105015642742935) (lf 1892455) (lf 2080775)) (node (lf 1269787) (lf 1144019321196232862) (lf 1957999) (lf 11543273516)) (node (lf 88253503491431971867082756) (lf 13758931085) (lf 3178761) (lf 647232)) (node (lf 1062946280693858444) (lf 8120967193) (lf 3457381) (lf 14362214486))))) (node (node (node (node (node (lf 1335443) (lf 126458870415456) (lf 1335443) (lf 1335443)) (lf 11879702695) (lf 14698569883) (lf 3539303)) (node (lf 12013707411) (lf 855784546461073558) (lf 108203214782563847118569510) (lf 98966247473176)) (node (lf 120407060603027) (lf 581699) (lf 13503516619794991923246) (lf 116559775957036)) (node (lf 125905692565667) (lf 663631) (lf 3244303) (lf 15301640256))) (node (node (node (lf 1368199) (lf 2080880) (lf 1368199) (lf 1368199)) (lf 62126769446929) (lf 123709890928797) (lf 3252619)) (node (lf 117108525670547) (lf 105015911276699) (lf 66528037642343) (lf 92369446043676)) (node (lf 990878240020267148) (lf 125908377247941) (lf 1859795) (lf 13893009460)) (node (lf 56628540203047) (lf 1728595) (lf 3326247) (lf 15435874371))) (node (node (lf 112711552966797) (lf 12550856883) (lf 15101296800) (lf 10470088732)) (node (lf 100615582834835) (lf 4362510365) (lf 136904835915977) (lf 10469900316)) (node (lf 88521357631641) (lf 128106595147973) (lf 16712007864) (lf 116560447045686)) (node (lf 10920940892388331929608) (lf 120960574963860) (lf 3277117) (lf 138551887888456))) (node (node (lf 5435957257) (lf 99517749035156) (lf 13134550210374361710628) (lf 14362402902)) (node (lf 10330320810210796666888) (lf 34638576148527) (lf 62129722662957) (lf 123156577386536)) (node (lf 8338730055520019054755) (lf 119860593524930) (lf 17114710206) (lf 117660227125306)) (node (lf 1417261) (lf 8120885321) (lf 3244363) (lf 117661971955796)))) (node (node (node (node (lf 1409359877) (lf 17047486560) (lf 1409359877) (lf 1409359877)) (lf 16040452267) (lf 68725987057749) (lf 3285391)) (node (lf 14161240211) (lf 101717107875993) (lf 131407277777063) (lf 13087473688)) (node (lf 981871590655615122) (lf 1728707) (lf 13577312605488510992464) (lf 126455380754476)) (node (lf 125906229469349) (lf 1695943) (lf 3358995) (lf 16912449600))) (node (node (lf 22541666230281) (lf 1466419) (lf 139103053717709) (lf 3449251)) (node (lf 117110136316053) (lf 102816283967642) (lf 66528037642341) (lf 102265050841116)) (node (lf 10805829787) (lf 1026937276964839618) (lf 8121147495) (lf 125356405981236)) (node (lf 100617059377319) (lf 14295916691) (lf 3457321) (lf 16644595832))) (node (node (lf 647215) (lf 12550824083) (lf 1859683) (lf 12080701492)) (node (lf 118209782161559) (lf 8389140509) (lf 136904835899561) (lf 94569274638376)) (node (lf 123705863938201) (lf 936859236700815496) (lf 8389615675) (lf 126456051843126)) (node (lf 128105521225897) (lf 1761367) (lf 3375425) (lf 14362001487))) (node (node (lf 10805715081) (lf 11437260579116744491030) (lf 130307766132901) (lf 15301927012)) (node (lf 101715631349909) (lf 105015911309471) (lf 139104127590605) (lf 136350717116456)) (node (lf 24741763391493) (lf 6241755205) (lf 3227907) (lf 12483166266)) (node (lf 130303739125901) (lf 8120967253) (lf 3342673) (lf 14227996756)))) (node (node (node (node (lf 4630683653) (lf 138553766936676) (lf 4630683653) (lf 4630683653)) (lf 1450033) (lf 123709890978005) (lf 3408241)) (node (lf 46732801122323) (lf 136901614280873) (lf 1071984270166999206) (lf 117657945423896)) (node (lf 121506840682651) (lf 55531042054213) (lf 13577312604388730732592) (lf 17047060524)) (node (lf 1026919682362613922) (lf 62128917192777) (lf 3375385) (lf 1597519))) (node (node (lf 110511187435657) (lf 3557187603) (lf 9298167940976811344076) (lf 3219847)) (node (lf 954862087250813074) (lf 8389140539) (lf 57731139051561) (lf 109961632350236)) (node (lf 12819095707) (lf 127008023060679) (lf 7986798647) (lf 138550545711156)) (node (lf 127005875298467) (lf 8043744303020015894674) (lf 3473717) (lf 2080963))) (node (node (lf 1433745) (lf 1387137825643986964) (lf 6913024035) (lf 524295)) (node (lf 7895918115861830975622) (lf 8388976669) (lf 1117020815994978472) (lf 11274813480)) (node (lf 1008894837821505680) (lf 1044949476249731208) (lf 16980476124) (lf 17047142454)) (node (lf 8560118005452542083208) (lf 118211594469526) (lf 3522881) (lf 917583))) (node (node (lf 14027071633) (lf 11437512784544503480342) (lf 1044961022799544484) (lf 16644104312)) (node (lf 828746454143238280) (lf 140200551833775) (lf 138554371768524) (lf 100067101294636)) (node (lf 55528088969221) (lf 15906513101) (lf 3416479) (lf 548928)) (node (lf 1062946280693907620) (lf 8120868889) (lf 3375461) (lf 123159664394326)))) (node (node (node (node (lf 319495) (lf 138553901154406) (lf 319495) (lf 319495)) (lf 62126769446957) (lf 121510733455517) (lf 3539313)) (node (lf 86321931657363) (lf 1116994424628740264) (lf 1908841) (lf 10201464856)) (node (lf 720662262378037388) (lf 97926090784102505085681668) (lf 1007715) (lf 12080144436)) (node (lf 30239321546787) (lf 123709085556881) (lf 3244321) (lf 15033172035))) (node (node (lf 900803498022609030) (lf 12282405043) (lf 1843297) (lf 3473789)) (node (lf 30238650343447) (lf 3959791645) (lf 66527500509225) (lf 117658213859356)) (node (lf 35736342732825) (lf 1646665) (lf 2040040) (lf 13087719478)) (node (lf 8486322024707362447494) (lf 121510330785989) (lf 3473719) (lf 123158724870216))) (node (node (lf 927837191354318982) (lf 101716973625493) (lf 1035953273856082082) (lf 1105999)) (node (lf 18143619768341) (lf 1564735) (lf 62129722712165) (lf 11274936360)) (node (lf 11476967587) (lf 12175328519692063703106) (lf 16980476124) (lf 109963645616186)) (node (lf 102816082649251) (lf 5839167513) (lf 3211591) (lf 16912449615))) (node (node (lf 1543675923) (lf 855785096552530086) (lf 65428391780391) (lf 2080903)) (node (lf 87421711769747) (lf 1144019320927797406) (lf 62129856929895) (lf 13087637548)) (node (lf 95119098552483) (lf 15906611405) (lf 3227913) (lf 1695808)) (node (lf 4228259887) (lf 8120770585) (lf 3539301) (lf 136353804124246))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f9c417c3250789 0x20c61f183f90f7a 0x20ce3f383e30fd1 0x20d61f183fd0d2d) (w 0x20de3fb83e70f7d 0x20dc1f183f90f79 0x69c2818482906f 0x108421a83669073)) (q (w 0x20f614b85449077 0x20fe0a8814900bd 0x18ac420c63b0b69 0x211631d862a9087) (w 0x155a423c109055d 0x189c2f34849884a 0x212e000835f0ade 0x213602a805705f5))) (q (q (w 0x213e20c842906cd 0x214620e842f06cd 0x17f2429c57b0bad 0x215e2db88558c3a) (w 0x15be00085710add 0x1442b686370b09 0x18bc2e945718002 0x216e003819490b3)) (q (w 0x173c2ddc6410b75 0x217e320860090bb 0x1502430c3b50a59 0x16ec3144863851a) (w 0x219e149854290cb 0x1ea31cc63b0c71 0x15ec31948698056 0xf6e1d583da90d7)))) (q (q (q (w 0x15d602885750b19 0x1636057829504d1 0x9d2436c40b0aa9 0x21be29b84830a46) (w 0x1492438c0b104cd 0x54c02f46218c42 0x28c1d783c690e7 0x21de1d583d290eb)) (q (w 0x1ef243cc57b0b71 0x106c1b347bd87d6 0x68c241487b8856 0x21fe26e855890fb) (w 0x157a440c3ad0a59 0xeac1ea48838866 0x4d404580d4910b 0x11642628496910f))) (q (q (w 0x222e317862c9113 0xa022bdc57b0b85 0x2a413145c3818e 0x18e430b488d848a) (w 0x22462608540911f 0x156a449c2df0ac9 0x21442ad48958866 0x225e21383c690a3)) (q (w 0x35a44cc45b0a59 0x226e13f82830272 0xd7c2c286370bc9 0x190430a489d80a2) (w 0x22860b1852c913f 0x16a2451c45b08ed 0x133c2a448a58b76 0x130429f48a7852e))))) (q (q (q (q (w 0x22ae14685429153 0x134414a818f03ad 0xa6414a86ee915b 0x22c614a86d6915f) (w 0x32459c4cd0a91 0x17ea45ac75d0caa 0xebc04845fb8c5e 0x22e6051800c916f)) (q (w 0x22ee33187cd00bd 0x3245ec4a70a79 0x128c29e47998f32 0x23062698548917f) (w 0x157a461c2950e39 0x13c42ac48c589e2 0x15dc2e88302918f 0x28413148c98bf2))) (q (q (w 0x2a445b48cb848a 0x233e257853c919b 0xc0c2eb886b0a79 0x18ac45f45d7895e) (w 0xf222bbc5f90aee 0x21ae293845b1172 0xd541a98373065d 0x22fe1d683c69173)) (q (w 0x982468c24304c1 0x18ec2fc48d38302 0x11da46bc61711ab 0x17e246cc32510d6) (w 0x18ec30b45f9908a 0xd522f8c5170be2 0xa0a46dc38d071e 0x17a46ec1ab0492)))) (q (q (q (w 0x238610488df8266 0x119a471c23104e1 0xd4a42bc25710ae 0x34472c30b061a) (w 0x22f629788bc91cf 0x23a622884a308cd 0xe92475c23104ad 0x23b61aa83530642)) (q (w 0x18fa477c32508ed 0x23b445c48f18c3a 0x23ce249856891db 0xf222bbc57711d1) (w 0x60c00680a3075e 0xf5a46cc32511b2 0xc8c1d248e9866e 0x23d646d835306aa))) (q (q (w 0x75a47bc565101d 0xde42ab48f98366 0xbe414048fb86f6 0x23fe22c847691fb) (w 0x1b92480c18504c1 0x14bc29886eb066e 0x241627884749207 0x61413349078322)) (q (w 0x14f442188ea9213 0x242e36988438a66 0x32486c20d00bd 0x1c52487c24f049a) (w 0x7da488c2c50592 0x2b407b491383ba 0x245e16486a2922b 0x180248cc1af00bd)))))) (q (q (q (q (q (w 0xac437c4601913e 0x2144365489f858a 0x236626888d890a3 0x20f248dc39d0899) (w 0x10b42ad491d89a6 0x248605680f2923f 0x17a491c2f10501 0x4cc48649258452)) (q (w 0xa02486c2ad055e 0xf1a493c24705de 0x24ae21989298756 0x774157492d815a) (w 0x24c608082ae925f 0x17a499c17f03a1 0xbc43c849358202 0xbcc17a805e926f))) (q (q (w 0x52c09988f69273 0x24ee0c7826491ef 0x24f640682cd0e15 0xaaa49fc2b30ee5) (w 0x17941af494185da 0x250e22d84748bcb 0x11ca4a2c4dd0abd 0x76c49a4947864a)) (q (w 0x25060ed8940926b 0x252608082ef0559 0xaaa4a5c94100be 0x53c3c2494d83ba) (w 0x1cd40ba8814929f 0x194031830292a3 0x85410782aa92a7 0x132c19c49558a1a)))) (q (q (q (w 0xe6428b4957867a 0x11442324227844e 0x1d4105805e92b3 0x257619b887692b7) (w 0xffc1fb86b70d7a 0x1af41f986b692bf 0xf541ec83ab066e 0x1ab44af8681019e)) (q (w 0x14c429986c50d7e 0x112a4afc53d0a5e 0x129c363496181da 0x236435349638d8a) (w 0x1b1c25784bb0d86 0xfac1ee86810d7a 0xf4a46cc6b50c8e 0x12640d6800d0766))) (q (q (w 0x12ec36186a708b2 0x127c35a8647095e 0xec41e94965866e 0x1afc4b286c692cf) (w 0x23664af896311b2 0x236435b84b90d8d 0xeac29648d992be 0xc94261847692bf)) (q (w 0xeb41e5496388b2 0x15ac31a859492cb 0x172a04ec001013a 0x9822cac5890c1e) (w 0x101408745cb8482 0x10744b24969810a 0x12940d181c292cb 0x14dc0d1827092d7))))) (q (q (q (q (w 0xcdc261849892db 0x33c141496f88b2 0x52e0a5887292e3 0xb9e0d082e704e1) (w 0x11e2439c04703f9 0x6ac13f4973864e 0x25de262847492eb 0xa024bcc1110245)) (q (w 0x20824bdc0cf051e 0x133429f497d8a5e 0x2606067828092ff 0x11a24c1c02b0391) (w 0x16aa4c2c3170962 0x2626234898791aa 0x1d5a2f3c5e706bd 0x34c141498b8a66))) (q (q (w 0xc0c42c85ac81a7 0x25b445281c690b3 0x263611c82e10346 0x99a4c7c37d08f1) (w 0x18bc2d649918322 0x264e0d9827e8b5b 0x14f22bcc5790b5d 0x11c0fd45af8a66)) (q (w 0x265e263853e932b 0x98a4ccc0b104c5 0xa6c2a1499b815e 0x267e2288480933b) (w 0x17f22c2c58500a1 0x9ca2fec55511e2 0x23aa478c0c10a72 0x2f42b849a182ea)))) (q (q (q (w 0x16bc3ab49a3817e 0x269e01d8352934b 0x225441649a989a6 0x26b616487909357) (w 0xadc3ba49af905a 0x26ce29582669363 0x20ec2ad49b58792 0x1edc3f282b50d9a)) (q (w 0xa0410888de9077 0x109c1e648df8506 0x26e620e8408936f 0x156a4ddc2c70e71) (w 0x213e3db87e5109e 0x9d24dec4bb104d 0x261c23249bf8462 0x270622884a512d6))) (q (q (w 0x270e0ba84b30391 0x203a4e2c24104cd 0x17a41af49c787fa 0x17a6167879086bf) (w 0x2726242885f0b51 0x14b24e5c29704d1 0x189c2bf49cd88ba 0x18b431786188aff)) (q (w 0x177631385dc8c5b 0x15ae31a856b0001 0x273e021814d0251 0x59a4e8c1050245) (w 0x7740fa49d383ba 0xf524ebc17f13ab 0xbc42b249d98176 0x277632a805e93b7))))))) (q (q (q (q (q (q (w 0x14f2142c1b30509 0x278640489df8976 0x1ea4f1c3970a2d 0xe8422549e5806a) (w 0xbdc17c805e93cf 0xf54295828293d3 0x27b6299874e93d7 0x3c24f7c40307a5)) (q (w 0x32c48c49f1818e 0x23fa48cc28104fe 0xfbc3c248ff831a 0x27d606483d493e7) (w 0x1de416a887b0d61 0x1aba4fbc9f30efe 0xcba3aec75d10f6 0x10c08f432f8616))) (q (q (w 0x14c4299874893f3 0x27f620282ac93f7 0x1fda4ffc93503f1 0x25b2500c3ef07ba) (w 0xdfc21b4a038462 0xfbc1fb8698940b 0x16263078588940f 0x894175859500a1)) (q (w 0xcdc1ec42eb8432 0x196c33083668b2b 0x2e605c80f28c1f 0x196e32d866110f5) (w 0x166a330c0cd07b1 0x1e422cdc5830c6a 0xfbc3df487b8ace 0xf643334a0987e6)))) (q (q (q (w 0x166e2cd80509417 0x1d72506c4fd0ad1 0x774006475d8ec6 0x2846123894a941f) (w 0x204a509c2bd0eb1 0xec07d4a1582ea 0x27763b189dc942f 0x24c12a898301f5)) (q (w 0x286606783d884ab 0x1d6250dc2d50d61 0x9c1434a1d926e 0xe040fc4a1f804a) (w 0xfdc34b4a2186fe 0x24e43c84a2387ba 0x4240238366944b 0x2892513c1230252))) (q (q (w 0x111c4f94a25829a 0x19643bf8a2513ee 0xed404849f39426 0xd9c080809f018a) (w 0x774487805f001a 0x3160fb887303b6 0x312512c093144d 0x2752062c1fd0086)) (q (w 0x27c475800d02d2 0x275602189cf0126 0x24d6092893503e9 0x7bc513c90f0555) (w 0x24d606289351453 0x1dec3c3818d0742 0xfcc25786d7089a 0x1dfc3bc853d13be))))) (q (q (q (q (w 0x16d44228a2b8cb2 0x1de44fb89d50f16 0xfbc3c285330cb2 0x16e451282568b6b) (w 0x1e2c51586330bb2 0x1e142da893502d2 0x1dfc3bc89f707de 0x16d611885330cb2)) (q (w 0x273c0fc809f141d 0x27fc09245b98086 0x21140f58a26908b 0x2532062c0c50b72) (w 0x16e604f800d121e 0x16d4422c3ef129d 0x16e409445b59426 0x19643bc89f70b73))) (q (q (w 0x7a60f48a26921f 0x16d40f48845121d 0x18822dac7790cb2 0x16d450946218c82) (w 0xab22dac73d13e6 0x8ac02f4845820a 0x24d61fb868c921f 0x16e22daca1b0b6a)) (q (w 0x95a062c0c51452 0x27ce23289d58a46 0x31449bc9370b69 0x19643bf877913ee) (w 0x5344a540c59436 0x286c12386590efe 0x31650980c50b6a 0x284a479c8f3050d)))) (q (q (q (w 0x31449a4937926e 0x252e22d8166818b 0x1de449b81e90b71 0x2dc32c80c513ee) (w 0x41409483b904a6 0x196406281e9024a 0x284c3bc893713ee 0x28443ac41e99436)) (q (w 0x16d432c877f057a 0x31606281e900ea 0x286a0f4c07511c1 0x219413840c5818a) (w 0x12d425d88128b6b 0x15b62b680008b73 0x269a2c4c58900a1 0xcdc24a4865866e))) (q (q (w 0x24de228848291c3 0x25a2443c025110d 0x83c0f049698236 0x1060118040934f) (w 0xce219dc30d0675 0xc3419e4339861a 0x117e188845e867b 0xcb2286c3910a19)) (q (w 0xc2c195432d8616 0xede18783b68657 0x6ea419ca011065 0xe4428541bb804e) (w 0x6f601381bc8a17 0x3620dfc027037d 0x9406a40d9804a 0x36e01280da81ab)))))) (q (q (q (q (q (w 0xe9206bc02501ad 0xe341d143a5871a 0xfe011803e871b 0xca201ec0230079) (w 0x90c48043298616 0x24061c8895a8747 0xe6a4adc2f10ad1 0x8419a439b870e)) (q (w 0xce00d8032866b 0x141a18fc305063d 0xe2c28245078716 0x6a600f81a88a0b) (w 0x2422456c03b1159 0x91c4a049098486 0x255e18689569283 0x26e24ffc4a312b1))) (q (q (w 0x14dc41c49b9875a 0x20c61f788309073 0x21aa45cc8e51171 0xe444aa486b8622) (w 0x214635a885092ab 0x24624d1c01d1345 0x88c1754919851e 0x239647288ec85d7)) (q (w 0x142000c5730001 0x160c02845738b0e 0x1462c580508b07 0x2022c3c5930101) (w 0x163c040458b8b22 0x163e31185248103 0x202292c6250a49 0x187430240818c82)))) (q (q (q (w 0x164e30e861a8b23 0x163a2c3c5f50b0d 0x18bc2c5458f8c76 0x16c62ec85b08b17) (w 0x160a2ecc6350c11 0x18dc2b645838c6a 0x179631b85e48adb 0x22f0c6270bc1)) (q (w 0x17cc02840018be6 0x16062e6858080a3 0x16922d0c5cd0b41 0x17342d345a58b9a) (w 0x17262e685c88b4f 0x32188c3110019 0xd84006430b8616 0xc3e187800c86c3))) (q (q (w 0x32186c30d0019 0x1e5c006436586ca 0x17ce3ca800c8b9b 0x322fac6ff0019) (w 0x1edc00646058db6 0x186e3d2800c8c13 0x3230ec6b50019 0x1e7400646238f52)) (q (w 0x189e390800c8c4b 0x32317c7790019 0x1ebc00646358e7e 0x18ee347800c8c6f) (w 0x32320c7b30019 0x1eac006468f8f42 0x260048366801b 0xcd2005c00b06cd))))) (q (q (q (q (w 0xcea19ac389060e 0xe3c19c433b871e 0xcf61c7833c8673 0x1732186c0290619) (w 0xe3c4ab43678cbe 0x173632e85f2871f 0x18122f9c64b0be9 0x19fc30445f58c92)) (q (w 0x1826337861a8c0b 0x188a30dc6470c39 0x199c312461d8ce2 0x189633187988c47) (w 0x18ba313c64f0c4d 0x194431a462f8cb2 0x18de33b86368c6b 0x190231dc6430c75))) (q (q (w 0x19ac34746418cf6 0x3633a800c8c8f 0x2392325c6bb10a1 0x24317465f91ea) (w 0x19be3bf81dd0cc7 0x1892338c30b0795 0x1f340ee86758012 0x42e08583648d1f)) (q (w 0xd94085824f055d 0x1b6e11882728d6b 0x1bfe35381750d85 0xaba390c52b0795) (w 0x1ad620286b5049a 0x1cfe37484e50dd9 0x1de612382f10555 0x1e564be81b70c09)))) (q (q (q (w 0x15ba3cbc37d0795 0xd923ccc235046e 0x1a423cec24f049a 0x1efa3d0c3fd07f2) (w 0x1e863d0869907fe 0x1e961f383ff0d2d 0x1e963d287bd0d21 0x1a943d4c3ff0f91)) (q (w 0x1fdc1f586988f57 0xff431d47af906a 0xfac31147b38c8e 0x8ac0e847b78c76) (w 0x32c176805f006a 0x5fc0d5828304fe 0x22c06d47bd848e 0x5c40e44851826a))) (q (q (w 0xad416586f891cb 0x11d41bd832891db 0xacc35748f588ee 0x23b647686a912af) (w 0x1862500c21f0a2d 0x145a507c5170b5a 0x67c4d14a1b843a 0x2c0048636944b)) (q (w 0x28a62b28738944f 0x19d2512c1a11449 0x131c3e346758016 0x2430d4a2b903e) (w 0x2445a4a2d8016 0xcdc1a74a2f8016 0x28ce15a86c89463 0x150a51ac2b50ee5)))))))) (q (q (q (q (q (q (q (w 0x2c2f94a37853a 0xcc41ec4a398012 0x91405282629477 0x28fe1218640947b) (w 0x1b2a520c2231049 0x88c3634a43856a 0x291e1588772948b 0x198a524c0a50c6d)) (q (w 0x2431346638016 0x2f40404a4b8016 0xb40e240818752 0xc425e81c8949b) (w 0x12942288484949f 0x2002528c5370346 0x131c2a34a5387be 0x164c27e85108a8f))) (q (q (w 0x25c04d884a94ab 0x1264109850c94af 0x8fc1304a59892a 0x8440de4a5b851a) (w 0x297e052862e94bb 0x1d1400580090c69 0x50c09f86c08e8b 0x298e27e856094c3)) (q (w 0x20c06b4a658a22 0x299e13f82830272 0x292a534c17108c9 0x292e27787278e4e) (w 0x29ae22884a508c9 0x1ca2331c77f0cc5 0x8b23bfc7650562 0x11ca02ec05d00aa)))) (q (q (q (w 0x1192536c3230986 0x127226fc4df08a6 0xac43c74a6f866e 0x614052864094e3) (w 0x296c13187150d96 0x8fc14682b3056a 0x2c00485f494e7 0x231440c46e18dc2)) (q (w 0xc442964a758e2e 0xe2c28a4a77861e 0x8fc1504a79870e 0x121253dc26704d2) (w 0x14042f34a7d88ae 0x14062b6856f0b0a 0x71a53fc0a50c75 0x2a008c1c30022))) (q (q (w 0x22d2439c18510e6 0x5b42324a81814a 0x87411186fa9507 0x2a1e16f8562950b) (w 0x2992544c5330e31 0x240064a8b8b26 0x13d43ecc7d90016 0x2a3e2238a06951b)) (q (w 0x190233ac7cd0ce9 0x1f363f0800b0012 0x9ca548c60b0a0d 0x14bc24042e985d2) (w 0xb40bb81c89527 0x9c45128272805b 0x2a561d8852c944b 0x2a5e36a82b10da1))))) (q (q (q (q (w 0x1f4c3d1866d1139 0x116426184749533 0x115622a8a829537 0x2a0e1c3838b0a1d) (w 0x191a54ec2450c69 0x1eea54fc6c1014a 0x85c2884aa187fe 0x914121800c9547)) (q (w 0x8e44b64aa584ce 0xadc15e871c954f 0x2aae122863a9553 0x22d2556c19104c1) (w 0x984557c2450486 0x11740db84969563 0x116454987d49567 0x1f561c58389089e))) (q (q (w 0xba611c80bf05d1 0x70a173c23905cd 0x1fa2100c2030402 0x1892549c3fd088e) (w 0xfdc5494ab5814a 0x2a4c54786949527 0x114e2298a68951f 0x2a4e36280a50c39)) (q (w 0x2ade1da82450a59 0x2ae639184c70e61 0x296c131818514bd 0x188252fc28d047e) (w 0x90c31b44d989b2 0x8fc1324abb848a 0x2941334abd851a 0x1aa451e85f2957f)))) (q (q (q (w 0x90c0c885f29583 0x2b0e1318269048a 0x1254562c2130375 0x13b45344ac78932) (w 0x2a0412282629593 0x1abc5588185116a 0xb34167871b0df2 0xe5c2f84a818592)) (q (w 0x2ac60d181c68be3 0x2b2e17282e30b09 0x120c27e8a8704e1 0xd7a566c5370346) (w 0x2b3e2aa854b0a9a 0x15b2568c0af1389 0x2702569c23b047a 0x2b560b8821d09ce))) (q (q (w 0x2b5e11f828b0505 0x16fa229c4e308a5 0xb1c3c744e38b22 0x2b6e455875495b3) (w 0x2b762418a631059 0x68c56fc53710be 0x20b4543830295c3 0x2b4c5654ae389fa)) (q (w 0x181c2bd827504ee 0x38c0178ae30906 0x16a42e781c7005a 0x1d5429b81a315c2) (w 0xb1c39b8543051a 0x1ec433c813f0446 0xb63c784510fbe 0x9dc56982e50b09)))))) (q (q (q (q (q (w 0x71c01789a304ea 0x16ec42f85791072 0x68c29b85970b32 0x127c01645978446) (w 0xfd43e3402d904a 0xb440f84c70b33 0x205c2668598805b 0x62c2e5402d805a)) (q (w 0xa4409c80d49597 0xf641d985430aca 0x134c2cc4ae187a6 0x2112016c02d0de2) (w 0x9344a64599849e 0x25362cc8641108b 0xcd2571c17b04ad 0x158a572c56d0bbe))) (q (q (w 0xa5c5654ae78426 0x1ac452f86fa95d3 0x1d641618aa90582 0x29cc158873694bf) (w 0x2bae2c985d494e7 0x1c6a540c2b71501 0x157a576c2c9056e 0x156a238c3cb08e2)) (q (w 0x10bc5174aef884a 0x2bce29583c695e3 0x14b2578c41d15e1 0x116424c446d88da) (w 0x2bde3b18a2e95eb 0x22d257cc223149d 0xa642a14afb8302 0x25b442e830295fb)))) (q (q (q (w 0x2bc63b18af090bb 0x156a57fc8391345 0x2bac2884af195e2 0x10a420c8a2e9603) (w 0x17fc2d88a4e9607 0x156c3b18b02960b 0x158410a850a9607 0x2c263ba8b078aca)) (q (w 0x1d8c2108435145d 0x2c3630084809617 0x1da2587c1430605 0x156a581cb0307da) (w 0x156427c8b1186fe 0x14fc2638b089627 0x1d92581cb030ebe 0x1442578cb0315e2))) (q (q (w 0x12f428a4b0389ce 0x13242a04b09872e 0x29ae0ba8a6a962b 0x98a58bc41d078d) (w 0xeac1e24b198156 0x2c760c582609637 0xa1a58fc379065d 0x2a02590c249036e)) (q (w 0x118a591caed051a 0x13343b5834f0626 0x127c1c983410ebe 0x1db2592c3310056) (w 0x71c3b581a30982 0xa3413149c39386 0xc4c1e54b27847e 0x12cc0ba81c29653))))) (q (q (q (q (w 0x1dcc59187589657 0x147c2aa4b2d95e2 0x2562598c463165f 0x111a4acc4e502ea) (w 0x2bb43ac4b33884e 0xa645788773166b 0x270259bc68b0a86 0xe4c1a74b3982ea)) (q (w 0x145c01583130662 0x164c0e38463090a 0x127c2bc88550b22 0x2cb439d81a30a6e) (w 0x2bc43b984e50446 0x2cee266876b08a2 0x4ec3b4840b088d 0x18fc1818b0f0aaa))) (q (q (w 0x88c59b8b3b0baa 0x1dcc266876b09ca 0x2c9428b463f95e2 0x16442c981c7090a) (w 0x16f42df88d50af2 0x127c31f852112da 0x2cb439d81a30a6e 0x2bc43b984e50446)) (q (w 0x18fe266876b08a2 0x177c0e383351391 0x3044d1856d005e 0x27260d18537017a) (w 0xbc133809301cd 0x8bc56985850602 0x2cec2df89c904ea 0x165c31f82e305ca)))) (q (q (q (w 0x1c6c0b4817702da 0x13942288b391382 0x1d8419f84cd0ed6 0x2bc43b986530eb6) (w 0x68c29b849f166e 0x39e1118b2d0e76 0xb7c13b80bb07b1 0x13f419987670ace)) (q (w 0xcec29b8483090a 0x217c3ba847d0caa 0xc40e385a90b76 0x127c0d180e70ebe) (w 0x2cdc596873b0446 0x3041ec876682db 0x5b429182750176 0xc40e385a90b76))) (q (q (w 0x88c073875f0676 0x11f424f8b370caa 0x2cb439d81a30a6e 0xe4c22540e78ede) (w 0x2c3c28b813b0ed2 0x16b42e986190606 0x1dac272849f166e 0x88c57887730982)) (q (w 0x5b6073876d0ede 0xc0605889b3112d 0xc04199c3f50ec9 0x2c3c16787690d5e) (w 0x2be40b48af10ee6 0x88c0b689c30e36 0x127c3b78b2d0e76 0x1db4263875f0062))))))) (q (q (q (q (q (q (w 0x2cda2cbcb3701ce 0xb3c357463f87ea 0x1da431f87650602 0x17542c98517072e) (w 0x270c0b4871b0b2e 0x2cb439d816d15f2 0x131c3af8031093e 0x13043b584e5166e)) (q (w 0x1dbc1118af10ee6 0x11320b6c0e70eda 0x1424517883f06e6 0x225c1e683ad0ac6) (w 0x150c14e84270162 0x37459687630caa 0xfec3b48333166e 0xb7c3ba82cf0d5e))) (q (q (w 0x1db4263875f02da 0x704578877301ce 0x229413b40e7966e 0x2c444b416d838e) (w 0x39e073853e8603 0x35606a81390ac9 0xcce1e983d90766 0x15c2073c0e70eb1)) (q (w 0x2cd22b8c1a1033e 0x1b545788773052e 0x14fa073c54301ce 0xa5c57644cf899e) (w 0x134c19d45979502 0x18fe570853f0992 0x25b40d185230905 0x40e08184088907)))) (q (q (q (w 0x194e29784ab0a79 0x145a32ac3371431 0x1223adc06500ce 0x1d86091811f0702) (w 0x3da3b1c17508d1 0x23e24d9c0fb0262 0x176c18f48f9851e 0x275423349c38ad6)) (q (w 0x29da4e4c3130126 0x946004860f04a2 0x27561da80850811 0x2342128c00b04a1) (w 0xe0c4c748d18312 0x83410881668707 0x1f742778a26931f 0x1aee35d8a2c945f))) (q (q (w 0x1262516c2410559 0x2b8622c8183061a 0x2b62069c24b01a5 0x8244874ad985aa) (w 0x74c03881d6921f 0x2bc6003819683a7 0xa0a592c2490619 0xf32596c249036e)) (q (w 0x4d406b4b35815a 0xfc41ef87f681af 0x2cde1ef8782826b 0x119259dc2450c5d) (w 0x139459ec4510942 0xf14054830a967f 0x92c3174b41878e 0x87c3834b438492))))) (q (q (q (q (w 0xdec1974b458f02 0x182405286c2968f 0x2d2e4d385689693 0x188c469c24311a5) (w 0x2d3e0c08604969b 0x2aaa5a8c5cb1501 0x2aae4e582630302 0x15525a9c3770749)) (q (w 0x13942078511111e 0x35e04580d6911f 0x25d2300c6010a21 0x117c29649758492) (w 0x914052826496ab 0x2d6616186b096af 0x2d6e01280270505 0xf241e383790655))) (q (q (w 0x2d7e0c0830e96bb 0xebc5af852b04c9 0x2c36586850e96c3 0x158a5b1c48d0ac1) (w 0x142c2b04b658a16 0x2da61db852c96cf 0x1a8c34382c90d19 0xa0c09c827e96d7)) (q (w 0xc5418c884a96db 0x2dbe0828126862b 0x5e60bc84e71679 0x15725b8c52b07a5) (w 0x20c1884b73886a 0xbb413f4b75878e 0x75a5bbc247035e 0xce201fc1d3007e)))) (q (q (q (w 0x2d6c44d41d38052 0xce62628af483af 0xce244dc6390aa9 0x92c31b4af58366) (w 0x1fc41d587fe96f3 0x2df61b9838c96f7 0x1f9400580090c09 0xc640bd846696ff)) (q (w 0xc6619283c882f7 0x27201ec0730079 0xa641324b81801e 0x2e164d980da9707) (w 0x12a45c3c2230385 0xb1453a882c9713 0x4143024a758592 0x1dc607387709717))) (q (q (w 0xcf219dc0290675 0xa41c7433d8052 0x2abe1208aae871f 0x28e23eec7dd144d) (w 0x2ac53f47058e0a 0x28e60588ab4944f 0x29ca3cac7951315 0x11645364a73856e)) (q (w 0x29fe1228abe94db 0x20252fcb2314bd 0x13145704081847a 0x237e5ad88de956b) (w 0x270a3dec28f0f79 0x12a44ac49c3860a 0x2afe2938b7492b3 0x120a32fc8db0cbd)))))) (q (q (q (q (q (w 0x7c2b844838a6e 0xc5618283148ae3 0x202280c38b0a01 0x143de4081812a) (w 0x1ef602b850a812b 0x102246dc41d0aad 0x15ec2ff4ae18212 0x216642c81c69647)) (q (w 0x274a472c4b711c9 0x274e126845d02fe 0x263417080e510b9 0x27141338773045e) (w 0x127c0b481750e6e 0x25fc40b88250446 0x2e2404984c7103e 0x127c2288adf0b52))) (q (q (w 0x2094263881f0346 0x2b72072c97f102e 0x8e44b685bf0b22 0x16460d1853708a2) (w 0xe844c6c9690899 0xbcc49c82af107e 0x19044a681dd05ea 0x90433d87e114fe)) (q (w 0xe842214add938a 0xaac09b89691272 0x2a432081dd055e 0x2b74365802d0fe6) (w 0x19ec3f08241138a 0x1dcc1708590805b 0x5c439b8715005a 0x16cc5c489a102d2)))) (q (q (q (w 0x68c0728adf0b52 0x205c40f86f108a2 0x25fc26384d3104a 0x12341e9402d893e) (w 0x164629580e58ac2 0x16ce3e383e91001 0x1902016c02d15b5 0xb429f47e1830a)) (q (w 0xf6405d816c805b 0x207c19d85370346 0x5b45b1833282db 0xc411187551126) (w 0x127c3788825051a 0x16cc29f863f0a86 0x37433d802d0f8e 0x70406e8a370f1e))) (q (q (w 0xb61f8880d105a 0x5120b6c4f308f1 0x5ac2b7459b8b36 0xecc4fa416b82e6) (w 0x16ce08482ac82e7 0x2a724fac1db03e9 0x6241334a9d8486 0x2b76084812495b7)) (q (w 0x277a56fc19110e1 0x17ec44584650a36 0x1e744974b758976 0x904131479d8212) (w 0x49c0348048925f 0x88c2824b8d8246 0x1442b686110022 0x1562028c38b0b0a))))) (q (q (q (q (w 0xa5c58a45059622 0xc8421883c48b0b 0x2e3e16487388c23 0x12dc2728989149d) (w 0x1dec3c787870dae 0x11a24c4c78b0d1a 0xb243974b9189ca 0x2e5646a8b911727)) (q (w 0x16ac57c82c90e45 0xb243994b95972a 0xb243434b95972a 0x12dc3e14b95972a) (w 0x12f43e044b79026 0x2e5425bc4b70966 0x2e5616486d08f83 0x22844ca47c18f82))) (q (q (w 0x774126832b06f6 0x2656218800a9143 0x1e744508b97878a 0xc9c00548a1800a) (w 0x143ce88a1172e 0x8c4591896c9143 0x1bb425086ea9647 0x12cc40d4b978dd2)) (q (w 0x12a44094b99894a 0x2e5e5cb8b991022 0x2a5ccc20905fd 0x143ce88a10c22) (w 0x2e76279800a9737 0x27025cfc18510e1 0x13d40054ba18446 0x1e74219855f1747)))) (q (q (q (w 0x2cfc40c4ba5800a 0x88c18185d111aa 0xb243984ba7904e 0x2a5d4c791174e) (w 0x20b25d5c0050f3a 0x11c0054ba99752 0x143ce89d7175b 0x143ce8bac975f)) (q (w 0x12741d581d2975b 0x2ece0e9849c9763 0x2ec629689551761 0xb2436b4bb59272) (w 0x1b445dcc6f1176f 0x1c8c164877a9777 0x1ccc164878a977b 0xabc08a83cc977f))) (q (q (w 0xdec5da837700f6 0x58c26a800b0862 0x7e40fa846f02ba 0x1e7429f8baf0082) (w 0x2eb412681dd000a 0x50c48b86868083 0x11be5de87c6822b 0x1cb45dac2c90f09)) (q (w 0x26540944bc1901a 0x1e744ca81249787 0x12c43744bc5800a 0x4541814bc7896e) (w 0x2f261f0846e822b 0x2f2e34f83fb0f85 0x11bc1cb8bc70a2d 0x4542ea85931796))))))))) (q (q (q (q (q (q (q (q (w 0x2f1e1d58b9a88df 0x2f263c28bc90f05 0x2e7c5e4846f1781 0xb7c5e38ba5049a) (w 0x82402f822b042e 0x2eb40f48bc5026e 0x1e745ce84dd0082 0x24c5e1446f800a)) (q (w 0x1c8c52786d09793 0x16b416486870e66 0x2be43514bcb8ba6 0x2f2c37887c7104a) (w 0x2f025e5c5d30b5a 0x9345cf8bcb022a 0x8ac10b82df174a 0x2f1409b820900be))) (q (q (w 0x5a4020800503d2 0x2eb40ee846f03f6 0x293c1cb8a0e9797 0x1e1c36b84e50962) (w 0x1e2c346877b0f1e 0x5a40c38bcb0f0a 0x17c115846f03f6 0x7a41048bc5026e)) (q (w 0x145d68041042e 0x2022020cba503ba 0x25ca237c6e70446 0x21124b9c18709e6) (w 0x24e45cc40418082 0x144eb80950456 0x9ec4284095975a 0x17c03880f301f6)))) (q (q (q (w 0x283e09b81e90412 0x2ec45e5c4d50a7d 0x205c4e0881e979b 0x1cc25e7c6f10eaa) (w 0x1cbc38c86d11382 0x1b425e8cbcf0592 0x1bc25e9c7330446 0x2f445e982c91482)) (q (w 0x24e44ca89ce9483 0x7d45ce815d179a 0x4dc04a8a0f03f2 0x149c15582af175a) (w 0x1e7402080ad1142 0x2f1c12681dd000a 0x7d40ae8bb08083 0x17a04ac1dd049a))) (q (q (w 0x7a4104844500f2 0xabc09b8005012a 0x25612681dd0556 0x20fc09480ad0539) (w 0x109c17982f10a86 0x61c5ce81fa932b 0x265404a8bca941f 0x283c5cf8527084e)) (q (w 0x10445082ab175a 0x143ce81dd049a 0x8ac4c7805e8083 0x4dc020817f13ae) (w 0x149c15582af175a 0x77412680051142 0x275c0e581668083 0x77412688c102fe))))) (q (q (q (q (w 0x2144490829c812b 0xefc09441cb84f2 0xcf41a782798782 0x1e40e58549098e) (w 0x59c0f4805f00e2 0x2e7c00281f5131e 0x2541578137178e 0x9340ee82ab175a)) (q (w 0x72e0208b9b0a4e 0xd5c1a784c70679 0x1c403c8279067b 0x22860f4820900be) (w 0x2f3a460cb3316a5 0x26563c788250446 0x1e1c39e8b2312b1 0x50c5d34b238e3a))) (q (q (w 0x20243c5881b0d3e 0xcf41bb800a9667 0x4dc45081f90f3a 0x9e40028bc7055e) (w 0x9340ee82ab175a 0x1e2213cc0411736 0x209c520833d9646 0x2d4e16f8867132a)) (q (w 0x4545d3c2c90e59 0x88c0e485ad0ba6 0x2d4c4168b330f22 0x230208acb9705be) (w 0x109c222407380e6 0xac26e8114888b 0x7e413c8073088a 0x2540e581691142)))) (q (q (q (w 0x4dc5d68a0f0a4e 0x2e6c0ee82ab055e 0x9345cf8ba5178e 0x1bcc02080050f3a) (w 0x2e6c5d68527012a 0xdc51b40738082 0x2e7c039893905e2 0x2eb40028527012a)) (q (w 0x9340208b9b0556 0xa72039c27903ba 0x45649c82f1029a 0x1bca13cc2c90f11) (w 0x4ec2a181151752 0x72c0b4899700e6 0xb7c5d68a0f012a 0x1045cd85270556))) (q (q (w 0x774002879d174a 0x175a020c24d173e 0xff441440738446 0x45640686a3012b) (w 0x20b40e5cb8f0f21 0x4545208b22888b 0x1d3c29980729143 0x228440e88110f12)) (q (w 0x5345dd8115177e 0xbcc49c82f1107e 0x5a409d82df088a 0x2ebc0fc81f509ba) (w 0x1041268b9f03d2 0x1e740ee8bad141e 0x17e44ff4073800a 0x265437841158a7a)))))) (q (q (q (q (q (w 0x290419e878a9143 0x17e42d748a19142 0x1bb437586d3167a 0x22865cb88a10dd2) (w 0x1bbc4118ba10ea5 0x228440a878d103a 0x225416f844505e2 0x208c2728828888b)) (q (w 0x10c41c248a1902a 0x235423383130016 0x207c32984510c56 0x1e45cb84e50de2) (w 0x7e409b820900be 0x1cc5e288a109ba 0x1e740ee8bad141e 0x1e1a450c041000a))) (q (q (w 0x265640b88c18592 0x9345cf88a10e5e 0x1e740ee8bad141e 0x2efc41248a1800a) (w 0x283c02084451142 0x2254002879d03ba 0x11161268b9f175a 0x22863768a150e65)) (q (w 0x1424cac1751329 0x8f427f82770256 0x25b424188390346 0x16ec42f85b10e32) (w 0x175c314863305e2 0x14bc32984510e72 0x1c7c397871d0e62 0x2eec16f89950c9a)))) (q (q (q (w 0x1444a886ee80a3 0x82402f80611142 0x11140b481f5042e 0x283c020815b172e) (w 0x4dc002879d03ba 0x2eb444a8073178a 0x275a028c24d173e 0x2f1409b8051121e)) (q (w 0x2eb4002889500e6 0x1bbc48586d080a3 0x275c115892480e7 0x1444224445800a) (w 0x1b445d28bb880a3 0x274a326c24d173e 0xb2439e490b835a 0x4c1a189c2921f))) (q (q (w 0x102c05689ce924b 0x148407085550d0e 0x18e41388277038e 0x18cc31585bb0b62) (w 0x14cc29e85d70c52 0x1c6438e8733096a 0x1d424cac72f0e6a 0x148c28d827113be)) (q (w 0x16ec46a863108ca 0x70c2d485ab0af2 0x274e46084b502ea 0x274c4ffc2c90f19) (w 0x22944714995932a 0x1d5441285331656 0x265439b88171052 0x13745e2813700be))))) (q (q (q (q (w 0x7d40fd821703d2 0x6740ae81b5036e 0x143ce81dd141e 0x2e94020824d173e) (w 0x1444858bad0c9a 0x210a0dac84505be 0x59c0b487551792 0x2e7c39b845d036a)) (q (w 0x283c40b84b5049a 0x144485864d0f3a 0x20a44228bad03d2 0x2e940ee80050082) (w 0x26543bc882c932b 0x26224cac1dd174a 0xe1418983210f82 0x5a405689690016))) (q (q (w 0x2f0c09b845d02ce 0x4dc02f8079132a 0x7c40f48209178a 0x143ce8a0f042e) (w 0x242c5d68ba5173e 0x11740da8167108a 0x1f0612681dd00a2 0x2724cac9ff0e69)) (q (w 0x1d8c03f8017144a 0x18ac2dd88d50db6 0x8c442189df0c52 0x1df43bb873d0a66) (w 0x18446082c90cae 0x44c4d687791272 0x16e416f83b902b6 0x1f040fc84dd132a)))) (q (q (q (w 0x11740da816702d2 0x283c5cf8041108a 0x1412681dd0f3a 0x1444858bad0c9a) (w 0x16c44c1807a802f 0x175c31983930276 0x14cc2d786190a2e 0x1c7438c8b750446)) (q (w 0x1cbc39c87791272 0x26542dc82df002e 0x59c0b481f909ba 0x104422845d036a) (w 0x19341268b9f0f82 0x2eb450780511216 0x2efc002879d03ba 0x2e0200bc24d173e))) (q (q (w 0x1b6c0e4807f01be 0x18a431985bb0b62 0x14cc2d788430bae 0x1de43c787550446) (w 0x20b425a87b10cf2 0x1cdc40b8829104a 0x6d40b38169002e 0x242c326884505be)) (q (w 0x1045d2805108ba 0x56c08983b9173e 0x7745d68a0f049a 0x20b200bc0050f3a) (w 0x1460fc80419746 0x10d41c289c90251 0x2eb402081fa80ff 0x106002879d03ba))))))) (q (q (q (q (q (q (w 0x26c04b812b0ae1 0x37e42186db013b 0x6d62b685eb0735 0x7c44168b730015) (w 0x144002879d0082 0x143ce81dd175a 0x7241c988688083 0x7d426e81690a2e)) (q (w 0x113c0b3405183f2 0x19360e18465033a 0x207c0ce845d02cd 0x15bc11e896d04e2) (w 0x5d40bb82dd0b8a 0x56c26e81f10c9a 0x7740f3824d054a 0x1cda33cc7b10cf2))) (q (q (w 0x5a40c281c301be 0x164c028867903f6 0x4ec2dd85b111aa 0x18a4319862b0c62) (w 0x88c29985af0bae 0x1ec43c786f10eaa 0x1840ee87f30fbe 0x1fc00540df895e)) (q (w 0x113233cc4af00ff 0x4f439687b1885a 0x1c642e381a10b12 0x21e4089867905ba) (w 0x70c16f88530606 0x29e42d881c90036 0x1fc38c42dd895e 0x164c16e407f8a66)))) (q (q (q (w 0x12bc03f853d0c62 0x954344407f90f2 0x1c6428e83f704ae 0x18ac2d7853d0e8e) (w 0x21e42d8807f11aa 0x1ec43a5407f895e 0x18cc2d7874707de 0x1a3203fc4af00fe)) (q (w 0x210c049809901f6 0x1fc3c0873d0e3a 0x2ec36d407f895e 0x1a0c2dd825581e2) (w 0x16bc04980990c52 0x1b8c36980730a66 0x1e414f807f0da2 0x61410b81e900e2))) (q (q (w 0x2e8c0fd81f902d2 0xa9408984af01be 0x14ec00b879d03ce 0xbd422282df0ef2) (w 0xaac49c8061175a 0x14020824d03ba 0xc0c04e884280e7 0x214c39786db11c6)) (q (w 0x18cc0b481850b76 0x14cc2d781fb0c52 0x1d345d184bb0446 0x1f4c3d187870fd6) (w 0x18403988170dd2 0xb7c17a8939088a 0x93402087790556 0x1e740ee8bad141e))))) (q (q (q (q (w 0x1a7a020c017000a 0x24c04c85bb04aa 0x14cc2d788430c52 0x1ccc29d8751053e) (w 0x1cc3bc882680e7 0x1fbc11685b900e2 0xb7c0f482090dda 0x1e74507824d0556)) (q (w 0x5fc0c28169002e 0x145d681f903f6 0x2092039c04103ba 0x1e7402080731746) (w 0x22945014041800a 0xa4c4b8407392d6 0x1c8c1fd872c80ff 0x201206fc687013b))) (q (q (w 0x95634d87eb07e2 0x143ce84350015 0xfd43e1429f8aba 0x1dea2c4c69f05bb) (w 0x19e634685c787ea 0x203236dc50d0939 0x1f1c005842b07da 0x143ce80170fe6)) (q (w 0x82c28647a3853e 0x1e8c1c2800a8417 0x1e745078017065a 0x14365d681dd000a) (w 0x1e411682091089 0x7ec0bf81f90a1a 0x20a44cb8bad03ba 0x1ca286c29f0082)))) (q (q (q (w 0x1de4155875505be 0x14343d1c81f105a 0xa7c40b87370de2 0x5a40c2817f042e) (w 0x283c12681fb03f2 0x143ce81dd175a 0x143616f8844853f 0x6740db88e30ea9)) (q (w 0x207c227851b02ce 0x16ec46a8a6b08ca 0x1ec60ba85a90b56 0x6740b3845d0f45) (w 0x5d428687b10386 0x1ec625981dd049a 0x1f06291851b04e1 0x2ac016c02d0d45))) (q (q (w 0x1ec439b8a5b138a 0x85c40b87f3104a 0x21a61bf81248f63 0x1ec437889310889) (w 0x20a426e824d03e2 0x5c14f80411746 0x1e740ee8bad141e 0x164c02847b1800a)) (q (w 0x1d544d085b70af2 0x12cc41687791272 0x1e3c4128223102e 0x24c15586f10e6e) (w 0xa7c5d18a0f0252 0x6144eb80050f3a 0x7745d687b103ea 0x1fc35148a5849a)))))) (q (q (q (q (q (w 0x131c3e381d307ea 0x2a471c497093a 0x1ec445289319442 0x22960ee80050f3a) (w 0x131c3e388c91309 0x20941118817092e 0x4ec16f86f10f1e 0x24e40a6802c9193)) (q (w 0x1fcc26e88c912aa 0x283c00b80411052 0x5740b489d70de2 0x2eb43d881f502c6) (w 0x143ce829f1746 0x9340ee88a50556 0x1de44aa88e2805b 0x5c3f9824d005a))) (q (q (w 0x58c0ae80411052 0x7745d687b103ea 0x143ce829f1746 0x9343c782230f46) (w 0x1bc44128a0f102e 0x61439b816913ae 0x7745d687b103ea 0x143ce829f1746)) (q (w 0x1060c28738805b 0xe144c2840b0bf9 0x1ca4272832d0e46 0x2f04215891a853f) (w 0x131c24b84fd111e 0xa7e3948551053e 0x9c428881a10a0d 0x17ec30585bb0c32)))) (q (q (q (w 0x152c23285e50bee 0x148428c851f0a9a 0x24e41b48079053e 0xaac00582df03d2) (w 0x1c7c39287190082 0x283c0b18169049a 0x85c23e80170f3a 0x7740028bad03f2)) (q (w 0x12cc01684e5030a 0x1cf452b89a0853f 0x1e0432b877d0eee 0x11942ff82c910f2) (w 0x139428f854d0a96 0x21b4094432d8966 0x21e431e89a10126 0xe1627285ff0bf6))) (q (q (w 0x1dec51883b71399 0xe145c889850626 0x1e0439e807100f2 0x7a410482c9045a) (w 0x13940bf80070556 0x7e41b4832d0966 0x5a4002879d175a 0x9340ee8017005a)) (q (w 0x2eac5df829f02b6 0x262214fc185005a 0xb243c0877b062e 0x127426381d300fe) (w 0x1544126820b1566 0x283c0fc821702fe 0x7743bc816902c6 0xb414f87790e72))))) (q (q (q (q (w 0x1e740ee8bad030a 0x125a14fc017000a 0xcb612684c712aa 0x1a1c27e807f1765) (w 0x16c430c8af90a22 0x1c8c4c285ff0bf6 0x12cc38e872917a6 0xb2433c8780870b)) (q (w 0x74c17686da8bfb 0x17f4149807f04fe 0x9343bc832d070a 0x1ca2176c4dd03ba) (w 0xb245e0832d87da 0xfb43c243858aa2 0x111c5de83850f02 0x17f406f4385829a))) (q (q (w 0xe1405b8129107e 0xaac17989391262 0x7c412680070396 0x143ce81dd053e) (w 0x2eb400b802d030a 0xedc12689cc816f 0x143ce8017000e 0x131c24c833701bf)) (q (w 0x72205bc163016e 0xbb436843858b56 0x5a4485872f0e66 0x11740db8167030a) (w 0x17f60ee81f9049a 0xcdc33cc9550939 0x11740db877901be 0x162206fc1dd049a)))) (q (q (q (w 0x17f437988c105da 0x59c0b4818503f2 0x1de4126845d036e 0x1e02176c90b03ba) (w 0x19e2176c2ed0592 0x93422e81b70ef2 0x1fc176458983ba 0x1fe12681b70bfa)) (q (w 0x1fc26b89551565 0x283c06f858903a6 0x5c002879d175a 0x7743bc890b005a) (w 0x82c559407f849a 0x283c3bc890b09ae 0x1403f879d175a 0xa7c40c40df83ba))) (q (q (w 0x283c3bc890b0de6 0x59c0f8879d175a 0x1fc126845d036e 0x37e06f81dd000a) (w 0x82c24e833716d1 0x1fc06f8779000e 0x774126845d036e 0x1fe00b80050f3a)) (q (w 0x37e4858bb70059 0x2da105c9f70f01 0x80454840b782ba 0x2354288856d09be) (w 0x186404d80970b62 0x2dd442186330c56 0x12cc27285330a7a 0x135e263835685db)))))))) (q (q (q (q (q (q (q (w 0x23544c285898ef6 0x8b42d5807100f2 0x2d1c0ce82071656 0x2dc0fa81fb02ce) (w 0x9340ad82ed0f1a 0x1e04485845d08fa 0x1cf43bb8657002e 0x1e2c01684e500fe)) (q (w 0x2eb4507878701be 0xbb6002879d03ba 0x7d405b80c50f19 0x1e1c3c082ed042e) (w 0x7745d68a0f005a 0x37c00b80050f3a 0x7ec0ae829e85db 0xbb214fcbad03ba))) (q (q (w 0x2302176c02d0592 0x283c06f82ed02ea 0x143ce81dd175a 0x16d42d740df805a) (w 0x952176c5b90a66 0x27140558969088e 0x9340ee82af030a 0x16d6206850084ab)) (q (w 0x174116807504a9 0x6140fa8167040e 0x2eb4507824d0e5e 0x5c002879d03ba) (w 0x95606f890b08ba 0x15c02a82ff1089 0x81c116405580fe 0x104103c1f502ce)))) (q (q (q (w 0x2eb40ee824d00aa 0x10606f890b08ba 0xedc51883f50e81 0x4a40558689139a) (w 0x2c3a3800706fe 0x7d403a807100f2 0x37c03f8719030a 0x2eb45078017168e)) (q (w 0x77415589390f3a 0x270a02ac005049a 0xc141b583430b6a 0x118c00e812b0aaa) (w 0x9dc0e38521047a 0x6740bb82ed0f82 0x14440f881670c9a 0x18e42c980510a2e))) (q (q (w 0x4ec2dd85b111aa 0x18a4319862b0c62 0x56c29985af0bae 0x18427282230966) (w 0xcc05e826e80a3 0x17ac2bf856f15a6 0x5120f8c01b0bda 0xcc095857f0b3e)) (q (w 0xbb611e80810b16 0x9be13b851d04dd 0x15ac2be803301c2 0x145c30a861905da) (w 0x118c1dd81f10736 0x214c2bd83030f82 0x2f42c340e18036 0x2b4c2e080330752))))) (q (q (q (q (w 0x17ac0f8857f0ade 0x187c28b839b0bda 0x2e42070c01b01c2 0x9de2598177063a) (w 0x17bc04085a10289 0x74095839b0a02 0x186413785170a22 0x71c2d485ad0b76)) (q (w 0x12cc13b80e110b2 0x103420984e50446 0x7c41cd4081881e 0x18640e380110a2e) (w 0x17fc2fd85bb0b62 0x88c25980810bee 0x206207841309ca 0x2043d684d70f25))) (q (q (w 0x1c403c81290126 0x6740ae81f500ea 0x102c030815b0226 0x61405b87348103) (w 0xfd434c40b781be 0x1cb2070c0ab088e 0x20409480e1089a 0x2a040c40b081e)) (q (w 0x7c64c6812906fe 0x1ca40f883ed0e59 0xd44249856085db 0x11f417687231572) (w 0x1c403a8a0f168e 0xfc43df43bb80f2 0x14063dd86910927 0xc5c07085f10779)))) (q (q (q (w 0x139411184b30102 0x20604989cd074e 0x2043f483fb0d29 0x2ac51884470a02) (w 0x27344e283b712d2 0x2d1c06f80070776 0xabc07e82f5002e 0x1e4038807502ce)) (q (w 0x15402880b703ea 0x1e74507802d08ba 0xaac49c8bad04aa 0x14020824d03ba) (w 0x2ac1f886a08103 0x15444058a050252 0xabc02881f10fe2 0x1d403c804100aa))) (q (q (w 0x7d40fd820700ba 0x2eb4507824d030a 0x5c002879d03ba 0xb412a890b08ba) (w 0x20440ba873080ab 0x6fc3bc86f2816f 0x7741268167131e 0x3840c28b9481c3)) (q (w 0x3f6055826881c3 0x7c622383f10dcd 0x1b8c4b480ab0d06 0x50c0188858862f) (w 0x111c51888090f86 0x1c721ddc52d076e 0x1e1a1dec78702ea 0x7745d68a0f0966)))))) (q (q (q (q (q (w 0x9c2280c0050f3a 0x16ec31c85550a42 0x4a4314862b0816 0xa8429980ab13be) (w 0x27022c3c73d0f1a 0x1cbc398871909ca 0x204c03987328b17 0xcf2039c81b0ea2)) (q (w 0xb242c5433d8a1a 0x283c016833d0446 0x143ce81dd175a 0xc0c2208516867b) (w 0x181c42f88530c2a 0x1c8c1a78331090a 0x1c44c68bc105da 0xb7c0f489390252))) (q (q (w 0x2e5c2a882ab055e 0x7040fa805d0446 0xddc1bf8b4709ba 0x11445d5816903f6) (w 0x1c6429b81a3002e 0xb41de8b9302ea 0x283c19e80b7049a 0x143ce81dd175a)) (q (w 0xef45c981750e72 0x7745d68a0f067a 0x2de01680050f3a 0xaac1048b671731) (w 0x2dc0c281f500ba 0x7040ee8bad049a 0xfc42268808816f 0xdfc1bb87ef0d3e)))) (q (q (q (w 0x61403942ed83d2 0xbb40fd807382d2 0x1e740ee8bad141e 0xb7c05b8bab002e) (w 0x1ca176c005042e 0x1e740ee8bad141e 0x1410b82df016e 0x2ac45089c080e7)) (q (w 0x4a4409881b0ea2 0x1cc0fd84dd06fe 0x283c10b81e905da 0x143ce81dd175a) (w 0x1ce05b81c11756 0x2eb40fa8185177d 0x2de05b802d03ba 0x1ce05b80731089))) (q (q (w 0x7d436b816301c1 0x2b3a05bc1dd13ae 0x11342d286e7081e 0x2cf4231801902fa) (w 0x1b6436f88d50c72 0x111c37342ed88a2 0xbb42e883030286 0xb2436880ab0d06)) (q (w 0x58c0fd837f0252 0x1cfc11680e100f2 0x79c0ad8b970dda 0x85c16f836903ba) (w 0x1bac36b80b70412 0x7a400b86e30dd2 0xb45d58073016e 0x2eb43ce81dd141e))))) (q (q (q (q (w 0x21a2070c005108a 0x5fc22281fb0202 0x211405b81e901c2 0x140ee8bad00e6) (w 0x281a039cbab005a 0x4ec09484490156 0x1fd4415897d0bae 0x4ec18140b79032)) (q (w 0x1e4405b882681c3 0x296c10b837f06ee 0x72c0c281f503f6 0x5c002879d141e) (w 0x1cc3bc8bab005a 0x1ce2868bad03ba 0x2de34f80ab0251 0x1cd2020c04100e5))) (q (q (w 0x72e39786d1096a 0x82637685b91045 0x72c16f80550a01 0x934155820901be) (w 0x2eb450780731216 0x72e002879d03ba 0x72c37484af0ddd 0x242c3ce8a0f0412)) (q (w 0x140ee8bad00e6 0xdfc18b81288397 0x6140fa81fb03d2 0x982104c0050da2) (w 0x59c0f4819d0b0e 0x11740c2805503ea 0xabc17a820905be 0x1fc06f80410556)))) (q (q (q (w 0x5c5d580731216 0x93400281dd175a 0x1c8a116c02d09ca 0x14444c284fd14de) (w 0x23542c9816902ba 0x18ac31881fb076e 0x16bc5e98051139a 0x8b438c87290e3a)) (q (w 0x1174507800709ca 0xbd40e5820905be 0x10415582af1272 0x1cc485807f01be) (w 0x7745d680171756 0xb412680050f3a 0x8b612a807280a3 0x14439a80550f19))) (q (q (w 0xbd4104822d05be 0x37c02082ab055e 0x5c5d580731216 0x14612681dd175a) (w 0xdfc0ce83bb016d 0x7a40388079168e 0x7d40fd8167042e 0x1443c58733030a)) (q (w 0x24e417a81cb0412 0x10415582af05be 0x5c5d5824d000e 0x1e740ee8bad141e) (w 0x37c485845d000a 0x1434040404180e6 0x104116829f00a3 0x135c16e405580e6))))))) (q (q (q (q (q (q (w 0x2d1c02a87ef0d3e 0x143ce8a0f002e 0xa7c103807106ee 0x11744858bab045a) (w 0x7745d681f500e6 0x10412682610532 0xfd42c44055830a 0xa6402a87810d1a)) (q (w 0x7d4103826100e2 0x934485845d030a 0x2eb45078017168e 0xddc002879d03ba) (w 0x1cc020822d053e 0x14438e40559756 0x8b414f80550e66 0x146020807301be))) (q (q (w 0x1a0c03a81f10dc5 0x9841bf88af040e 0x1b440c281f503f6 0x37c020853b00a2) (w 0x2eac039845d1216 0x9340ee8bad002e 0x14614b88d28083 0x1402f81010ec1)) (q (w 0xe5c28740558082 0x261425885fb0c32 0x1d62828b7e80e3 0x1e61c885610fc9) (w 0x20621a84210015 0x2de11e80bd04e9 0x4520e5c24115ed 0x5d40e241158946)))) (q (q (q (w 0x81e0d1826e83e3 0x15ca104c1911389 0x98a10bc0330afe 0xa0a116c23f0516) (w 0xa2c132429f818e 0x2bac28a42dd847e 0xc5e120899885db 0x62419ec3af061d)) (q (w 0xe462bf803286d3 0xeee1d580af0791 0x9d21dec0af0459 0x12bc2d744418ae2) (w 0x46608c81fa888b 0x600085a302f9 0x25ea0bec0670a29 0xbb41814449848e))) (q (q (w 0x121614d854485db 0xb1c41488950d91 0xb2441444d78592 0x200449487f28a03) (w 0x107421786ba8a1b 0x107c3e645458866 0x15c63f986cb0862 0x1fc436484331051)) (q (w 0x1fe427887088b0f 0x1c1c46287ea8b13 0x167e19283cc8b17 0x1d543a384330d59) (w 0x168e4c384668b43 0x169621484190fb9 0x12cc53445b58ab6 0x12cc23245b989ce))))) (q (q (q (q (w 0xe0e1c183288b83 0x124a2dcc51b0b71 0xc4c42b449387ea 0x14741e283c70126) (w 0x2ad401f45f18a36 0xf1447d832a807f 0x107421787dc8bfb 0xfe262803e8c9b)) (q (w 0x29da33cc3130799 0x27f428280790012 0x14ec15887710ab6 0x1dc41238a1f108a) (w 0x2dfa36cc53b0562 0x1b3436dc5050842 0x1b64178871f8ab6 0x14ec1588771058e))) (q (q (w 0x1b644ed87168db3 0x14ec16282b10ee2 0x1ac415d87708db3 0x198c2b2842105e2) (w 0x14ec3c885050ab6 0x1e4e20c86ba8ec3 0x1e762ad8505123e 0x29da36cc6d90ec1)) (q (w 0x27f400487618c1e 0x1b6414e47a380f2 0x1ac236cc0dd04a6 0x1eb656c86cb0592) (w 0x1ec636c89db135d 0x14ec3b88a5f14e1 0x1e3c16986fa8f83 0x1ec43e047e59222)))) (q (q (q (w 0xfc440746d98db2 0x1f062cc86048f63 0x1fe63aa85391001 0x210e35685390d7d) (w 0x1f0636688450f81 0x47c09484050221 0x94c36c829c90af 0x1b6c2ad46d981ba)) (q (w 0x1c7e163871e90b3 0x191a434c791135e 0x108433a800907e2 0x156c020891f112a) (w 0x14e43c1488f80f2 0x210c16388a18e7a 0x2296264853e9087 0x230635685370d89))) (q (q (w 0x232639e85370f11 0x238e45288c1058e 0x238c210888f04a1 0x1e412985050ab6) (w 0x1fe416488a0911f 0x228648787548ff3 0x14dc4528279103d 0x1b64148888f1142)) (q (w 0x1b66210870484f3 0x141416282c70d52 0x1084331488f8ab6 0x223c37d82d10d62) (w 0x9e43f285050ab6 0x223e20c8b7e84f3 0x17a41fc079107d 0x1e4508405f80f2)))))) (q (q (q (q (w 0x23ee03c890c91c7 0x237a0a5c0790295 0x1e448c48df80f2 0x243e03c8938921b) (w 0x7a248cc07913d1 0x1e400541e980f2 0x2603c80088017 0x942439c07910e5)) (q (w 0x1e400b425180f2 0xb603c802c802f 0x2e8a48dc0791739 0x1e403f493180f2) (w 0x37e03c80de80ff 0x1ca12ac07904a9 0x1e4020407380f2 0x15603c80548083))) (q (q (w 0x20ba03cc0790101 0x93c32340818756 0x1d2629a87489273 0x206e3a885371035) (w 0x1d823a4c5370e91 0x2c31147618012 0x25a620583cc92ab 0x1d324bdc42f0cc5)) (q (w 0x1b4a408c8110a6e 0x1ef448c49838a6e 0x261e01485650ac2 0x26263a385370fd9) (w 0x263640f85370ea9 0x265640385370e95 0x25a24d6c0d70559 0x1b824b4c0930626)))) (q (q (w 0x108433a49c38842 0x1af44e4c5050ab6 0x203c21686cc93a7 0x1fa421686bc93af) (w 0x9e613c854293d3 0x17a4ffc83f088d 0xbc452f47bd8f7a 0x260c3754a058aca)) (q (w 0x9e44e3882a8dd7 0x5d425a85f09307 0xeac212882f1032 0x20ac4d785311006) (w 0x9c784f2 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1338767792904755849467804898082820),(4,14631403667),(5,14631403683),(6,10872832112),(8,10920940892388331929605),(11,959369536578281629),(22,842268249014116476),(25,9740205143287027277828),(30,114910240637065),(31,571997516532545009258778001554),(32,102815948365981),(40,136901345747107),(42,56523702268096275570393232),(46,11879645343),(47,95668115996806),(56,279807698323486981245152862244),(57,1035930730243580061),(58,17047724250),(60,139103053308061),(63,8523238035801056239773),(64,1031445275377049801),(74,1135043453861503001),(78,1008916279773790233),(91,11437512780695071825939),(92,524940984222544644121723814024),(98,6383136465983084429365),(105,968375087236694163),(106,1148517970739388562),(107,117658147291287),(108,963870386419859607),(109,963870386419851410),(111,8523238030302826962997),(112,1441240395807178800),(114,1148546013588021458),(115,16711630906),(126,828761848245624985),(129,990912328638914717),(133,986391133604241542),(138,4464643549974282149924),(140,71333006696414731956347029),(154,123159664304153),(165,1013405584475758726),(181,119988322805682997972582406),(182,8449626711987856973988),(185,14429659283),(188,13134590743870720876589),(189,107598235323386771469148165),(190,111225344864159679268397065),(212,10847144912193109418018),(218,15952379012785535331404239574199746564),(221,819750800968704162),(222,1035923583082487970),(223,1035927981531660455),(229,981896881100972090),(233,14362935495),(235,64684320575458385446764690),(244,105015240040582),(248,89464348029142592689324040),(256,10920972448372451778596),(259,11437445230550092947478),(260,1031427131153162388),(261,8154415712428221792309),(267,1582206226354241226135316910358532),(275,111225344855152483302383633),(278,100617461899412),(296,981896881436541108),(298,8523238030302826963044),(311,1396149973036613654),(315,107599010140682712871411717),(316,136897184047129),(322,8523251547150365302934),(335,6789226075724599992467),(366,824258248618221716),(371,11437512782895236112425),(372,11437512782895235981337),(373,279798025256529416402686427142),(374,279807698175818435469571915808),(384,1013427028241064093),(389,108312768168070),(390,13355991186),(391,116009349562502),(392,124805442584710),(394,2150185509078721673959301611405318),(395,959369537316626589),(396,1031441426750709908),(399,11953868503918762827780),(404,116561924391109),(405,125358017413317),(406,954862083559202868),(407,125358554316997),(409,1148536115768508568),(410,179226167279687),(412,1040457421292904614),(413,15436677319),(414,117112149655686),(431,15053020595190753755202),(432,112710814679174),(434,120407396073606),(435,10872832079),(436,8449568168490229342342),(449,69219342056131922356371597),(450,15348159470078624301064),(454,114912656949392),(455,128107467563177),(456,14647039066893768007684),(461,12396644407632368042000),(465,101167217877155),(466,123159329734800),(475,981902380739747986),(477,968391031027835033),(478,117110270763161),(493,118211795796118),(544,3456776132010745004018079223040450416768843780),(546,1693419987928916023),(548,7932955738440927092889),(553,13134563722822712401961),(554,13134568226422339739683),(559,126459139874978),(566,1031439776610664613),(567,1008898681950707761),(568,76473007690320084378886292),(577,886458763938104537795170590761),(578,136904768299161),(585,123158724780057),(603,125357748199465),(615,16711983273),(619,1117009813629837365),(620,124826092412250233525387314),(623,13134590746069945851940),(625,2941239),(640,1135043453592805429),(642,2072781),(643,1648378493627318318),(645,16040902830),(646,9298149886439818182740),(658,15938536383717355175986),(674,139103053717532),(675,136904701452472),(693,14351864145614343290884),(694,14499438098204019703812),(695,14647012050793696116740),(696,1135028610454421532),(697,14610172612439680614406),(698,15089787958356128956422),(699,4464643547225368592420),(700,3481897),(701,3547447),(703,3252489),(704,3350793),(705,14351918195407746891782),(706,136904701288617),(707,9150580424255361155100),(708,9335119972063175688236),(709,9335043409769998745644),(710,959366237774971033),(711,15385134061506068627506),(712,1148546013588021427),(713,3481969),(714,127008023060630),(715,1121498573139058753),(716,104466155282579),(717,1947304454500553425822304321011718),(719,1031445275242733716),(720,8154280603887161753628),(721,10957834409676634619940),(722,1139547060267884664),(723,3350823),(726,3449129),(727,206716307046455),(728,3547433),(729,986392784549593245),(730,139104865755256),(732,13134617770966043172905),(733,3383607),(736,107598567396306946577735716),(737,7010591510958326358163),(739,109956867555353),(740,3350845),(741,102816686710948),(742,109962035609672),(747,299617156988159718045254025248),(748,3187055),(750,3252549),(752,3252551),(754,14499618272979467206722),(755,14610298737421724516418),(756,17046675485),(760,544758000333630296454219604004),(761,94568872820780),(762,92369849565224),(764,3088741),(765,3449189),(766,9335079442972648554696),(768,13245271212161739063344),(770,17046978706),(772,125355198398564),(775,14631403655),(776,959382183109795997),(781,89070912028700),(782,126454710026342),(784,15237560108916392214578),(785,117658617004118),(786,116559105376340),(787,98966919331892),(790,3088753),(791,10872832064),(794,100066430959670),(795,136350314676344),(796,3416445),(797,89070643593240),(799,9408960992107929206918),(800,138549337931900),(803,123156175143008),(805,117108458356764),(806,1139547059999383672),(809,206716307038249),(810,1040449724912951449),(813,123709890470023),(815,8560298167031970267272),(816,118210788843673),(817,14631403584),(823,8043699253277296517184),(824,66498779337624997000790150),(826,119860996178004),(828,120960574455877),(839,65894279507321682803384404),(858,995415926722871430),(861,119860458913820),(876,9335047908976412041260),(877,139654957080733),(880,119860459012136),(885,1035927981128605736),(895,8412471988114417819676),(898,119860459044908),(911,139654955802677),(912,990909029164671124),(915,119860459110452),(927,1026913082406707240),(930,119860459126838),(932,117659958960231),(941,13577312604388730216457),(942,1013431424675954716),(944,119860459094178),(945,107598382910851808959569961),(952,12483231802),(956,140200283398314),(959,954865387664212033),(969,9335065932722917834780),(970,1144006124371910775),(971,8117526774615312072845),(972,14647012061241271173124),(974,16980385820),(976,123158725329017),(977,8154379719369760850082),(978,117661167190137),(980,139651399491609),(981,139651399745657),(982,16912711733),(983,123159664853113),(984,139653009809433),(985,1008895387174584441),(987,963859390900879481),(990,1076486766456979590),(992,1144018771507519516),(998,138553096503420),(1002,13208900205893397577807),(1004,14631403632),(1006,136354073247864),(1008,9297974259800998035580),(1010,16912842805),(1020,1135024766056325173),(1032,1035953270835568740),(1037,126456051982448),(1047,1031445275242807497),(1048,8449599695338834174049),(1049,123159665344633),(1050,117657945710689),(1051,123159665246329),(1052,108203030288100962167349295),(1053,139654955802683),(1054,136904768397481),(1055,1013405584475791494),(1056,3416373),(1057,963870386285371445),(1058,104466155413667),(1059,986391134678106269),(1060,139104060448981),(1061,2150158270771006118228631549427716),(1062,105015844192401),(1063,17047724257),(1064,117659959255191),(1065,3547457),(1066,3481957),(1067,56220954281838906400981132),(1068,17047724189),(1069,1026915284316102803),(1070,255035295425001064963810598944),(1071,3383655),(1072,124259512238227),(1073,136904768413877),(1074,70126220901794979903774873),(1075,16711606425),(1076,2080821),(1077,8449631219985530691718),(1078,1711489362825265260),(1079,886458763938104537794700689430),(1080,959366238378950813),(1081,71334666952927559860641949),(1082,120960574496915),(1083,14430150854),(1084,3547445),(1085,15973466176),(1086,886400735498763035597200613417),(1087,2072685),(1088,124259512524978),(1089,139104060350621),(1090,14430150806),(1091,100065961246871),(1092,1071983720276500646),(1093,3449209),(1094,117110337872019),(1095,1144053408674324684),(1096,136904701681848),(1097,2089023),(1098,16980287645),(1099,1013427028240867476),(1100,125908175700131),(1101,1878069772278399068),(1102,2150158270771006118235229424582662),(1103,102266124640309),(1104,138550679355445),(1105,1044961020786016419),(1106,16711999657),(1107,136904567070889),(1108,16711999717),(1109,16711606453),(1110,8449514108801221181593),(1111,833265447134494760),(1112,833265447134036008),(1113,136904567234744),(1114,102265454215226),(1115,7859114700806403817619),(1116,8560316187477995470984),(1117,954858789118541908),(1118,206716307120231),(1119,120960977641620),(1120,1035927980323299356),(1121,833258850064269364),(1122,139103590645933),(1123,16980418733),(1124,126456051982400),(1125,101167217713299),(1126,7859128224799693914259),(1127,1693419988264558693),(1128,125906430894243),(1129,101167217844387),(1130,3416421),(1131,3023205),(1132,206718655995932),(1133,139104060399829),(1134,828762948092846230),(1135,6789226075724264423568),(1136,8781695141208057897161),(1137,6899906537417474179206),(1138,89464237222574612355031048),(1139,8560194562796574277766),(1140,1040449725517078678),(1141,1387138925356941332),(1142,102266125385793),(1143,8560320698775009566884),(1144,11437373172956055093273),(1145,77077544292515455434113174),(1146,8560320698774942449828),(1147,88521357598816),(1148,70126220757662197494259848),(1149,6899884012822066233478),(1150,9408668240540568117398),(1151,8560329707622390669481),(1152,1076457628526428294),(1153,7416487426324184358952),(1154,9335097462319832473764),(1155,9335097462319832539309),(1156,99517413482644),(1157,1040434329870999715),(1158,57430728741759516167766150),(1159,1148522920890466438),(1160,138550008356917),(1161,8707705472689861066915),(1162,7859141724053636825224),(1163,1134990673343586328),(1164,1148522920622030982),(1165,1067479020399337635),(1166,136902688022697),(1167,16980385949),(1168,7859033637662579933320),(1169,9408681751889541742742),(1170,207998410152006948694886785030),(1171,842274297670262934),(1172,120960709206164),(1173,1139528917520195732),(1174,1139528917520195737),(1175,102816686710932),(1176,1139541012483776675),(1177,55617081735402543207702664),(1178,83571004579904),(1179,108203214782563847118823462),(1180,1008909132882002016),(1181,8449437547608159887508),(1182,1135030262943187009),(1183,1135009369000779821),(1184,102816619552941),(1185,1062977070777532579),(1186,16980344941),(1187,8707908163813708046537),(1188,842273747578904733),(1189,8449410519962276364451),(1190,9298014799894762725500),(1191,725165861937872960),(1192,9150611980239077974053),(1193,1441187619047350281),(1194,981902380202344534),(1195,837755296960323612),(1196,107599010140683813456879657),(1197,140203705983159),(1198,127008023158985),(1199,124259244089522),(1200,1013424277784043671),(1201,1040457422299799716),(1202,1139531116543770772),(1203,14698602694),(1204,117104230047765),(1205,89464311135655545251635236),(1206,11437445230550093021225),(1207,1040457422434017446),(1208,7932928714643804045465),(1209,8449626716386507464867),(1210,855785096552456355),(1211,8707903660214080315556),(1212,544759510605645776477924524178),(1213,1139532216391082048),(1214,139653412757623),(1215,16711983305),(1216,7932955736791659724953),(1217,1144037458640805913),(1218,107598567396306945705582628),(1219,140203169210551),(1220,1035944474742546516),(1221,139650191532151),(1222,1135033562149388407),(1223,8338788606713825362083),(1224,1031423832416952468),(1225,8523251547150365376681),(1226,1035951071812313184),(1227,16711999689),(1228,959367887847833757),(1229,959367887847833753),(1230,16711491737),(1231,108203214782563847118823494),(1232,11363649243207575085076),(1233,1582191373794443236556237485244420),(1234,1693493110082838632),(1235,131403183644834),(1236,9187383881097264046233),(1237,139652272201852),(1238,7896062250293172306071),(1239,17047715893),(1240,139650460000321),(1241,828749752879448200),(1242,959374484917485716),(1243,1013427027301343380),(1244,139102919499930),(1245,139650056855581),(1246,139646097760297),(1247,11437512780696078565398),(1248,32644797613767974040444964),(1249,9335047908976143605800),(1250,102816485245076),(1251,628941549893544766889701744665),(1252,139102449279060),(1253,1121495824360308884),(1254,127007687327907),(1255,8117346601489669456017),(1256,8117409653533988520083),(1257,139102448680988),(1258,120960977117331),(1259,1144053408404865052),(1260,14430126103),(1261,17114292407),(1262,837765198806908986),(1263,1693419988264558633),(1264,13872960416274486919209),(1265,111225344855152483302449200),(1266,62870636635070971071570060),(1267,123708548317329),(1268,9335047913369357680668),(1269,968375087236694166),(1270,1035927977974489190),(1271,121510733471942),(1272,55617339931263982684496008),(1273,881506399244266231986032771092),(1274,6899875013320668119180),(1275,8154023897059201384501),(1276,6383294111765882896529),(1277,117659958976631),(1278,995415926924337330),(1279,1013430874115645574),(1280,111225344855152482161532973),(1281,11437445230550093045801),(1282,140204444147837),(1283,123155503849557),(1284,123158725075029),(1285,108861718585430),(1286,17114316911),(1289,102262970515509),(1291,7416419872882147139732),(1292,118210789040281),(1293,111225344855152482161369129),(1294,105015641899066),(1295,104465887019143),(1297,117657945710677),(1299,815240603533221912),(1300,12752158772),(1301,9298280537558256238664),(1302,104466155479194),(1303,9335169524312118607992),(1304,8523364150336397279368),(1305,1116978477548445755),(1306,1135009369000779805),(1307,1121496374854353048),(1308,815240603533221972),(1309,14429634631),(1310,101167217746067),(1311,1135006623913361532),(1313,1134992876326363195),(1314,702597279286370332),(1315,1135009369000779829),(1316,9150400301163470823544),(1317,9335119980317432512564),(1318,89464347758918368374235141),(1319,89464679944432381115793433),(1320,13208332683067693391913),(1321,1135024762163732505),(1322,15680808885093716000816),(1324,1144041864204927174),(1325,136901480063140),(1326,1035932928931324066),(1328,1008892082800304153),(1329,2089071),(1330,13577952118284865044528),(1331,64684320575458385446764693),(1332,107598382910851810972770345),(1333,13134568225872584024105),(1334,1062976521022054601),(1337,1135044007576477755),(1338,1144035258342580277),(1339,97867407704198),(1340,1657386792259280944),(1341,9150400304462475493524),(1342,108203214755541697383677987),(1343,99516809453715),(1344,102266930438209),(1345,1657386792527921231),(1346,94565583691817),(1347,17114710079),(1348,819754096349077556),(1349,15680880942687753928752),(1350,1139541012483776624),(1351,990908476992716921),(1353,8486317514509389709340),(1354,124259512541362),(1355,837768498012233768),(1356,564532698138107373520033136656),(1357,1062976521022021796),(1358,100067706298422),(1359,8264956585624875040796),(1360,954873080286183449),(1361,13577600837514064396392),(1362,99516809379952),(1363,11437445230550361497641),(1364,12080619579),(1365,75262421488074242728820760),(1366,1031425481885761709),(1367,12148170810),(1368,89464348038150891925479432),(1370,8523427179288354660498),(1371,124259512262803),(1373,136351590015096),(1374,1121496924677243028),(1375,8375812718491019174022),(1376,6789217065226541039644),(1377,1031425481885515820),(1378,1076460377775333538),(1379,70126220951332925597876386),(1380,107599010100150317097525289),(1381,842274297536159913),(1382,7261870238004513334668136271986729),(1384,959369537115160729),(1385,14499438109751106387972),(1386,4169428086949006385193),(1387,824258248752439446),(1388,16911867933),(1389,1031423832416870548),(1390,8117553783565672751244),(1391,8449568151997353664669),(1392,990912328639144093),(1393,11363649242107861958661),(1394,212947450041573385342862540804),(1395,140200484659367),(1396,1121499123700572329),(1398,102266662002753),(1399,16980386005),(1400,1026919682362613907),(1401,120960574709908),(1402,1040457421293019305),(1403,119860459159610),(1405,6863004039872313966650),(1406,16711590041),(1407,32702359268957250212440356246034249900080356261892),(1408,11843318662559813140528),(1409,111225344864159682825420845),(1410,107900798693555476030062617),(1411,2089190),(1412,111225344864155832655675433),(1413,1139532214243139642),(1414,2393604140929220610521119094079558),(1415,11806353092076257017881),(1416,16980484301),(1417,16980410540),(1418,136904701313193),(1419,1139531116543885460),(1420,828761849185149081),(1421,120960709206212),(1422,828761849185280169),(1423,125359158362309),(1424,1040435979809480854),(1426,109413689352338),(1427,136901480063124),(1428,990909030103941189),(1429,89464680070535919931039782),(1430,1040432681274597526),(1431,1711436585126092892),(1432,940942028867007175288410570820),(1434,990909029164490905),(1435,117653448949785),(1436,32644797613767974376046633),(1437,99517816127552),(1438,13134590746619634556964),(1439,13134644792563942072356),(1440,8117526774613701574790),(1441,12282388544),(1442,954857686586523697),(1444,8412530538214551486492),(1445,1148522370128240802),(1446,7896035225396269170774),(1447,1144013822497169554),(1448,828761848245362753),(1450,1035953272715100322),(1451,828761848245624979),(1452,85770296098875),(1453,101167352135815),(1454,1026937827123331220),(1455,7785341243557791547526),(1456,64383085249239957564981382),(1457,140203370799303),(1458,140203169136814),(1459,17114644654),(1461,138550545940504),(1462,828762948696850591),(1463,8117409651884117090444),(1464,14430027955),(1466,127243907135471696648413220),(1467,842274297670394025),(1468,1116993324915638392),(1469,1117008714118381652),(1470,114912388489360),(1471,17047437516),(1473,9187293798107452743828),(1474,529893954117149007195187331208),(1475,89464680084053315413131300),(1476,89464680079549715785760804),(1477,1144017120562225307),(1478,8117486221324723634324),(1480,107599010140684363212816420),(1482,810740300292562984),(1483,126459139391593),(1487,7859128224800969089181),(1491,1008905280966885441),(1498,123153691705397),(1501,138550546071592)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2478455,get4 s2478455 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2478455 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20aa507c9d714e9 0x271c3fa827907ee 0x9e43d4882a938f 0x271e3798983138e) (w 0x17c427a83ad0fb9 0xb142c3855f0e26 0xee413c84b3058e 0x16cc3ee4a118aa2)) (q (w 0x1dc427a824705e2 0xb14158855f0e26 0x9e416386c90b0e 0x1ffc29c87530aa2) (w 0x1ebc1dc82790f1a 0x19344174a1581ba 0x28444114a218756 0x1e34510881512a2))) (q (q (w 0x271c50a827904a6 0x271c4ae8a1492a3 0x28441fe88069423 0x1b924a8c9510a5e) (w 0x1bbc298890310ee 0x1f12481c27912a2 0x254613c880b07f6 0x284625f84bb0f85)) (q (w 0x240c06e87a112a1 0x240e15886d48f43 0x1e324a8c24916f1 0x1e8413c8a158a02) (w 0x2896123852c9443 0xb2415888a10ee6 0x295e00585cc9483 0x203252fcaa90eb1)))) (q (q (q (w 0x28843d083fd176a 0x2886272878a8f43 0x1bc2537c3fd0f09 0x10843ee4a718592) (w 0x2a463648a75886a 0x202c559c3f10fe1 0x1de255cc7a104f2 0x1d9421a84210d1e)) (q (w 0x1a3e3a386bd0e0e 0x1e8a567c3fd1571 0x10412382f1086a 0x1b043858769118a) (w 0x2bae16382c50562 0x2ae456783f70fd1 0x247c36447a18f42 0x1e8413c8ab9858e))) (q (q (w 0x75a567c2790f1a 0x2b3c28041d7836e 0x1afa567c2790f1a 0x27fa57cc7e7112a) (w 0x9417b86bd13d2 0xcdc2ca88770666 0x192a4ffc565087e 0x247c3584b23912a)) (q (w 0x91c4914b338576 0x207c4ae88009247 0x2bbc3f64b478fe6 0xb1c5a38af913fe) (w 0xfdc298852f01ba 0x1eec57787c68fdb 0xb241ff83f70fda 0x1e864e387a1159e))))) (q (q (q (q (w 0x1e0c3c0895d0ef5 0xfdc1ff87a10f12 0x1e8656785310a5e 0x156a3f6c2f11205) (w 0x166431b49038c9a 0xc9c279847a92bb 0x271e21988c488f7 0x27fe282841d16fd)) (q (w 0x13bc2ab4acf8ab6 0x24005830a95f3 0xc9c5a9c60f168f 0x2dce004860896d3) (w 0x2de6004800b0c8d 0x200c261833714b1 0x255252cc4590a62 0xeac2f849558012))) (q (q (w 0xfdc3fa45f1884a 0x2c961258b249703 0x18425c7c3b30a59 0x10842ad46118756) (w 0xab406b82869727 0x1dc45ccc2f1048e 0x1a40ac4b9b8562 0x4c609181270262)) (q (w 0x14e43a981b31735 0x260c3d080dd0ffe 0x1f725cdc2790f1a 0x1dc42af84f515c2) (w 0xac436485870e26 0x161e41482c7058a 0x1e341dc8b9b0756 0x2dec2c34b9b84f2)))) (q (q (q (w 0x9e41dc881d0a6a 0xb2413c878d1736 0x222c3c2790f1a 0x2e6e2188b7b883e) (w 0x6cc1588b990ecd 0x1e8406e89fb0ff6 0x161c298852f1306 0xee42a285709733)) (q (w 0x6cc5928338973b 0xbc412382869743 0x13d457087449747 0x1ab42d086f70abe) (w 0xeac1dc87550e76 0x2b861fe85868b43 0xab427a810916f1 0x10cc17882470abe))) (q (q (w 0x2034325870b0ed2 0xb1415885a115c2 0x161c2998983058e 0x10bc5bc4ae19732) (w 0x11645d0852c9733 0x2b8453785869743 0x161e2c38a6f0592 0x2b863ff85351039)) (q (w 0x2b8429785310ff5 0x2b8627a87dc8ff7 0x2aca51dc0bb1475 0x161e13c880b0b0e) (w 0x2572559c3f11015 0x1c4c3b882f1005a 0xb1c16282b10d92 0x1d6415d86b092bb)))))) (q (q (q (q (q (w 0x108421a87448577 0x1e041588764974b 0x2eae15888b49753 0x1fca5d6c3fd0b0d) (w 0x291a5d7c7810592 0x297c3c74a478592 0x242c3234a47948e 0x1c2c3b482f10b32)) (q (w 0xb1c16282b10d82 0x2eb4403874b0f0a 0x14cc29789830f42 0xc30e45878b0e) (w 0x10c5c58124900f 0x1dd448588e302a2 0xac436689d70e2e 0x19fc3c882c7058a))) (q (q (w 0x25743c64983887e 0xb1c15886ae92bb 0x247c15dc2bb13af 0x1e844c1856505e2) (w 0xb244ae47a18b0e 0x94c523495d8f1a 0x291e4d789db1307 0x2ae43c647a18f42)) (q (w 0x247c3564a5f84f2 0x297c299873d058e 0x285255cc7a10b0e 0x1e8455c88a10a66) (w 0x25f441547a184f2 0xac44ed876c942b 0x28544ae852f0f12 0x27b213cc2790f42)))) (q (q (q (w 0xb244c68a5f0a5e 0x161c3d082791192 0x12741c7849684f3 0x161e1fb8aa0871f) (w 0x1a323b6c9cf11c5 0x10843b047a1922e 0x104123855b0a0a 0xac434086850d16)) (q (w 0x18ba3b0c2c7058a 0x134c19d48e3813e 0x9e43d049178992 0x27b601b805e92bb) (w 0x285643382790ec1 0x285650a886712b9 0x9e450a88670d19 0x2d6c48c890c942b))) (q (q (w 0x297e0db8498921b 0xac4389876d0ee1 0x18da550c677058a 0x1c4c3b8809f00fe) (w 0x1fe16282b11542 0x1fa550c2b10ee1 0x1a8416386c914ea 0x14043fd807f84f2)) (q (w 0x2e2e50a878d1573 0x28543c6807f0a01 0x25040de8ba280ff 0x1b24389877100e6) (w 0x33c16382c50562 0xf620dec2790d42 0x6f2280c0cf130e 0x1e344348b8b00fe))))) (q (q (q (q (w 0x24cc31b407f942a 0x14241c741bd8456 0x33c4918aa0871f 0x9e4350828f1572) (w 0x250604f86369267 0x1fa4c3c14d01e2 0x21a450a878d1266 0x24ce1298a3680ff)) (q (w 0x2e94210853912a9 0x210e42185050ab6 0x21242ab88db1731 0x1fe642187f891b7) (w 0x1e9c3a7819f0ad5 0x7c019847f0afa 0x89c28880970136 0x186412b8b2b0392))) (q (q (w 0x17fc2fd88790b62 0x265440d84650446 0x247c24f84dd1312 0x230429f8559125a) (w 0x147416482c7131a 0x5d419f82790a36 0x24cc464897f1022 0x1fc4cb86eb0ff2)) (q (w 0x108412a8b72803f 0xc0a04bc6c30e1a 0x15f41368583027a 0xe5c01982010e82) (w 0x144453c801b001e 0x9e41c28517044e 0x25845bc413d8446 0x144c54a83d90726)))) (q (q (q (w 0x158427e8489091a 0x95c595813d0b22 0x214c43c85b10c32 0x11942ff85fb11aa) (w 0x1474111809702ea 0x25e26e849f0a36 0x2a3209ec9c30d4d 0x25c36387110842)) (q (w 0x1564454855b027a 0x25e2a1853f0a0a 0x22a41d580ad16b9 0xfb45d789330ff2) (w 0xb1404b87ad0f8e 0x39c49987f9058e 0x1f3209ec2c90562 0x243c223839f0836))) (q (q (w 0x20342b2814f0896 0x25c33d87ad027a 0xb1c16282b101ce 0x1fc16489330ff2) (w 0x39200fc01f10d2 0x2da204bc53f0762 0x2c30440e5883e 0x1414331413d8012)) (q (w 0x5cc3174097812e 0x1eb43f2898301be 0x1fc49987f9012e 0x21a4583801f10d2) (w 0x17a04bc8a5003f 0x2431d40df829a 0x1a2429b869c833f 0x9e400f8097133a))))))) (q (q (q (q (q (q (w 0x13cc3ee401f80fe 0x89e0c68904812f 0xf4c19b83ed0f89 0x156427a87dd0762) (w 0x135c41487130fe2 0x20743c682c9058a 0x1d4c29c87ff0a6e 0x111a12ac01f00fe)) (q (w 0x1584284814b0b4a 0x1584434426d8cee 0x106c16a86c8870b 0x112c22383750fba) (w 0x19dc1c285090296 0x954405826d1052 0x1fc3a98537103a 0x7c43482790d42))) (q (q (w 0x1fe0f281f8803f 0x23f20fcca750ab5 0xb1c50742558196 0x29641fc87c884db) (w 0x11841364385803e 0xe7e067888484db 0x1fd2136c26d135d 0xb1c1f786cd125a)) (q (w 0x14c440182790d4a 0xa3c142447f803e 0xe161c2880e850b 0x27aa26bcb250505) (w 0x1bcc289c28f0366 0x9b613687908a3b 0x9b219cc4d70671 0x20b2136c385087e)))) (q (q (q (w 0xe1640782c908fe 0x1fd41f985950f91 0xb240ba882d0be2 0x14c4401898b019e) (w 0xe1425782790d4a 0x9b428e801f1032 0x14c4401898b019e 0x7c3c882790d4a)) (q (w 0xa3c0d9833884db 0x9b613688268673 0x25721c2c2b10d15 0x14cc344868d0ec2) (w 0x1c2223fc279003e 0xb1440086bf138e 0x7c29882c9058e 0x135e00f85310fce))) (q (q (w 0x1684496824713ad 0xb141588a410a5a 0x14cc1d582c9058e 0x147622c847f003e) (w 0xac45d7868f0b15 0x135c28e82c7058a 0x118400f826d0a66 0x1cf41cf878089af)) (q (w 0x14cc29884d70f06 0x1c1226bc47f003e 0xfbc00f451d8a0a 0x15f61368aeb0ad7) (w 0x1f942c1c2f11299 0x15f42c5c9830f5a 0x15f626b826d0592 0x1ab437b8ba51189))))) (q (q (q (q (w 0x15f416382c51142 0x1e122bec01f0a66 0x135e26b857d0ad6 0xbc41238a1f0ed9) (w 0x1c243b380ad0866 0xb1c16282b10d7e 0x7c4fd826d0a62 0x15f416488008afb)) (q (w 0x7c419801f0a62 0x24b435b457d88fe 0x7c32a83f90f76 0x1b022c8c47f058e) (w 0x1d1a2d2c7e9125a 0xac42d285910b42 0x7c29982c7058a 0x16462a8857d08fe))) (q (q (w 0x19ec05685710ed9 0x22843d689830fca 0x164416482c7175e 0x164623f801f0a66) (w 0x6742d88b870d8d 0x1bfc5d18633096a 0x7044eb88d90d86 0x166432345a1858e)) (q (w 0x1da4178802d0b4b 0xac42d0856b0e16 0x9b42a8801f058a 0xfbc3a5456b819e) (w 0x11fc00f85330ad6 0x135e2c8857d09ae 0x9b42b5c2c90b15 0x14cc26b88a109ae)))) (q (q (q (w 0xe7c39e44d7803e 0x7c29887830a66 0x15f61f78780873f 0x7c3c2847f073e) (w 0x1d742ad439f89ae 0x159415882c705e2 0x2e940a5844689af 0x142426b86510d5a)) (q (w 0x7c29982c70ac2 0x11fc1cf814b84da 0x135c2b588a089af 0x135e00f826d0a66) (w 0xbc43ac8b331305 0xf541ec852b11e6 0x135c3c1873d019e 0x14cc298847f073e))) (q (q (w 0xe121cfc01f04da 0x11fe2b2838585e2 0x4a20cfc00b033d 0x135e21a8045808a) (w 0x1a2c48585990c75 0xb1415886810d0a 0x10bc0cf456b858e 0xe7c2b586828b17)) (q (w 0x9e4136838504f2 0x188a1c2c2790d1a 0xa3c1428975018e 0x7c298839f0dca) (w 0xbc415887668ad7 0x7c29887830ad6 0x17d22b5c38504da 0xac435386d50b32)))))) (q (q (q (q (q (w 0xa1459086d7058e 0xe142b580cf073e 0xe7c3f6826c850b 0x144c142839f0dae) (w 0x9b61c2856b019e 0xd541b989670e89 0xcdc01d84cb10ca 0x1d2c1fc801e850b)) (q (w 0x9e434482850e82 0x14cc4fd839f0da6 0x2282142c26d003e 0x9e434482850296) (w 0x7c299826d0e7a 0x1a74280874e8297 0x14cc0a587fb12fa 0x9e400f853b0a5e))) (q (q (w 0x52e0548a76803f 0x24aa0ebc00703ad 0x117452f426d8162 0x107c218872684f3) (w 0xe160c08636850b 0x1b321cfc09f0c49 0x28431b4501858e 0x2bb44c187368a27)) (q (w 0x16465d586268ad7 0x227c38d82b30de9 0x17c653886d08b43 0x244439b82cd0de9) (w 0xe7e056839e8d1f 0x20b234ec41f16fd 0x28431746eb859e 0x1d3e0c4862e8e83)))) (q (q (q (w 0x1aaa3aec2c70d51 0x1c6a3b0c6f50596 0x27e402f476d8576 0x27b23d3c003020a) (w 0x18c2cd47bb8046 0x166e2108b7880c7 0x2b5a3f6c15d15ad 0xb3c36647f994ba)) (q (w 0x20464cd87f48ff7 0x37a40dc2b50ee1 0x53407840df828e 0xc3c3384147806a) (w 0x20760c086248ce3 0x191a421c1810c5d 0xac4355489f813e 0x17a479c2b51183))) (q (q (w 0x5fc0e882290456 0x27c46e860483a3 0x24162a286bc91fb 0x3dc07a806f11bd) (w 0x1db2488c0cf11bf 0x101c1db476d856a 0x24ce20e897a9257 0x6cc2628ab511f1)) (q (w 0x28406380f691f3 0x25760ab80f8929b 0x6045af830b0791 0x2bc07b8265004a) (w 0x63c19e8b5c92c3 0x8c05782650302 0x25344b0497b8076 0x253611f828f12f6))))) (q (q (q (q (w 0x258640783ef1055 0x26ba4bdc7f510ce 0x1e44280897b112a 0xef64bd83bd0e72) (w 0x17d2280c74f04cd 0xc74233474f8312 0x25f600485cc92f7 0x2b124c4c2410a59)) (q (w 0x126424a815d82ba 0xdc61b88468892b 0x241a17fc13305fd 0x2e62483c4c308b2) (w 0x80c138498d883a 0x265600880328407 0x8bc29589d904e5 0x271e0c486369387))) (q (q (w 0x18da4bdc17712f5 0xb343b887130082 0x61448949d9856e 0x24de0d189369227) (w 0x12ac2438a3b10dd 0x83417f49eb8346 0x11c2108008841b 0x76c17f811f0246)) (q (w 0x93c0828599055e 0xa6413142ff813e 0x21824fdc0ab13db 0x4dc0874861849e) (w 0x1c5415b86f8941f 0x28de126852c942b 0x283e1558a0f055d 0x18ba00bc0170679)))) (q (q (q (w 0x1ad421b4a3b8146 0x47c091804703d6 0x98c05086349483 0x296614a824111a6) (w 0x12624fac22913e9 0xa5458c4a5d835a 0x98c122838494bf 0xe16469851304d2)) (q (w 0x29c646988cb0c5d 0x267a04dc09b15c5 0xe5c500499f8946 0x3f2500c4b109ce) (w 0x62c13440fd8316 0x2a361958b1a94eb 0x1902550c92f1501 0x2a844468ab991a6))) (q (q (w 0x2b8e2628476958b 0x191a575c3ad162d 0x2841324b179196 0x29d449e4b19848a) (w 0x29d405586c094eb 0x29d614a880d059e 0x10d4592c4f50ab9 0xb417f86049657)) (q (w 0xb1415887170eea 0xb1c36685510f22 0x2e22016c791077a 0x117452e42ff8346) (w 0x5a44e243bd8992 0x297605086048993 0xf224b0c9610fe9 0xc944da836986d2)))))))) (q (q (q (q (q (q (q (w 0xc941b489629667 0x2586567896086d3 0xa5446988cb0c09 0x27ec121860496e7) (w 0x1c5a5c3c2991196 0x1b3430283a30596 0x258414c88cb170e 0xb63c8802d0e72)) (q (w 0x258640783ef0fe9 0x1a725c3c02d135d 0xebc5a083c906f2 0x1c5c3ba80410c0a) (w 0xb3c16682b70d9a 0x1ce434ec0af0cfe 0xb44168961170e 0x2ac36649618f22))) (q (q (w 0x1ce414c82cf1542 0x20b44b0882b170e 0x1a52016c791005a 0xdc24b0c3fd140e) (w 0x23544f9436f86de 0xc0c2e8884106e3 0x67a4f9c2230966 0x10e2503c4350842)) (q (w 0x108456e4b8793fa 0x156c2828b8695bb 0x18861d48620970f 0x198a2f7c5810bdd) (w 0xa5c5554b8989ea 0x8fc1448b1c9557 0x8fc14482629717 0x62c12285f29733)))) (q (q (q (w 0x14414b89cb04c6 0x10405285f4974b 0x325d5c6a70d9e 0x6040064bad814a) (w 0x2be621a8af89763 0x2922513c041144d 0x234c5604a498082 0x2a845408bab1596)) (q (w 0x1b22540c2cd059e 0x1bc2524c7131492 0x2ae2560c7550512 0x2255cc6cb16ae) (w 0x2dbc0488047076a 0x250a098c1050262 0x8fc2e149438312 0x1b3c0c285f48b87))) (q (q (w 0x62c0c085f296af 0x63c3a74b5796ae 0xc1c18484808e9f 0x2ece2898262860f) (w 0x6043204bb58746 0x2ee60c28636976f 0x283c5dec407055d 0x58c1884bbf9312)) (q (w 0x2f0e04f86269783 0x2d5a5e2c21f1605 0x3fc0484bc79196 0x29fc31a40d181a2) (w 0x10ac00440ff8d5a 0x10c47d4bc98836 0x2f245b781231797 0x2a4c30e8bcd820a))))) (q (q (q (q (w 0x2f32039c073100e 0x2eb400688078006 0x2eb601881c69527 0x2f360828bc90245) (w 0x10409181050c4d 0xc141848462979f 0x2d244038608860b 0x904361870d0082)) (q (w 0x2d265d589c48613 0x2eac5a4880716ad 0x10454948078482 0x2ef42964a938482) (w 0x1b14039870e9757 0x11c00440738482 0x18d45e486c596de 0x1bdc02080ff04be))) (q (q (w 0x54447d4bbd8d5a 0x42420d812317a3 0x10407f8bbd04be 0x2ef637b86510482) (w 0x156c28284190e4d 0x1e76163879c97a7 0x156a5eac4291649 0x24c44be47938f26)) (q (w 0x1adc20c82cb0e02 0x247c2ad85590a0a 0x25f60048a569263 0xe6a52bc4ef0e09) (w 0x13e2019c0330bde 0xb3c3634bd783ce 0x1dc4524820897b3 0x1dba5edc7350e26)))) (q (q (q (w 0xb3415b87111526 0x2f6e1678bda9527 0x1b1a00dc01b00c5 0x3f2031c2cf1526) (w 0x285435780fd852a 0xe6a549c2b70ad6 0xdb6288851506da 0x157a5eec4bb038d)) (q (w 0xa2c5da4a4b9496 0x89a5efc7130e6a 0x8fc54e422788b2 0xdf61be832a953b) (w 0x26325cfc243173d 0x10fc4b0498d884a 0x2f0e0558bc292c3 0x25ca55fc025157d))) (q (q (w 0x131447f497388b6 0x1db6089876c91ff 0x2b8a4a4c2471291 0xa2c2e14ae388b2) (w 0x34612580d08b87 0x75a08ac52f0229 0xa3c48641d78492 0x74600281d0921b)) (q (w 0xe1249bc4a5126d 0xa545384385852a 0x2a4e1678a9294e3 0x2ab25dfc241177d) (w 0x132c4324aad8482 0x24de29b893690cb 0x2dd2549c2cd1525 0x2ef43564b7589ca)))))) (q (q (q (q (q (w 0x27ae29b89ea977b 0xa2c11f8bc704c1 0x89e2628226978f 0x1bbc35083850e69) (w 0x296652c871897c3 0x2b2c46588d30be5 0x7745074acb852a 0x2f9615d86aa97c7)) (q (w 0x297a5f3c8d30c35 0x2bec1344be98482 0x2fae5ab826895f7 0x297c0558295048a) (w 0x2fb60058a7694bf 0x2712047c08f1255 0x1c4c524892b8316 0x2fc60b2845e97df))) (q (q (w 0x2fce40080cf0d45 0x18ea2d3c5a70c25 0x8243424bf58152 0x2fde15b82cd0d16) (w 0x67a5fccb9b0261 0x2a5fdc2470b66 0x2ff61d6830f12e6 0x28e25ffc0411471)) (q (w 0x300613482610486 0x29c1854c038316 0x109c44b8c05878a 0x225a603c041112f) (w 0x225e020864f002e 0x301a3f0c7e10e29 0x30141e34c07802e 0x10451c8208980b)))) (q (q (q (w 0x2f6e1668bda9813 0x2f6a56fc23f15bd 0x21c25edc2b70592 0x221c2044c0b8482) (w 0x303620e8726910f 0x2f4a607c3e90d7d 0x1443124c118f3a 0x2d02609c297147a)) (q (w 0xd3260ac52708ba 0x305e1928353007a 0xf145a9c32116a5 0x306e2668c169833) (w 0x156a60ec45b0295 0x6ac31b4c1f931a 0x308e0c582a09843 0x9cc0d381a51345))) (q (q (w 0xa2c4c041a584e2 0xc31d41a7847e 0x2f460828bd084e3 0x1caa612c2c70e6d) (w 0x2bea398c731066e 0x234c30d8be90156 0x1a2a57dc2951196 0xadc3408685144e)) (q (w 0x2dac5fb82cf059a 0xadc36a4a278d46 0xb3449f4b6b8de2 0x309250aca15127f) (w 0x2f2c5e64be9859e 0x90400180a516de 0x1aac5e786f496df 0x2f3e5ab8b489797))))) (q (q (q (q (w 0x3fe07f80410d59 0xedc4d381650a59 0x16cc2cc85630556 0x22720b2c2410d52) (w 0x15a2332c79b0cca 0x2d23cdc2ab041e 0x22763568b27010a 0xb7c44987c10e2d)) (q (w 0x1123e0c2cd059e 0x2c41f805f0856 0xadc3b841df83be 0x1f0444989b097ef) (w 0x25e04b87128f83 0x189a332c7cf0cc9 0x1a3c35580410b32 0x26c62a882cf15da))) (q (q (w 0x3096365842b1019 0x309e25981710385 0x30a6307800917d9 0x30a2107c20f0a15) (w 0x14143934c2b8a0a 0x30be30c8bc4985b 0x308e1338c2304c5 0x202a616cb931859)) (q (w 0xb843a545b58b6a 0x134c29f4c318ed2 0x1f04427882c9867 0x42403a484f9126) (w 0x1d61208a2d170e 0x213c03a871f0e71 0x1f0441682df0772 0x224c3ab82e10eea)))) (q (q (q (w 0x1d441d87748e3f 0x20b41dc82df109e 0x1e8a03ac8930f82 0x1c5c3ba8845048e) (w 0xb14158855b0a0a 0x20b416f80750e72 0x1d6449871f0f82 0x1c7e0208a3d0c69)) (q (w 0xa823d1c3f71565 0x2ef438f47c1839e 0x192238fc6f70d5a 0x192611f8b5b0512) (w 0x1584014848d0f79 0x14fc19982f505e6 0xbc413f47bd8aca 0x1664179883e84ff))) (q (q (w 0x10431180a5179a 0x22a419d484f8cce 0x138c5284ab392fe 0x57c53b44e392da) (w 0xbc4155859914b6 0x2946146823f16b6 0x2dbe0828bc916dd 0x2e1e06e87bd14a5)) (q (w 0x205c2718b63103d 0x14fc19983311566 0xcce378875501ba 0x14fc2a184d30539) (w 0x207e1788b6489c7 0x17523c9c5050f25 0x4cc17d45d59516 0x2a2e2cd855a8267))))))) (q (q (q (q (q (q (w 0x223a559c47d0a15 0xa82447c55b17aa 0x2764550859905e2 0xb3416786c91492) (w 0x2d524ecc2b70ee2 0x2f3c524c0410766 0x2d5612086a70d9e 0xb341678bef13b1)) (q (w 0x2a024ecc2b70ee2 0x2d52540c1c1052e 0x2d263678b490322 0x1ef25aac3f11279) (w 0x201c3674b6381ba 0xf7c38448078d4e 0x213e1ef884e96cb 0xf7c35f4b6596ca))) (q (q (w 0x2d9616682cf16ca 0x124a5dec3f10d81 0x17a5b2cb6316ca 0xbd4002883f13ce) (w 0xee40b285f305e6 0xadc3b882cd059e 0x5a413380a5109e 0x201c4cb80731382)) (q (w 0x27644bf83091502 0x90416682cf01ba 0x16fa0b2c2b70ee2 0x304103856114aa) (w 0x1cc27281650d7e 0x265c24f82230612 0x18c3de880712fe 0xb3c03a871f0a7e)))) (q (q (q (w 0x27645b28a81059a 0x18e15b877101ba 0x28c2039c9971691 0x1dc037845f163e) (w 0xecc09887a70a5a 0x243c17982f50412 0x19ac2b28a9f0c8e 0x226a037c2410082)) (q (w 0x2c3c42e85d10a42 0x182430e822309ca 0x25fc4cb8a49001a 0x103c0a1804100ea) (w 0xb3c1dc80dd00de 0x2ef41208b6516aa 0x265c524406f859e 0x3fc020819114ee))) (q (q (w 0x1bc32886ad0dee 0x2a0416682cf00e6 0x3744ec8b650482 0x4d403182b70ee2) (w 0x147c2e0406380c6 0x1be46a86390aaa 0x2944178889d0559 0x9044ec806304d6)) (q (w 0x37416782b70ee2 0xa5c55c40638772 0x1d419940738316 0x4c6531893681ff) (w 0x8e403980ff14a5 0x2e1c50a8771056a 0x1ce03188290eaa 0x248c0418a510169))))) (q (q (q (q (w 0x29cc1468b270ee2 0x374031882900e6 0xfc439640638772 0x2d65b1856a80e7) (w 0xb2405a83df0e55 0x2d417889b0816b 0x18c2b582c90e6a 0x37431f8a52816b)) (q (w 0x8c407f41358cf6 0x4d452985830eaa 0x2d441487370d96 0x18c2b5868f17d2) (w 0x2d61fa87c480c7 0x75207fc1f900c5 0x158458384890922 0x156427a87dd152a))) (q (q (w 0x1594487822b0072 0x1c4c0c582410cee 0x1b2415a87710596 0x4d41f287fe826b) (w 0x18c39a80ff0b6a 0x247c3d140b5816a 0x18c05a82c70d92 0x3fe1598770816b)) (q (w 0x4d6031891f0925 0x4d4269883d1859 0x150a09ac063016a 0x2f4c04e4165852e) (w 0x1d8445384f8813b 0x2720eac5590a0a 0x138a04ec1d515d2 0x276c04e84d3107a)))) (q (q (q (w 0x594479409d81ba 0x2d409a809d0ee2 0xfc45bc409d80c6 0x156c2828421016b) (w 0xb1c3ce8bbd0f3a 0x16d204ec063013a 0x2d209ac06307e2 0x156c210891f0a0a)) (q (w 0xfd449840b580c6 0x122426a41d580c6 0x14fc2b0898908d6 0xee40ea84390806) (w 0x15642ad8505013a 0x7560318135016a 0x4d40ea8997160d 0x4d46088072826b))) (q (q (w 0x1754181407380c6 0x1b0c53082230966 0x231c3c986a70d8e 0x1d43b888ed056a) (w 0x18c2ac84dd013a 0x27cc3614135816a 0x298446386c70dfe 0xb143ce86a70d52)) (q (w 0x4d40398099058e 0x2742ac84dd016a 0x17ca031c07500c6 0xc002867b059a) (w 0x1d6179879a80e7 0x2d5a04ec23d0001 0x2d60e08bb7059a 0x1a609380690245)))))) (q (q (q (q (q (w 0x18a09ac15f1695 0x246c23c406387ee 0x7e615b86ae83ab 0xb143554309859e) (w 0x1d7437a43338596 0xb1c36343338666 0x1a9c5c586a8881f 0x1be45c586d488d7)) (q (w 0x135621a859a8927 0x4142cc820d055d 0x4145b78b271482 0x10430280a514fe) (w 0xee441682cd0e2e 0x18c41582410cfe 0x247c03187b0841b 0x1c5a106c3f7041a))) (q (q (w 0xb3c41682cb111e 0x1ec4031820d0d9a 0x20ec416420d80c6 0x18c1068775056e) (w 0x26bc48f87b0841b 0x83439c82c70d9a 0xb34414406380c6 0x20722c1c713041b)) (q (w 0xa5c51e8c011332 0x166e031868f0482 0x166c37882cd0d9d 0x1fc22c1ca150b06) (w 0x166e2c18063112a 0x156c2198c130dc5 0xb1444a87288b7f 0x18c2c1859b0b7e)))) (q (q (q (w 0x166c44a87068b37 0x1b222c1c0630b06 0x166e38985830596 0x16fe29f891710ed) (w 0x166c2c181650665 0x1a9c16586ce8b37 0x1fc22c1c5830b36 0x1746031859b9206)) (q (w 0x27622eac41d0dc1 0x11e230ec82901ba 0xb2439a463f96d2 0x17462e888290c3a) (w 0x2d4230ec4e50fd5 0x18c39482970316 0x1b8c2e88583175e 0x300a335c0630fe6))) (q (q (w 0x290c3b846d5852e 0x1cdc57486d50dff 0xb3c35546d580c6 0x1cac1f2872d112e) (w 0x17442c18ae90b7e 0x19ac2c186d50b2e 0xb2432045978ba2 0x3941e346d5814e)) (q (w 0xeb461440e58792 0x142c15485628e3f 0xdf44fa812703ea 0x7340e786d5079a) (w 0x109c29f84e3114a 0x10412980dd0a86 0x5c5ae41cd899e 0x8c029865e839f))))) (q (q (q (q (w 0x2dec186830b09c7 0x1041e483c706f2 0xc3c18684e28a17 0x138e020850b075e) (w 0x138a0e7c67b039d 0x1b5416481cf09a6 0x174433584cf039a 0x7362c180410b2e)) (q (w 0x1eb20e7c24f17f1 0x165c4c18597039a 0x2ddc4c9881e839b 0x734148824705e2) (w 0x7362cb89830ba2 0x133e1208c1d0411 0x2f8a271c2cf0d4d 0x302c054814b1102))) (q (q (w 0x9040c88209099e 0x2f3c40381ce899f 0x138c0f381130162 0x1bc4335858301ba) (w 0x2fdc0e685f1039a 0x1ca20e6c1cd0de2 0x1af457484e3858e 0x1af440d80631392)) (q (w 0x156a285c0631392 0xf944aa4597981a 0x14142ad841d131a 0x7342c1850b0b7e) (w 0x10bc128450b8ba2 0x14142ea855a8b07 0x18c0e6850b0dc6 0x1fcc1668706839b)))) (q (q (q (w 0x27445ab450b80c6 0x23c22dfc0b11816 0x16fa2e8c23905c2 0x21c421380b517a2) (w 0xb3416782410d52 0x1a3c2858a1500e6 0x16fe03488fa80e7 0x302c05a81050246)) (q (w 0x90436580b1084e 0x19ec2858a150596 0x1ce34780730e2a 0x73403983fd1279) (w 0x2d61d5830080e7 0xcaa285c1530059 0x2e62236c36308da 0x10c461445d58162))) (q (q (w 0x164068830a8cbf 0x107c218800a8cd7 0x17540588195079a 0x45c45b8a768dab) (w 0x8fc0ac83cd00a6 0x9ec17c828b0162 0x196208bc6d5173e 0x22544ee867b056e)) (q (w 0xbc408b8151107e 0x65208bc2f905ee 0xc00381e900fe 0x10c41bd81270222) (w 0x45c1be832b06c6 0xbdc17885d50162 0x624186407f85f2 0x8fc32f411792c6))))))))) (q (q (q (q (q (q (q (q (w 0xa345ad4195883e 0x9ee11f863714ee 0x1d6217cc23f10e1 0x1e3c37d832b8582) (w 0x4d415545d5942a 0x8fc2ea82f1026b 0x2e8c0ac89788cbf 0x94013805300b2)) (q (w 0xbe432f8b9f14ee 0x8fc05883af075a 0x2c41e3828b032a 0x287c5e04159832a) (w 0xbc46058a250b32 0x1c7c18042f9847e 0x48a180c9b70642 0x16450f811100fe))) (q (q (w 0x2c41d783ad14ee 0xa1a32fc195047e 0x1fc001805f15ce 0x4a406b811102a2) (w 0x11b41be866b024e 0x8fc058865f0796 0xc0405a828b032a 0x2c42ea8b9f10e2)) (q (w 0x19c203fc159047e 0x25242d98a1f03be 0x1fc17882ab0b32 0x65411f80b102b2) (w 0x2d60c4830e80ff 0x302c2cc82f9143e 0x2b7c2ea823f05e2 0x6542ad407f80fe)))) (q (q (q (w 0x8fc131807f01af 0xb84553407f8162 0x6560d8838e82b3 0x1e1c37d81710dad) (w 0x3de5c280f683bf 0x27120e8c1ab03a1 0x29c0e742f98152 0xc06053862e839f)) (q (w 0xf121c7c21d184d 0x1ad45074425884a 0x197e15f86fa88db 0x17ec44585b90a79) (w 0x176428345b98966 0x197a2ecc31f0bb6 0x1ac4054862f030a 0xb5c35845db8162))) (q (q (w 0x13e61b184f88cbf 0x197c3c7855f141e 0x1bec05885db0eb2 0x61412e818902be) (w 0x11b22edc0a90c5e 0xafc3ac446d8cb2 0x57c2ed846d0df6 0x2c431786b1030a)) (q (w 0x14f212ec25d0152 0x11b625982bf803e 0x2b642e086b51289 0x95c15d8523141e) (w 0x18cc315887911aa 0x1ac438e865908da 0x197e4408a0e8bb7 0x176c335c5430f19))))) (q (q (q (q (w 0x11b433546d58126 0x8cc12b88410c56 0x58436a80410eb2 0x66c0cb8af102be) (w 0x1c7404981690f0e 0x18ba236c6d704ba 0x1eb43f280a7030e 0x11b4335c25d0e3a)) (q (w 0x1d6442386b08dab 0xb440af81610cc6 0x1bec0c984ef0572 0x24cc38e88c50abe) (w 0x64e12e846d0daa 0x157c20e842f0cdd 0x1eb415d82af03da 0x18bc0428087014e))) (q (q (w 0x11b612e871d02fe 0x1f9416888950d61 0x97438e846d0df6 0x7c46741938326) (w 0xef44af81d28dab 0x58437d81790f12 0x29c317817f02c6 0x6621dec25d0e3a)) (q (w 0xef4059800708da 0x1cf447585b710aa 0x24c0b4829b0522 0x97438e833f0326) (w 0x197c15d43bd8f0e 0x10444a89828cbf 0x24cc2ad471f8e3a 0x197e38f865e8ebb)))) (q (q (q (w 0x2bc40af816302c2 0x1c741de819b032e 0x1d7433543bd84ba 0x176a1dec3bd0cd7) (w 0x10bc36b8af10cde 0xb6c2af846d0226 0x17143c786fb0802 0x137427284e7062a)) (q (w 0x5ec23284670f32 0x1d64335878709be 0x148c1198235046e 0x21e446a8257045e) (w 0x12e429e86330c56 0x1df43bb83bd0f1a 0x7c04981690cae 0x1c720bdc25d0e3a))) (q (q (w 0x58c0af825d0cbe 0x66c0cb8af102c2 0x265c3c4416184ba 0x65e236816082c7) (w 0x18cc315887906e1 0x66e04984af0daa 0x16dc42a817902c5 0x1e34148873d11d6)) (q (w 0x5fc37d84e70336 0x5840bd877b0126 0x97438e81930f0e 0x65c0cc409382d2) (w 0x22049c25d0126 0x19ac049416189e6 0x58c3bd40938f16 0x1fd403186a482c7)))))) (q (q (q (q (q (w 0x11e42778bec82f3 0x12bc5c8417b952a 0x8fc144893a82ff 0x65e60586808327) (w 0xcf20ccc41d0b15 0x66e4b1882f0306 0xf1c1d583af0f6d 0x14b41218b40846b)) (q (w 0x83c2b142378756 0x11f4583420f8556 0xb6e2ee85ec8523 0xc562a584e10aa9) (w 0x1e0a19eca87040d 0x12b45d6437187ca 0x8e41748440877b 0x1006279866285d3))) (q (q (w 0x71a038c4fd00e1 0x301c3d64441844a 0x11b632c87e51306 0x24185830f0789) (w 0x3062256c60f0016 0x14c439544df8a4e 0x15dc38744e1803e 0xb2433d454b8e1a)) (q (w 0x2d1a2bbc6590c9e 0xbcc2b2458b8642 0xecc06483d68b8b 0xf5e22c89768193) (w 0x1e020f2c20503c9 0x18ba2edc9f7084e 0x17760208123020a 0x1e042188b7b0c5d)))) (q (q (q (w 0x10447185dd13ee 0x37c2e2802c8cbf 0x1bec32c865f029e 0xb63c7898305a6) (w 0x2354510867908d1 0x1e0400f853d0c56 0x171625a817507ee 0x29ba2dfc1050b7d)) (q (w 0x1e0418085c50bb6 0xb4c37d804107ee 0x1e3c4c1802d0d1a 0x10447185dc805b) (w 0x253c180c9830fca 0x1e3c2ed843f0d1a 0x100620084788b8b 0x17141fb846d0f01))) (q (q (w 0x17161d5831888db 0x1a343c1877b015a 0x176e1fe83e307f2 0x1e022dfc24f0b7d) (w 0x11b43c283ef0bb6 0x162a016c02d0f0e 0xeac1e383c9083e 0xf8c1fc87830ef6)) (q (w 0xb438e80b10cb2 0xe461c8860c805b 0x692016c02d0af9 0x23542318019013a) (w 0x14f4314862b0b76 0x128c2288533022a 0x1e444ed873c813b 0xebc0ea830e834b))))) (q (q (q (q (w 0x2c1c41041d58a4e 0x31c3fc828088db 0x15f6145823f000e 0x7561d683c103a9) (w 0x23321e0c0a113e1 0xb7c139458b848a 0xd8c0848b8c8bb7 0x179e2a685e68bbb)) (q (w 0x19fa2d3c5a70a0d 0x9c01289dd1746 0x194402d805900a6 0x1fc167861a8c1b) (w 0x18bc17e80631176 0x2a7456b828704e2 0x9c00280250006 0x194402d805900a6))) (q (q (w 0xf6a138c60d054a 0x193a17ec029004a 0x183433d8271057a 0x196615a861a84e3) (w 0xa94328827b0b21 0x14001862f0c1a 0xa8c06b865884f7 0x18bc138860d0ca2)) (q (w 0x9ec29d80050006 0x35c56b859081af 0xa943288027004a 0x14001862f0c1a) (w 0x19242c840d78382 0x1834152865101ae 0x35e00280030c5e 0x190c56b82b10c9d)))) (q (q (q (w 0x9406b862500c6 0x18bc3068651004e 0x164206bc0050006 0x9406b8283047e) (w 0x18341528651004e 0x9e00280030c5e 0x199a06bc3db0f6d 0x9c632383e307b6)) (q (w 0xa400280250006 0xf74505427b95de 0xc13d82a38c4a 0x9ee0148005004a) (w 0x1401280030545 0x9ec2bb42a38052 0x186c167862e8b23 0x164405780f3029e))) (q (q (w 0x1401180250546 0x35c13d867b0006 0xa400280250006 0xc15182710546) (w 0x35e0148005004a 0x9c619783a5069d 0x6608a801908c5 0x186a13dc4af0a29)) (q (w 0x106430742a3912a 0x14142bb432f8a0a 0x18361f486668b23 0x19fc02d899716cd) (w 0x10bc0ab80b88c1f 0x15dc2ab8435065e 0x1640298023004a 0x19dc3218afd0006))))))) (q (q (q (q (q (q (w 0xf6c30640b981ae 0x22ec32e8029004a 0xc31780b900c6 0x14c02d8059000a) (w 0x199c1f286468173 0xc841a783db073a 0x8c01280631176 0x16c02c80530052)) (q (w 0x164221ac0050006 0x2e421a864315fa 0x19dc00280030c5e 0x2c5433b40b981ae) (w 0x181221acb6701ae 0x1400180d7039a 0x35c24286768aef 0x9448a895c890b))) (q (q (w 0x164602c80530046 0x10d2306cb670c09 0x35c33b829b00b6 0xb1c31744358cfe) (w 0x2b4057861b0c9e 0x2e41bd837f079a 0xd3a324c0050006 0xddc1bd80290046)) (q (w 0xfb432e464f8172 0x191c32486250c9e 0x190e32180050006 0x190a324c3ed0c8d) (w 0x14001864707f6 0xd44263860c8c87 0x1400186430cba 0x19dc02d80290046)))) (q (q (q (w 0x2e41bb837b01ae 0xddc1bf844286a3 0x11b205cc3510172 0x11f419d43519122) (w 0x116622c846c8677 0x11b222fc47d08bd 0x122423644918922 0x122e245846c8913)) (q (w 0x11b224cc49908d9 0x126c2364497892e 0x127624e846c8937 0x11b20dfc47d037d) (w 0x131c23644c38986 0x132e265846c898f 0x11b2262c4c508d9 0x123423644c18982))) (q (q (w 0x6ce0d9846c891b 0x11b222ec45d08d9 0x123c23645098a12 0xcde19b846c891f) (w 0x11b20dbc1b708d9 0x6c423641ad835a 0x6e60dc846c8363 0x11b2306c8a908d9)) (q (w 0x25bc236464391d2 0x19464b1846c8c9f 0x11b232cc9cd08d9 0x2a6c236465d932e) (w 0x199e536846c8cbf 0x11b2335cac708d9 0x2c8423645478a8e 0x19ee470846c8cdf))))) (q (q (q (q (w 0x11b233fcab508d9 0x242c23645858b0a 0x1c7e23e8b968e1f 0x11b201fc03f08d9) (w 0xce423645958b2a 0x1d86432846c8673 0x11b213cc27908d9 0x11f4464478991fe)) (q (w 0x1e665d0846c8f27 0x11b23cdc88908d9 0x75c23646558caa 0x1e8e596846c83af) (w 0x11b23d8c90708d9 0x23e42364495892a 0x1ef6571846c8f6f 0x11b21b4c36908d9))) (q (q (w 0x2bd42364227844e 0x1fe660a846c8f8b 0x11b22a5c47d0a95 0x11f41074117822e) (w 0xf5e1eb846c841f 0x11b20cac19508d9 0x11f45f8419b8336 0x11f623e857c88db)) (q (w 0x190206bc0d70ced 0x196c197861b059e 0x2e4029838d0886 0x14001862f067e) (w 0xcbc30785cc865f 0xcbe002800301ae 0x19222bec3ed0b99 0x22ec0028003065e)))) (q (q (q (w 0x166029805b00b2 0x1642e6897f04e1 0xa401180050006 0xcbc06b80b900a6) (w 0xf841ed862280b3 0xcbc3238029004a 0xbb2012c0050006 0x9402c405b9126)) (q (w 0xbfc18985a2804b 0xe942288175069e 0x25fc304871f001a 0x14c01480230cba) (w 0x17342fa80b9004e 0xa64313862f004a 0x35c19780590b22 0x2172011c003000a))) (q (q (w 0x18ea012c23905c2 0xbf4311802307ca 0x1402c832f0c8e 0x15dc31d40238006) (w 0x14001862f090a 0x8a013c0230382 0xfec2e64029886a 0x18ec197864709a6)) (q (w 0x1400180230052 0x1892001c02701ae 0xc3c1fb87b3084a 0x16001863b0616) (w 0x18bc03182a30c49 0x8e313862f058e 0x2bda013ca9d14ed 0xad42a240299312)))))) (q (q (q (q (q (w 0xa2029c0630c4a 0xc3c188836106ca 0x14c2ad40298006 0x189a011c0230052) (w 0x8c32080290592 0x8c3204029856e 0xe7c33840238052 0xc1dc861b173a)) (q (w 0x189c00180268053 0x1fba013c01f0a66 0xcd453e40538c3a 0x1164260847680b3) (w 0x17e001805e8173 0x23ea06bc00310d5 0xc48042718006 0xbb6001890e8547))) (q (q (w 0x7a217ec0031231 0xc1b041e98006 0xd8600186b4865f 0x239a187c003061d) (w 0xc1b243a58006 0xc46001831086cb 0x42a185c0030615 0xc53b410b8006)) (q (w 0xf860018b4087b7 0x52a212c00316bd 0xc338414b8006 0x12160018b60886b) (w 0xda2269c0031665 0xc00b43698006 0x15de0018bfc802f 0x30122c8c0030ff1)))) (q (q (q (w 0xc5f645a38006 0x133e00184ce8c1f 0x37a0bdc00302f5 0xc11b40df8006) (w 0x2d600180b4846f 0x16fa0cdc0030335 0xc0ea45bf8006 0x10bc20e87d88007)) (q (w 0x7740208a0e83ab 0x19410b461d800e 0x4b44b581f103fe 0x8c400f82751406) (w 0x2bc49440658346 0x7fe60f880c83e3 0x17a10bc2c70d81 0x93449c46498196))) (q (q (w 0x203427a8a8a8cb7 0x19de16f820e8ce3 0x1e142ae84d5042d 0x1b04338870a842f) (w 0x85c3c282c7058a 0x9242964217901a 0x10742ad44d588ba 0x85c58b872c8ce3)) (q (w 0x1ece16586c08d6b 0x1fa23fcc46d0555 0x1ffe4068063183e 0x1ad2403c6990f0a) (w 0x85c396829511a6 0xc5c3f44807900e 0x207e34c82a100c6 0x11840f38b131019))))) (q (q (q (q (w 0x14b44c685909043 0x20f615987689077 0x5ec504832316f1 0x2a544c483b3016a) (w 0x85c396880d0482 0x116c0b9864682f7 0x2084402883302f6 0x20f43f480630d32)) (q (w 0xc8e4c6892882f7 0x203241fc4590a59 0x85c39680af0646 0x26342384323906e) (w 0x1ecc03f881e88e3 0x1cb441e853b01ba 0x1ece403817b042e 0x62432383af08e1))) (q (q (w 0x1ecc34c80af04ce 0x1cb40bd883d0482 0x2084402880d042e 0x2634462417b901e) (w 0x8fc41d4471901a 0x201422286530e96 0x20243d783ab08e2 0x1b9c34c80630fd2)) (q (w 0x20340bd870b100e 0x1d2a238c2170e5a 0x8b44048805088a 0x85c39680af09a6) (w 0x1e8c01347af88e2 0x1d2c06780c90516 0x194c29987f7066e 0x1ebc3f489e107ba)))) (q (q (q (w 0x1cb440386e708e2 0xe8c35a4027842e 0x11c610b872d0516 0xabc20383d51065) (w 0xad43b481dd0c3a 0x191c12183a301d6 0x1cb405580a10d82 0x1fa40318699042e)) (q (w 0x322075c17b0e16 0x191c41980c9866e 0x1b9c4e2816905fe 0x1d2c40485b1100e) (w 0x1fa4031869908e2 0x9c31980eb1212 0x85c396817b0e16 0x5a453f86468d6b))) (q (q (w 0x1b04095801b0392 0xb9c15a830304e6 0x1ad43b48c310472 0x16ec3e880eb1212) (w 0x18cc2d888530c52 0x202425d846f004e 0x201c37382170e5a 0x1a64238874b0a66)) (q (w 0x5ec38587e900c6 0x9e227852c8037 0x1fa200dc1ff0035 0x6c3df83f30646) (w 0x6c3ff86988037 0x3ae0f38b128037 0x261200dc01b0f09 0x2bf4396417b960a)))))))) (q (q (q (q (q (q (q (w 0x1e140318699042e 0x6e3f4801b1016 0x6a10bc1c10399 0xcec43b401b83fe) (w 0xb9e16786c083ff 0x45e08b80a906d1 0xc8e12182450c8d 0x11c622e88810c39)) (q (w 0x1ad600d8b9f05cd 0x1ad432381cf05cd 0x1e1415b877101ba 0x15443c2893d0036) (w 0x1e120e7c53b0036 0x73e0e787e900c6 0xe8c36082d70e15 0x6c191864713f6))) (q (q (w 0x73c34c82991196 0xde41ba8356839f 0x154449e87848647 0x222c29e43578036) (w 0x1ad60db816686eb 0xe6a385c33707a5 0xb6e1b5831f05b6 0x1da2039c55100e5)) (q (w 0xb9c00d431f856e 0xdae167801a85cf 0xc7a3d1c2c90035 0x1fa43d1872d1816) (w 0xb9e173801b00c6 0x6c173818b174d 0x92c14f42e786ae 0xc7e01a890c853f)))) (q (q (q (w 0x248a3d7c5511525 0x1efe14787b3818e 0xb9c34c855114e9 0x1e8c39642e78036) (w 0xbc410742e785ce 0x9c409147f7848e 0x4145cd806980d2 0xd5c020865b0c8e)) (q (w 0xb9e173878484e3 0x8a6115822900bd 0x196e3c282b70035 0xc542aa856f0bcd) (w 0x235431c845504ee 0xdac3c245e789ca 0x6c1048ba686d7 0xdac3608041113e))) (q (q (w 0x1a641ab865b0ed2 0x1ffe3f4878500c6 0xc6c2f3807d0c8d 0x18e42aa851f08c6) (w 0x1f443cf866911aa 0x1da402082e70dce 0x13943f483570cb6 0x1d2a2f3c01b1012)) (q (w 0x14442d784fd12b6 0x13942f386170c56 0xdac36087ff100a 0x11bc407865b0ed2) (w 0x1b9c40484bb0f0a 0x1692173c01b05ce 0x10444f89cf05da 0xb9c20584150d82))))) (q (q (q (q (w 0x196c3b4880f06ae 0x1e1403186990036 0x73c5d342e78fd2 0x6c3c282e71016) (w 0xadc1388768839f 0x1cb416786c10162 0x1e140e7801b0f46 0x35e19280d68037)) (q (w 0x5e02080170b45 0x1f8a0e7cb450fdd 0x114458642718522 0x1e7400d42e789ca) (w 0x225435c435787da 0x1ee41ab87cb058e 0xd5e3be82710cba 0x1df41ab82c90fbd))) (q (q (w 0x29e4111877c86af 0x18c42c987d706d7 0x7c1ab87db0a7a 0x11be1ab87db097e) (w 0x12fe1ab83f90fb5 0x1f7a2d1c18d07ad 0x168c3e984e51092 0x87c38183f30f96)) (q (w 0x164c5418a7909ba 0x9c400f853d0c62 0x12fc00d846f0dbe 0xd5c3ed87d70972) (w 0xdd430c421f8efa 0x11be1f987da86eb 0x9c426583371171 0x1df403186930076)))) (q (q (q (w 0x87c3dc8aef0f96 0x2bbc3e583dd0f9e 0x126225fc3570fb6 0xeac3854499866e) (w 0x1696316850e8b47 0xcdc3b0896716a5 0xf8c1f787cf0f96 0x6c1fe869304e2)) (q (w 0x1ee41ab87db097e 0x241b344bf843e 0x179a323c00b0bcf 0x1944217841d0306) (w 0x179e27786668307 0x196e20c83ef0035 0x60c3e583570fb6 0x9c410f87b9097e))) (q (q (w 0x1ee425f85e70c8e 0x60e2ad8271043e 0x10bc25fc41d0c8d 0x88c13d46678ab6) (w 0x18c42c987d70cd3 0xe1c00f84b50a7a 0x60e0c186df0716 0x6a333c6670f95)) (q (w 0x54400d442d885a 0x53e0a7801a82a3 0x6a213c4270035 0x10a400d439d873a) (w 0x10ae215801a8853 0x6a211c4230035 0x105c00d43a18742 0x106620c801a882f)))))) (q (q (q (q (q (w 0x6a20dc41b0035 0x54c00d41498292 0x1136226801a82a7 0x6a221c4430035) (w 0x112c00d4447888e 0x10de21f84368037 0x10ea21cc43f0871 0x10fc0ab443b887e)) (q (w 0x10fe4c689e882af 0x1772225c1c114bd 0x70403945dd883e 0x10a420c864680e7) (w 0x19743ed46998ab6 0x1b9e5a983c88d83 0x1a4c60f83fd0d81 0x26345a983cc8e5b))) (q (q (w 0x1b9e1d586e68e97 0x1b9c3e783e30e95 0x1b0439680af15d6 0x1c0c14a8b1c8e5b) (w 0xe1c3348bc50dbe 0x24423a5c4af0716 0x222c22287430516 0x179c3e9874b0c32)) (q (w 0x19941d886470fae 0x134025852b07ba 0xd741ad8359009e 0x1df403186930d82) (w 0xf7438586648e97 0xd64027804d0096 0x1d2c360835d06b6 0x9ea3a5c72d0f96)))) (q (q (q (w 0x88c3e985af0c5a 0x1d0c2f386df0976 0x9e432381ad0fae 0xe1c19b83b10932) (w 0x11743be86c10716 0x9e41ee87ce84f3 0x2841b382430cb2 0x1f2c03186930d82)) (q (w 0x9e63a5877d0e5a 0x1f2c0318a190d25 0x1d0c33283370b46 0x222c29e85af0a62) (w 0x1b7c3e986690c32 0x127c26584c30fae 0x12c1c5838704f2 0xd6c1ac804f009a))) (q (q (w 0x9e63be86c106ba 0x1b0413c81830e49 0x179c32341838efa 0xcdc4b381831532) (w 0xd6c36083dd0cca 0x12c027804d06b2 0x1a620c1c66706ba 0x9e60c187b907f2)) (q (w 0xfd413dcafd0d25 0x12fc3e5821f0e4a 0x60c3dc85050ab6 0x1df403186928307) (w 0x60c13c87da897f 0x10a42ae418384e2 0x132e10a8ab284f3 0x4fc22384270d71))))) (q (q (q (q (w 0xe1c02d413b8276 0x1dc221405b8716 0x105c3234077888e 0x17c03b813f8846) (w 0x15942b08139042a 0x15763f183ab07aa 0xe2c1c4838705cd 0x143a173c1830fbe)) (q (w 0xafc3ed437586ea 0x11644a342bf86ae 0x139454c862d8986 0x13c026804b09ba) (w 0x1f7c1ae835b06b2 0x87c3dc82710306 0xe1c2d282be8c8f 0x4fc0cd42bf8716))) (q (q (w 0x12ec25786df1532 0x1f6c3dc8647057e 0x12c1ab821f04e2 0xd6c1ac804f009a) (w 0x2bc01e413f86ba 0xda41a9834d031e 0xf608b83250ca2 0x12e436f85850fb5)) (q (w 0x1c9401e87b9097a 0x1b7a0cdc49f027e 0x129c25487db114e 0x66e09f87250336) (w 0x12843ed865d0f71 0x66c3e984af0962 0x4ec02d87e28337 0x2bf43be86930446)))) (q (q (q (w 0x4fc39285850dbe 0xdd202dc7d70336 0x1f3c1c583870a62 0x1f5c272819b0aba) (w 0xb9a09dc1830fbe 0x1f6c455805b0e92 0x1c942ae87d30276 0x16e3eb819b027e)) (q (w 0x121c42f861506d5 0x1d0c3a486df0346 0xe2445588a70c1a 0x66c09f87250716) (w 0xf6261803c8277 0x11d426883e70f71 0x88c38186df0322 0x143c53c84dd09d6))) (q (q (w 0x18c442f85930faa 0xe1c3be853d0c52 0x66c09f87250716 0x4ec3ed87cf0a62) (w 0x1f7c3eb855d00b6 0x4bc0aa405b8306 0x1dc20480af0162 0xeb420b8447078e)) (q (w 0x1394257850e825f 0x60c3ef838b070e 0x91412183668277 0x5561fc87b8827f) (w 0x1a4a0cdc05b064a 0xf8c1fe86650776 0xd64027804d0096 0xd3602d835d06b6))))))) (q (q (q (q (q (q (w 0x19540ae419b8336 0x1a4c24c867b0ec2 0x12c1f183fd0cca 0xd6c1ac804f009a) (w 0x130c22c805b06ba 0x1ee419282710ca2 0x5760cd8725043e 0x12bc15f834d0e49)) (q (w 0x1f4c0c187df09ca 0x2d4a0cdc7d702ba 0x2a545a9421f93de 0x1ee43928665027e) (w 0x12bc1fc82bf07c6 0x12c0cd87d709ca 0xd6c1ac804f009a 0x60c3ef805b06ba))) (q (q (w 0x2afa09fc15d0fa6 0x117419b8643043e 0x66c09f852704e2 0x1f3c1f1805a827f) (w 0x4fe02d8155027e 0x14e426388630e85 0x5561ab87250a6a 0x2c4494841f0dcd)) (q (w 0x19943be82cf0d72 0x13c026804b02aa 0x1f7c1ae835b06b2 0x1f6c1ab87250306) (w 0xb9c3eb4155827e 0x228c1b3415d894a 0x22cc1e480a904be 0xd5c3928325099a)))) (q (q (q (w 0x60e1d5813f0fb6 0x168c0c1815d0fa5 0xd5c392891d0dbe 0x5560aa813f0fb6) (w 0x16c0aa83e50f9d 0x1f6c1ab872504f6 0xfec3494155827e 0xd5c392805b15fa)) (q (w 0x5543dc813f0fb6 0x1f2c14c84be80b7 0x150c1ab872500b6 0xd541f783a0827f) (w 0x1654066805f0f76 0x4fc3ed805b0f96 0x116433d8213066e 0x2c620aac4c30c9e))) (q (q (w 0xf743e5415d831e 0x1f6c0aa87cf00b6 0xfdc3e54155827e 0x1f6c0aa869300b6) (w 0x4fc2374155827e 0x5543dc805b0f96 0x2864222874282ab 0x199434987b9066e)) (q (w 0x12c1ee83f707e6 0xd6c1ac804f009a 0x222c02d87cb06ba 0x5543e9813b0c32) (w 0x9c43eb813f0fb6 0x1a1403186fa8097 0x13e03c855a809b 0xadc345405b8d46))))) (q (q (q (q (w 0x29431d804100f3 0x18ec02d80ab00c6 0x2ac02680a500c6 0x1441fb878c80b7) (w 0x16c34680a50c5e 0x101c296413b8156 0x2ac1ef868c827f 0x18bc1218a9482ab)) (q (w 0x4620c1c783014a 0x1174236840909ee 0x18bc0c2818308b6 0x106c1d88363014a) (w 0xfc420d855b0f06 0x4660aa80ab0d1a 0x7d40f482a310f5 0x5240a8805f03b2))) (q (q (w 0x474052862f030a 0x476055868d07e2 0x4920aac42b0cc5 0x1e42088c05d0222) (w 0x163c2bd8603159a 0x8e422887930a4a 0xddc22641838e7a 0x11c088419b8016)) (q (w 0x66c020800b10e6 0x18bc08e811902aa 0x2ac34683f1014a 0x2ac026805b0276) (w 0x16e1d0834e808f 0x74a088c8670e79 0x34e3e281b301a6 0xbaa08cc04b1345)))) (q (q (q (w 0x12c2b9411d8096 0x55602585748277 0x17920cdc04b06bd 0x12c57f41d98096) (w 0x7d6025884a83d3 0x272109c04b05d1 0x12c032409d8096 0x1960638ad68097)) (q (w 0x1e0210fc4290cc5 0x21dc38442718eba 0x18c429e427b87d2 0x24a443a80f68547) (w 0x8de2c8823681ef 0x49a15fc0af1211 0x14b2173cb8d0f2e 0x168c40142e9847e))) (q (q (w 0xfdc06e87ab0fea 0x20ba175c65307d6 0x1e521a6c3ad082e 0xa2c4b889110142) (w 0x1ce4401898b047e 0x2cd21a9c01f0a62 0x14f21aac325084e 0x26f417586a506a6)) (q (w 0xd4e0af830a85d7 0x1a21abc4190ce9 0x10fc2ad40698212 0x1a4362862486b3) (w 0xd6e02082411472 0x1e045d782c713a5 0xd7e2ac87f286bb 0x63c26288ad11e9)))))) (w 0xadc3b2436788b2 0xd5e282835686d7 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1338767792904755849467804898082820),(1,8449568168489692463253),(2,1139499776368328825),(4,14631403667),(5,14631403683),(6,10872832112),(8,10920940892388331929605),(11,990909028560642205),(12,881449881962199249174848618501),(13,13959954528),(15,974901),(17,89070240276505),(18,31132238197548901296578592),(19,14094319715),(20,7859042642662341443612),(22,9297866144818074746921),(25,237708971094869580593655521284),(30,1031441426146566246),(31,567036991072847916094341660774),(32,102815948365981),(34,8117490718327281189009),(35,815237854216757292),(37,28319894875150207070679122471971175489453024133124),(38,94568201232428),(39,16979878045),(40,136901345747107),(41,1026937271662518356),(42,56523702268096275570393232),(44,7261909810680061145029287881261091),(45,7416482938119330529376),(46,11879645343),(47,11678236816),(49,5704785945),(50,824258248752439443),(52,8117553783566880710804),(55,1032479775865320711377205403684),(56,591769494917767521491613196324),(57,9408614189644900737049),(58,140200283357359),(59,14765138016),(60,837753101963763736),(63,1148535015250239645),(64,1031445275377049801),(71,117661972979867),(73,117109062541376),(74,1135043453861503001),(75,9150652539580336504876),(77,11363649259700249575429),(78,90552815720601943951204319367493030490054622340841478),(90,1031440325292630162),(91,11437512780695071825939),(92,1121522214451314790),(98,6383136465983084429365),(100,968384431072108646),(104,7748456757111532191891),(105,69218382699329952165290086),(106,1148517970739388562),(107,1031449123533430937),(108,963870386419859607),(109,963870386419851410),(111,95668317429913),(112,1441240395807178800),(114,1031441426750349460),(115,16711630906),(117,16980410413),(123,66498779220542402140995720),(126,815246651652546713),(127,102262634979373),(129,990912328638914717),(133,120409073926299),(136,136899465838646),(138,544994935452770340),(139,8449568162993879294054),(140,163424709612943488351884935172),(142,34154478955102280763031558),(151,120410818912352),(152,13209017231312645709865),(153,860289795624386721),(154,9408695264337355702437),(157,1783450743219552262),(158,125358956970084),(159,124259512238235),(163,55616823408919120069165201),(164,88521357631584),(165,959366238378934421),(167,88521223381088),(168,88521223315552),(169,88520954880096),(170,1841997538375368710),(171,725166411895406689),(172,11437445232199628939305),(174,8449437547607555776659),(176,1067479020399337619),(177,136896043352128),(178,16711590057),(181,119988322805682997972582406),(182,8449626711987856973988),(185,14429659283),(188,139652205051969),(189,2292179710789637620596498720129049),(190,111225344864159679268397065),(191,107599010176718108034105380),(193,3691700636670061444113664466968617),(201,1031424932129874068),(202,9408857408767146664038),(203,64382199792004273633722392),(204,1139532216055037976),(205,1837526928123854914),(207,119860458881048),(210,12549881910),(211,968378385771700377),(212,10847144912193109418018),(214,92919941062758),(216,96218610196582),(217,100616656707686),(218,15952379012785535331404239574199746564),(219,100616522457190),(220,100617059360870),(221,819750800968704162),(222,5030493195932348730587519055364216),(223,819750800968704103),(229,981896881100972090),(230,1148483880039546905),(231,116559775957041),(232,55617339989819574940057736),(233,14362935495),(234,139103053717616),(235,7896035226495378194534),(236,1769972933713297474),(239,1026915284315275301),(242,102266461053090),(244,3991987215448883082569658491182933721760268292),(248,990910129817165977),(250,262470491963644302907209203716),(252,837755300987019292),(255,118211795812455),(256,10920972448372451778596),(257,93696104951668803683893295),(259,11437445230550092947478),(260,1031427131153162388),(261,8154415712428221792309),(262,1135043453592805421),(263,1148522371134931047),(265,421969742433686649593598532539770254524420),(267,1148510821765619737),(271,1139532216390123584),(275,1139536611417333862),(276,97318390276254),(278,100617461899412),(282,8117526748223476236409),(283,990910129817165926),(296,981896881436541108),(298,9408668240540568117401),(302,959366237506412608),(310,1139528917520392349),(311,1396149973036613654),(312,16979230784),(315,107599010140682712871411717),(316,139104060285024),(317,7859204782689387642905),(319,9408681751889541742758),(322,995412627718119476),(328,2089063),(335,828762947891437715),(337,233104586227816),(349,12483526709),(351,959366238043398297),(365,29017319088586640263872516),(366,824258248618221716),(371,66498779337630495162974356),(372,124258908299445),(373,206725232664617),(374,140200551866512),(380,959369537115160723),(382,140200551833744),(383,89464680079549716725309476),(384,76170443923776332519440437),(386,1603340847951945795),(387,13208400242012188368963),(388,102265051390017),(389,13221773458),(390,13355991186),(391,14161297554),(392,15235039378),(394,1711436585059000412),(395,959369537316626589),(396,1031441426750709908),(399,9408663734191557648521),(401,1044956623343788168),(404,116561924391109),(405,102262970515501),(406,954862083559202868),(407,13758644370),(409,98967590502465),(410,179226167279687),(411,118210990497894),(412,8449433037409784873062),(413,13423403111),(414,93701159931524692765384726),(422,1031444725486919776),(424,136904567095398),(425,108313372303506),(426,8449568162991060492384),(427,1139532215987470420),(428,139094664052764),(429,66498742340564505190441044),(430,14227767349),(431,129756600172628),(432,121510733242538),(434,14698168466),(435,69218825407669225529745510),(436,8449568162992671064166),(437,954865383973224513),(438,7464758664006427647793953608433680),(439,13134550210374026240036),(440,117654254256153),(446,125357748953229),(449,69219342056131922356371597),(450,1116992224732848248),(454,114912656949392),(455,10920981453922304860198),(456,13540234422471194910724),(461,12396644407632368042000),(462,114912724066400),(463,729669461565677652),(464,114912455172192),(465,101167217877155),(466,1044945625341378696),(475,981902380739747986),(478,89464311009550906924777497),(480,55617340025843423485517960),(491,1062975417483559014),(493,11946705042),(496,990909030104211618),(512,69219342083151319486726208),(519,85769423691829),(523,121510733455456),(524,139103053766752),(525,121510732996704),(529,121510330736736),(530,950359038520238226),(531,121510330343520),(532,139103053652064),(533,121509793472608),(534,139103053258848),(538,990909026882715794),(539,9298154428528259072097),(540,8154442781860312612961),(541,9298154428527721807969),(544,89464680084040121072099336),(545,14765654112),(546,1693419987928916023),(547,14765260896),(548,7932955738440927092889),(549,815244451823951916),(550,120960239009888),(553,13134563722822712401961),(554,13134568226422339739683),(556,15369789542),(558,15235047526),(559,125359560605799),(565,6752323568275110035484),(568,7859155246398733312102),(573,8560320691627646886052),(574,6752323574879495544935),(575,9408663719890926346264),(577,886458763938104537795170590761),(578,7859263336088862007444),(580,131407277744230),(581,128108339978342),(582,131407277514854),(583,131407277252710),(584,131406874599526),(585,6863013053661456990248),(586,70126036357782601903415398),(587,1071984269830963302),(588,8560307181928007909478),(589,1071984267951915110),(590,1071980969417031782),(598,120960910532812),(603,125357748199465),(608,136904835899494),(609,128108474212454),(610,128108473950310),(611,136904835670118),(612,102816485113893),(613,16040583271),(615,1031441425207042221),(617,1031441426146566292),(618,115461003173990),(619,9334975827192111595665),(620,124826092412250233525387314),(623,1022438076323635401),(624,117659824758903),(625,954862082686722077),(636,130307430506668),(640,8449424035157996879936),(642,2072781),(643,1648378493627318318),(644,140203772993638),(645,139648782508177),(646,9298149886439818182740),(649,9150400301163202388088),(654,139102852055084),(674,139103053717532),(675,136902688047206),(677,564552646189020381631666815012),(693,138550948823105),(694,14499438098204019703812),(695,14647012050793696116740),(696,1135028610454421532),(699,1031441426817589394),(700,3481897),(701,3547447),(702,900808995714637909),(703,3252489),(704,3350793),(705,76472712533407704160846004),(706,136901345747046),(707,116561655308313),(708,9335119972063175688236),(709,959366236768223379),(710,959366237774971033),(713,3481969),(714,118210990096486),(715,1139527817404776500),(716,104466155282579),(717,139104864895060),(719,1031445275242733716),(720,102266662387777),(721,118211795820646),(723,1328622920084013102),(726,3449129),(727,206716307046455),(728,3547433),(729,986392784549593245),(730,139104864895072),(732,15532703507747539623977),(733,3383607),(735,8117409654083744333971),(736,107598567396306946577735716),(737,855784546662293651),(738,1031442526463664276),(739,109956867555353),(740,3350845),(741,102816686710948),(742,109962035609672),(744,11437373174605591011353),(746,16912957612),(747,299617156988159718045254025248),(748,2251609940124371713167009396408324),(749,11437841578103627202582),(750,8080633273821294731412),(752,3252551),(755,1139536613565079654),(756,17046675485),(759,2760969),(760,1135006073418686504),(761,94568872820780),(762,92369849565224),(764,3088741),(765,3449189),(766,9335079442972648554696),(768,13245271212161739063344),(770,17046978706),(772,125355198398564),(774,16711983206),(775,119860459094162),(776,968391031631978653),(781,89070912028700),(782,981887535050760355),(784,124826092412243085223149587),(785,117658617004118),(786,116559105376340),(787,98966919331892),(790,1062975420436652134),(791,10872832064),(794,100066430959670),(795,136350314676344),(796,3416445),(797,89070643593240),(799,8707894651365021622436),(800,138549337931900),(801,968389382095683686),(804,824254399589310608),(805,117108458356764),(806,1139547059999383672),(807,1031442525658071142),(808,1031441426146426982),(810,968384433085423718),(812,115460667629670),(813,1139532216457437269),(814,16711753830),(815,1062975419631042662),(816,118210788843673),(817,14631403584),(820,911160443089542837006366154793),(821,70126036357782601903390822),(823,855784545454309478),(824,16980336853),(826,119860996178004),(827,1148520721262895167),(828,120960574455877),(831,8449369985366539518054),(839,138550546104385),(846,9371905355681153130561),(858,68311061118291729234288742),(861,119860458913820),(866,66498963701488990584733843),(874,1693419987928916021),(876,9335047908976412041260),(877,139654957080733),(880,119860459012136),(885,139654888693789),(895,9297996768450534375489),(898,119860459044908),(901,118211594494054),(903,842268249416818790),(911,125355600715879),(912,990909029164671124),(915,119860459110452),(920,7416487432919978786868),(927,1026913082406707240),(928,815240603264786496),(930,119860459126838),(935,1031423831544315944),(941,13577312604388730216457),(945,107598382910851808959569961),(950,102266661511197),(952,12483231802),(956,140200283398314),(959,954865387664212033),(964,1031432078418583654),(972,1031439775671066726),(973,1071982616738316390),(976,138548666081304),(978,117661167190137),(979,463042169349179571497212215443),(980,139651399491609),(982,16912711733),(983,837762449692139585),(984,9335083936124767674470),(985,9408681751889541537939),(987,69217755442460957411967078),(989,905319193217540233),(990,1031432078150107238),(991,9408681751338846199955),(992,9150634500990155759768),(994,1031433178601300070),(998,138553096503420),(1004,14631403632),(1006,136354073247864),(1008,9297974255401676275756),(1010,16912842805),(1014,6752323573230899241110),(1019,140200283398247),(1020,8412737719193124094055),(1021,139648446734401),(1032,9371774751293637337172),(1037,102262634979357),(1038,7822234731705210650708),(1047,1031445275242807497),(1048,8449599695338834174049),(1050,117657945710689),(1052,108203030288100962167349295),(1055,125908175700070),(1056,3416373),(1057,815244452360765504),(1058,104466155413667),(1062,105015844192401),(1064,117659959255191),(1065,3547457),(1066,3481957),(1067,56220954281838906400981132),(1068,17047724189),(1069,1026915284316102803),(1070,255035295425001064963810598944),(1071,3383655),(1072,124259512311955),(1073,136904768413877),(1076,2080821),(1078,1711489362825265260),(1079,886458763938104537794700689430),(1082,120960574496915),(1083,14430150854),(1084,3547445),(1086,886400735498763035597200613417),(1087,2072685),(1089,139104060350621),(1090,14430150806),(1091,8117553796211532824727),(1093,3449209),(1094,117110337872019),(1097,2089023),(1098,16980287645),(1100,125908175700131),(1104,138550679355445),(1109,16711606453),(1111,833265447134494760),(1112,833265447134036008),(1114,102265454215226),(1118,206716307120231),(1119,120960977641620),(1120,810733699196215324),(1121,833258850064269364),(1122,139103590645933),(1123,16980418733),(1125,101167217713299),(1127,1693419988264558693),(1128,125906430894243),(1129,101167217844387),(1130,3416421),(1131,3023205),(1132,206718655995932),(1133,139104060350560),(1134,828762948092846230),(1135,6789226075723727552660),(1138,89464237222574612355031048),(1142,102266125385793),(1143,8560320698775009566884),(1145,98966516015163),(1147,88521357598816),(1150,628929157296944978227444760725),(1153,139104865656952),(1154,1139532212229275676),(1156,99517413482644),(1158,9408663734191557648528),(1160,7932928714643803938964),(1161,8707705475438841536675),(1168,7859033637662579933320),(1169,1148520721666203798),(1170,207998410152006948694886785030),(1171,842274297670262934),(1172,120960709206164),(1173,842272647731814548),(1174,1139528917520195737),(1175,102816686710932),(1177,139103053717568),(1178,83571004579904),(1179,13208364209366676987945),(1183,138550947881005),(1184,9150314730021503279224),(1185,1062977070777671843),(1189,8449410519962276364451),(1190,959367338091946137),(1192,136351724232824),(1193,1441187619047350281),(1194,119861130395734),(1195,837755296960323612),(1196,107599010140683813456879657),(1199,124259244089522),(1200,116558434082913),(1202,1139531116543770772),(1204,117104230047765),(1205,89464311135655545251635236),(1206,11437445230550093021225),(1208,7932928714643804045465),(1209,1031441426414936227),(1210,855785096552456355),(1213,107598235323386772274356229),(1214,119860459274312),(1215,16711983305),(1216,7932955736791659724953),(1217,16912957493),(1218,107598567396306945705582628),(1219,5030493192607359946244923663122552),(1222,139103053717600),(1223,8338788606713825362083),(1224,1031423832416952468),(1226,49186790657690541945617043362045624329),(1229,959367887847833753),(1230,16711491737),(1231,108203325499060384929980486),(1232,11363649243207575085076),(1234,1693493110082838632),(1235,131403183644834),(1236,9187383881097264046233),(1237,139652272201852),(1238,7896062250293172306071),(1241,828749752879448200),(1242,959374484917485716),(1244,139102919499930),(1245,139650056855581),(1247,11437512780696078565398),(1248,32644797613767974040444964),(1249,11437949698034016698423),(1250,102816485245076),(1251,9150616484391481917560),(1252,139102449279060),(1253,1121495824360308884),(1255,8117346601489669456017),(1256,8117409653533988520083),(1258,120960977117331),(1259,102265050898485),(1261,17114292407),(1263,1693419988264558633),(1265,111225344855152483302449200),(1266,62870636635070971071570060),(1269,886458767811997358318883889193),(1270,1121495824964198548),(1271,121510733471942),(1276,6383294111765882896529),(1278,995415926924337330),(1279,139654957080789),(1280,111225344823623436009480237),(1282,140204444147837),(1283,1139532212296941592),(1286,17114316911),(1287,8043622687135627444370),(1288,109959283810345),(1289,102262970515509),(1291,7416419872882147139732),(1293,111225344855152482161369129),(1294,105015641899066),(1297,117657945710677),(1298,124258908332215),(1299,1135033010379825176),(1300,12752158772),(1301,9298280537558256238664),(1302,104466155479194),(1303,9335169524312118607992),(1305,1116978477548445755),(1306,1135009369000779805),(1307,124258908332195),(1308,815240603533221972),(1309,959355791340642368),(1311,1135006623913361532),(1314,702597279286370332),(1315,16912932917),(1317,9335083946572611223604),(1318,89464347758918368374235141),(1319,89464679944432381115793433),(1323,9335119980317432447020),(1324,6899902031618554380340),(1325,136901480063140),(1326,1144013822027309205),(1330,13577952118284865044528),(1331,64684320575458385446764693),(1332,107598382910851810972770345),(1333,13134568225872584024105),(1336,99517144965184),(1341,9150400304462475493524),(1343,99516809453715),(1346,94565583691817),(1348,819754096349077556),(1350,8412706207741372891336),(1351,990908476992716921),(1352,1139547059998621724),(1355,837768498012233768),(1358,12148170806),(1360,828761847171620929),(1361,13577600837514064396392),(1362,99516809379952),(1364,12080619579),(1365,9187293793158845071384),(1366,1031427131354554541),(1367,12148170810),(1368,89464348038150891925479432),(1369,16040444007),(1371,124259512262803),(1373,136351590015096),(1374,1121496924677243028),(1376,9297992278594801811496),(1377,1031425481885515820),(1378,76170185777458886856572993),(1380,107599010100150317097525289),(1381,842272647463247916),(1383,17047724245),(1384,959369537115160729),(1385,14499438109751106387972),(1386,4169428086949006385193),(1388,16911867933),(1389,1031423832416870548),(1390,9335038892430503157900),(1392,9335169524311380041848),(1394,212947450041573385342862540804),(1396,1121499123700572329),(1398,102266662002753),(1401,120960574709908),(1403,119860459159610),(1404,139103590523037),(1405,815244451554738204),(1406,16711590041),(1408,11843318662559813140528),(1409,111225344864159682825420845),(1410,107900798693555476030062617),(1412,111225344864155832655675433),(1413,1139532214243139642),(1415,11806353092076257017881),(1416,16980484301),(1417,16980410540),(1420,828761848245592211),(1421,120960709206212),(1422,828761849185280169),(1425,139102516117532),(1426,139102986543277),(1427,136901480063124),(1428,990909030103941189),(1429,139101979648157),(1431,1711436585126092892),(1432,940942028867007175288410570820),(1435,117653448949785),(1436,32644797613767974376046633),(1437,99517816127552),(1438,13134590746619634556964),(1439,13134644792563942072356),(1441,12282388544),(1446,7896035225396269170774),(1447,1144013822497169554),(1448,828761848245362753),(1449,119861063262405),(1451,815242252061605928),(1452,85770296098875),(1454,1026937827123331220),(1460,125908712857797),(1461,1135009371953569832),(1462,828762948696850591),(1464,14430027955),(1465,139650124816537),(1466,127244054745455832122859556),(1467,842274297670394025),(1470,114912388489360),(1471,17047437516),(1472,139652204797977),(1473,9187293798107452743828),(1476,1139541012483776576),(1477,100617462063273),(1479,124259243802771),(1480,107599010140684363212816420),(1481,16980336797),(1482,810740300292562984),(1484,100617462030484),(1485,121510330343571),(1486,121510330073116),(1487,959366238043398301),(1490,1121495824360177708),(1492,116560715481141),(1493,1017933924859789482),(1495,138552692867125),(1496,815244452360765552),(1497,74960190033175533908598904),(1498,74960190033175534646796408),(1499,9297974257601974780028),(1500,9150400307211321622648),(1501,138550546071592),(1503,8338770593964247711890),(1505,729669461565677620),(1507,824258247879131176),(1509,544750141209182828712700510236),(1515,130307430383661),(1516,85770296492097),(1517,1117018610058854465),(1518,89464975272481545563455496),(1519,74960153126162840892637228),(1520,1116958681775538200),(1522,102266662256668),(1523,6789217063576871780380),(1524,138550545227805),(1525,6789217052031327764520),(1529,9297983254902872915992),(1530,7859128216003466666008),(1531,102262970974273),(1533,61662227405367843709190168),(1535,6899897530218219479124),(1540,8449451058406706356308),(1541,959369537115160733),(1542,9335047913926362038324),(1543,963856087063429145),(1547,70126147105811485945036952),(1549,75264081839173659937538200),(1551,16980287584),(1552,9150409312211687325816),(1553,74960116246199239808581780),(1554,9298154421375527026716),(1556,14631403698),(1557,16980328626),(1559,126941380519149862096740397),(1561,16711753897)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2478455 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ca21bacc230e0d 0x189448480411752 0x99c40e82a0870f 0x1d9439482a7125e) (w 0xe1c38382b3058a 0xdd439442a78a76 0x4143b28ba90566 0x23629d82a7011a)) (q (w 0x1d9415b89c90fe5 0xa9c17887f4854f 0xe1e29d8c2286eb 0xbb4021814d023d) (w 0x90451c83870fea 0xa9e1ba82a70082 0xa9c39489c9175d 0x15c02781e0854f))) (q (q (w 0x1c1c16687f3055e 0x2be433a404f854e 0x73c0a185d70fd6 0xb343f983590fde) (w 0x23408d835b0e0e 0x14cc16f81130d2a 0x19d2046c1090e8e 0x42416687f309ae)) (q (w 0x13c04680df0156 0x1892046c0570482 0x23408dc7070082 0x13e120804f020a) (w 0x19d2046c2ed0ac9 0x17020e7c7f30a0a 0x146428f88cf0bf2 0x13945ba863d0aaa)))) (q (q (q (w 0x38451c89f8854f 0x187c35e8853020a 0x88c0298511059e 0x14e3f587ef0966) (w 0xd7c2ad81ed06c1 0x189402987f3039e 0x158427e8191030a 0x1b8c2b282ed05be)) (q (w 0x14e3f8878115d2 0x137420c8b01161d 0x1fcc0e7835f0ab6 0x159416f856109fa) (w 0x14c13082990d2a 0x1b8c3c082230482 0x12cc16787f115d2 0x1af43c08ae90dc6))) (q (q (w 0x904029826717fe 0x1fca1adc7ef0fe2 0xd6c3f588c7059e 0x14c1338bff0d7a) (w 0x1e02029c2410f02 0x1fcc35e835b859e 0x25821afc8c71812 0x175c11186e31596)) (q (w 0x73c2ad84190282 0xb7c0f3835b0fe6 0x14c1af87eb0a66 0x159417887470f02) (w 0x13c35e41cf8fde 0xbb41788781039e 0x156a027c0530aca 0x13c3fa40538832))))) (q (q (q (q (w 0x73e19b89ee809f 0x15821adc36309ed 0x13c1b5435f9566 0xad43c043638f02) (w 0x272435e804f0eca 0x11e2027c3630fe6 0xd8e22c865f0706 0xb6a1b5c3790879)) (q (w 0x145c3ad80130686 0x5c410e81c908d2 0x18642d888d509ce 0x14f42dc86330c56) (w 0x4c2ec42db895e 0x114c2348397072a 0x145c28881c90402 0x18ac30c85b111aa))) (q (q (w 0x16bc2dc82db0c66 0x5c429984af09ce 0x1af2009cad5043a 0x8fc12a43438596) (w 0xdd6205844c84ab 0x16b4137801103d1 0x173c2e985bb10be 0x2c3c03085230476)) (q (w 0x68c16f82ed10ba 0x90410781430952 0x19d45c983428287 0x8ee0a8805e83d3) (w 0x13c383850503d1 0xb343f941e98f02 0x1e04027870703d2 0xce406387b6809f)))) (q (q (q (w 0xce6027877e83d3 0x17a0aec29502b9 0x31c04f814701a2 0xd0e2ad882c81a3) (w 0x1e421c1c41916fd 0xe1e5b986a500c6 0x20b21c4c445104d 0x27fc375438b93fe)) (q (w 0xe1c3fa80b10d9a 0x1c5c166838a872b 0xe2e1c387f51256 0x27fc1cbc2b71059) (w 0x1fd41ca838b0eea 0xd0a1c5c791070e 0x4141734343856e 0x302c4958b4f075e))) (q (q (w 0x1fd42f486cd0162 0x1dd42ad882d070e 0xb9e3c8838b0686 0x11321a1c4d111dd) (w 0xbc2204387829e 0xe2e00f89be805f 0xe5646583a30c09 0x1a920bbc1771499)) (q (w 0xc6c0fa43bb87ee 0x155428f846312f6 0x1621efc31508aa 0x2fc09d81190bc2) (w 0x9145c740598182 0x10fe446861a887b 0x2ac2220c4e50d8d 0xe8c21f446d8442)))))) (q (q (q (q (q (w 0x11be22c8474887f 0x1ac20cbc1970d29 0xb24412402d805a 0x10a420c87d888eb) (w 0x67405d838a8943 0xc3a1c5c4990b2a 0x5343d34499875e 0x166417682f305ea)) (q (w 0x132c2b244a5813e 0x209c252800c894f 0x22543f780630d3e 0x1dbc20787110082) (w 0x1132207c4750562 0xe8400d44758742 0x103a25cc1530963 0x23dc02f440f858a))) (q (q (w 0xec07c44bf82a6 0xcbc21d84ac899b 0x92448644d186ca 0xecc0d780d089af) (w 0x346125828f12e2 0x135e01a84d70c45 0x217c27bc6290a79 0x2db40e886228a33)) (q (w 0x200c147829f09ae 0x1d9c159870889af 0x9240d5827f09ae 0x135e4018783051e) (w 0x1cac35f80fd0e11 0x3f615882b50566 0x1d9c26b87bf0c45 0x3f6401878301fa)))) (q (q (q (w 0x249c5e1814700bd 0x2bec2d0833316ee 0x23740f382c50596 0x23f20a3c28f019e) (w 0x3c4366828f019e 0x17c01a89230a16 0x33c22482ef16ee 0x33c49189bb051e)) (q (w 0x34445a40f1851e 0x2374078871b13ae 0x124a078c28f019e 0x51c07882e71246) (w 0x3c6067828f0382 0x51e0e0844b08d5 0x51c47980d10c4d 0x3c415882b50566))) (q (q (w 0x3c614780cf11ba 0xa9415d80d10c5d 0x3c414780cf11ba 0x1d64491879081a3) (w 0x33c147871d01a2 0x3460788a7101e2 0x3f2078c15301f1 0xa3c14f40d181a2)) (q (w 0x3f446e862681fb 0x6bc1af40fd851e 0x3f607e87390366 0x51e39c82fd1451) (w 0x9240e8827f0b41 0x3f439c80cb051e 0x9f43138147006a 0x3f607e80c71452))))) (q (q (q (q (w 0xacc0a3c3950e2d 0xa2c12a82ef0eea 0xa2c065823f0502 0xa2c11f88de82a7) (w 0x6bc3f68a5c835f 0x33c1ee88028503 0x33e455882b0502 0xa0611f828b04c1)) (q (w 0x84402f87bb01e1 0x33c14040f184fa 0x9f622c82e8819f 0xa06145823f1221) (w 0xa2c11f80cf1021 0xaee2468560819f 0x266a177c1d30939 0x13bc00442fd8516))) (q (q (w 0x6ac0de890c8667 0x92418f80070492 0x28ca003c82b051e 0x24343b88035130e) (w 0x18dc12580c70f7e 0x1c3c6882b051e 0x308413f40078dde 0x2544415828f0f66)) (q (w 0x1bbc389878d01fe 0x7344154007800e 0x1e00386a10f1a 0x17f207fc2170e2d) (w 0x1bd20dec41d075a 0x1a143898afd0fca 0xc7e216855a84ff 0x1b621cac87f1671)))) (q (q (q (w 0x1c4a224c55b0a0a 0x1124354444b8a86 0x1bd437d827f058e 0x1a14389844b0532) (w 0x183419d827a84ff 0x1c1c386897f0e02 0x1c4c13f80dd009a 0x13460f870684f7)) (q (w 0x1c02224c27f01ba 0xc4c32e8b91160a 0x2c40b483cd1382 0xb3c3548c0b084e) (w 0xa3437b82b70ee2 0x1c1c29f849f0a86 0x2a1438980dd009a 0x1bec13f80ff0d9e))) (q (q (w 0x112438a827b09ca 0x1c4422486fb0d1e 0x11260298a5684f7 0x9fc13d83fb0e01) (w 0x112e589871312fe 0x156c282841d0e09 0x2254354446b8e0e 0x1dc40a186f68927)) (q (w 0x150c34782b7051a 0x1c5437e87010cba 0x1c4c38b827b0896 0x9fc07f86cf0446) (w 0x1bec13d827f07f6 0x36c49040ff8e22 0xa5401b814d10b6 0x9ee30887048287))))))) (q (q (q (q (q (q (w 0x50c34280730541 0x14ec17a82ed0df6 0x4d403f831701fe 0x225438a836900e7) (w 0x2c42ee824104f6 0xebc1a982aa826b 0x1c5a13dc3c7079a 0x50c1504135826a)) (q (w 0xeac21282f505da 0xc5c1e3827b075e 0x1fc05884d30482 0xf241d580728287) (w 0x10cc38a854b0626 0x14ec26987170286 0x14bc058824102d2 0x1c22039c0ff026a))) (q (q (w 0x3fc5ae83ab07ce 0x1ce03987010162 0x6242f983af01c9 0x3c2039c0730162) (w 0x26044b880e582a6 0x1c5416786a881e3 0x50e22d8342826b 0x188213dc49907c1)) (q (w 0x12ac43e427f847a 0x540e243178a66 0xfcc07f400f801e 0xd0e05a8266802b) (w 0x28da1a9c88707a9 0x1cc605442588b6 0xad424940738dea 0x124e1f7831e8897)))) (q (q (q (w 0x23b422580ff0e0e 0x112e15b8715054a 0x135e0578295142d 0x2a8a285c99517b9) (w 0x13e428e452589fa 0x80a224c5590892 0xfbc224420385c6 0x1362224c46b01fe)) (q (w 0x12e4176446b89b6 0x3fe1f780fe89b3 0x1be209ac4490269 0x1ce09a844b00e6) (w 0x1c1402a842b0089 0x16cc2b482ab134e 0x13409a814f008e 0x1a3c12080ff00ea))) (q (q (w 0x1f9403987070e2e 0x136422586f90892 0x13407f87010e2e 0x1f940398707002a) (w 0x1bec224844b0df2 0x1e0038752802b 0x1161fd83f90d41 0x2722026c06d0899)) (q (w 0x2d431f4055912a 0x1b629383af075a 0x87a039c1490475 0x15142ad40ff8832) (w 0x526482855a826b 0x87e2aa854d07bd 0x5dc27e80590679 0x16ac49b8839005e))))) (q (q (q (q (w 0x68c29b85bd0c06 0x4ea02cc4510952 0x180449b423b8bc2 0xbcc2b184fd0a12) (w 0xbcc155433d8966 0x129c2b0873887bf 0x1126391865d0e72 0xa161f682850e51)) (q (w 0x424142842b0e4d 0x37c5e1811f0252 0xbb435580410086 0x2bb4167868f05e6) (w 0xa1639c85510892 0x1c72225c3930899 0x10643934285850a 0x136e282855b094f))) (q (q (w 0x141439381bd0659 0x6f6224833f09b6 0x1cda196c429094d 0x6f65148285037a) (w 0x1cdc2ad832d0e6d 0x129e0318686850b 0x150c14e8a050509 0x14ec38e821701ba)) (q (w 0x278a142c44907f6 0x18340de444989ca 0x6f614286870522 0x6cc01f42858e72) (w 0x54423a403f81a6 0x11d6176856881a7 0x120427e80d30ad6 0x114429e862910be)))) (q (q (q (w 0x109c040872f0946 0x1cd429788770662 0x2fa43554081850a 0x21dc39887230102) (w 0x1cac1ff872307fa 0x1cd41fb872907d6 0x20638e8739050a 0x2c6c43b83450885)) (q (w 0x1c8c04080d3931a 0xfdc1ff872b0e52 0xa1439a83fd07d6 0xc4c2058b308103) (w 0x16ba240c3c9078e 0xb3438e44db8c52 0x1f3421686ba89f3 0x10b42148c24885b))) (q (q (w 0xc8c246834e885b 0xd9421d432386f2 0x2bf4346432f865e 0x1ac4161878e869f) (w 0xadc15a8570891b 0x4e44fe80e7091a 0x162c22f81cf01b2 0xde421d84050a5a)) (q (w 0xcbc1d783c916ba 0xd8430e40d98772 0x9044e2814b03ba 0x7360e6868281cf) (w 0x10ec1bf838103f5 0xbe426881dd06c2 0x11240378616865f 0x12cc4e0865d0d22)))))) (q (q (q (q (q (w 0x1a2434f822309ca 0x1dc4073801480df 0x1bc15b816902e2 0x1a8c2058a270d36) (w 0x594341406f8a76 0x63400a406f80de 0x1dc43fc852c81cf 0x81c117823905be)) (q (w 0x118440080c104ea 0x68c2dd853b0a6e 0x864281851082cb 0xbc27284550232) (w 0x4660d184b302ee 0x63634b80630fcd 0x1a6a1c0c45d0621 0x12945dc440580c6))) (q (q (w 0x99c3b886c9002a 0x10ee15b82cf059a 0x112600580090619 0xebc1d6837f0c1d) (w 0xc6618c859f0a56 0x289a0c3c1870029 0x21c059445d80c6 0x118648188288167)) (q (w 0x45e2a481170539 0x1fba246c41b0859 0x3f438c44d187ba 0x1476297899e8a07) (w 0x24e130809304c5 0x12640e9867f0285 0x520a1c3ab075e 0xe8c00a452f918a)))) (q (q (q (w 0x14d616686a28747 0x5229cc5b9185d 0x13ac23c85498322 0x10a40cf454b89ba) (w 0x15820cfc55b0832 0x2cac5fd44898912 0x1a0403f89608abb 0x9ea03fc6a5033e)) (q (w 0x21140cf89610332 0x1a2c17882cb002a 0x1fc15a807f0d4a 0x1fc158868680ff) (w 0x157416386808333 0x1a2c17882c5002a 0x1a9403f86870332 0x139c50d407f8d1a))) (q (q (w 0x157610e8b028333 0x1a822b8c8c70029 0x1a1a2b9c07f0a86 0x1a34352828d08fe) (w 0x1fe03f86a10ae6 0x1a5a23fc2b50d15 0x21bc24383d113d6 0x277c31485bb10be)) (q (w 0x68c25585330d3e 0x15ce1218ada87a3 0xef61de801115c9 0x136a087c10b021d) (w 0x12ac49b857590be 0xcd22c7c8130b17 0x86409d85e107fe 0x19b406080bf077a))))) (q (q (q (q (w 0x21bc243802f08ae 0x2dc1838317126e 0x18cc2dd885f0b62 0x14cc2c789df0c52) (w 0x3061e881a30956 0x8ea2c8c85f13d5 0xef419a80bf0432 0x121c43784570042)) (q (w 0x217c05b8307062e 0x68c01785330b76 0x18cc2d883ff0956 0x2fe29989df0c52) (w 0x1f6211dc3f70fdd 0x22143d243bd869a 0xc940b683bc8b33 0x5bc00a823b0b32))) (q (q (w 0x7142ef81690ada 0x115c1ff80e3066a 0x121c00e80bb089e 0x2dc4378307062e) (w 0x18cc2dd885f0b62 0x68c25585330c52 0x14f41e880bf0182 0xfac1fe84ab0a66)) (q (w 0x2a14288401d87a2 0x142a05fc4dd09e2 0xcd41cc85e30b02 0x1ff2060cb090a2a) (w 0x16ec2c980c113d6 0x3742d786290c62 0xf8c0d184ab003a 0x3041ec87fc81c7)))) (q (q (q (w 0xcc4071885f0c2a 0x55425581a30442 0x37405d802105c6 0xcd42f182e5003a) (w 0x13da060c3f907c6 0x38e25585330b76 0x217c2d880c110dd 0x68c25586290c66)) (q (w 0x12ac299853d01c6 0x5b62bf813a8183 0x14cc0608519090d 0x120a060c1a30956) (w 0x38c060816f8aea 0x12ac0b740c18956 0x2bc2e2416f81c6 0xb9625584da8443))) (q (q (w 0x27ac1f180c10f05 0x30607182e510be 0x156a007c00f0095 0x13c39441d583aa) (w 0xcd6250855a85cb 0x3c4d043998182 0x181c43c857b0b62 0x3e0d1893702ea)) (q (w 0x1b1a1ccc3991049 0x3043e1835505aa 0xf9c339800f1026 0x1344255801d01ba) (w 0x2f62007c3990ffa 0xb3400a82090156 0x1ccc3c582b70ede 0x163c0078399003a)))))))) (q (q (q (q (q (q (q (w 0xd040b6850a801f 0x88c28a81c700ce 0x10020b6c02105c6 0xf743c08325069a) (w 0xaf438e819105c7 0x6d208eca85023a 0x145400884e900ce 0x18cc2d8811d0a22)) (q (w 0x14cc4ef86310b26 0xb8c54240678ef6 0x19c0e281c702d2 0x1e1c1f380c30ef6) (w 0xc1c2c580c10f06 0x8418b8457089e 0x38c437812d02da 0x164c314885f090e))) (q (q (w 0x277c31985b10c62 0x374007816f0a66 0x19e25581a3003a 0x5f200bc427002d) (w 0x16242ac411d844a 0x231c3c3416d9002 0x88c10e80150f1e 0x5f62c58067001e)) (q (w 0x12ac29985790545 0xa8e25585ae836b 0xd0428585ef06d9 0x164c243811d0a2a) (w 0xa8c314863110be 0x68c255853302fa 0x3c060801d01ba 0x1d0426940c1836a)))) (q (q (q (w 0x1e043bd8787057e 0x4ec0b583dd0e3a 0x21bc010812d0186 0x18a442f8307090e) (w 0x5bc071801d0a66 0x5410c8225038a 0x874111816d07ce 0x12ac0d180c1038e)) (q (w 0x19c2c5800f036a 0x3e25585330a7a 0x2e2200ec31908f1 0x862ac855b0832) (w 0x19e07c808301f5 0x38c2d785910c51 0x1e42007c00f0956 0x8e42dd896d05c2))) (q (q (w 0x25b416f85670c52 0x13f411c86290b76 0x283400740c1801e 0x38e04086868187) (w 0x2bc19280d70039 0x30429e401d8322 0x52060c4ab0a66 0x34436b4017802e)) (q (w 0xc2c1e440d78e7a 0x2c6c43a830a823b 0x4ee0ed8014825b 0x5ae0c7824104c9) (w 0x1ccc4658bb104d1 0x232c006416d881e 0x103c399416f91a6 0x5b43c5417d8f16))))) (q (q (q (q (w 0x646207878a82db 0x5b60b680ab02f9 0x5b60b6829502f9 0x1fbc058818b1549) (w 0x1ccc0b6869f00c6 0x520dac78b081e 0x1e2c3b781b50566 0x2ec42df89d0836b)) (q (w 0x2c421981b51816 0x18c3f7840f0e66 0x6d63c5816d0d3e 0x5415b892b0edd) (w 0x2c40da8825059a 0x103c03187330fde 0x5b60b6869f0f16 0x5ba0dac2b70edd))) (q (q (w 0x7543f7416f852a 0x520e2c78b00c6 0xb3c3c541d59226 0x714412816d0d8e) (w 0x7161c6801a82db 0x1a7c0c8816f0e65 0xfbc19a416d82da 0x3943c5416f8fde)) (q (w 0x8fc14581a712e2 0x73c1b5805a81cb 0x30c376405b866e 0xc8c22640c382da) (w 0x14241ce84bf0f76 0x3341d885690fb2 0x30c19b859507a6 0xadc26c876e8187)))) (q (q (q (w 0x1d4441380c3104a 0x1f0c1ee87fd01ca 0x1fbc0b783ef07e6 0x30e3c5823b0d3e) (w 0x1e2c0318afd0d3d 0x39606188230fde 0x520b7c18b0029 0x61400a418b8456)) (q (w 0x6462788014830b 0x520d3c1fd0029 0x13d400a41cf83ee 0x7de279801483b7) (w 0x78a0fdc1fb0029 0x79c0f041e383ce 0x1260f3804883c3 0x520eec1dd0029))) (q (q (w 0x7cc00a41ed83da 0x7f60f384fa83e7 0x520f5c1eb0029 0x10c00a41ef83de) (w 0x86648480148087 0x52112c9cf0029 0x79c47640c5818a 0x8ee0f38a848457)) (q (w 0x52151cb1d0029 0x211400a42e392e6 0xc5e5cf8014860f 0x52191c9910029) (w 0x10400a42098412 0xc9623d80148083 0x1a3a1a0c1e70fc9 0x2e2c00a435583ce)))))) (q (q (q (q (q (w 0xdb65da801486d7 0x521c6cb2b0029 0x89c00a4399955a 0xe765dc8014844f) (w 0x521dec5770029 0x2b8400a43d1899e 0x1006611801487cf 0x17520efc1e703bd)) (q (w 0x58400a440f83ce 0x7460e8801482c3 0x520f3c1e710b5 0x1c3c00a44578f62) (w 0xe001801488f7 0x52241c7890029 0x187400a42298452 0x11c62388014890f))) (q (q (w 0x5215fc2bf0029 0x10fc00a44a18d8a 0x133e5928014887f 0x52252c4a50029) (w 0xcbc00a44d19256 0x860108014865f 0xf1a00ac01d0029 0x10d200ec4270162)) (q (w 0x109c0588317075e 0x614185401d803a 0x13660ee8a0e89a7 0x128226dc2b716b1) (w 0xcec5b8406980d2 0x20b2250c60d0646 0x7436682cf183e 0x150c3c8829902f2)))) (q (q (q (w 0x1016202878689d3 0x2992278c2cf0d01 0x1a444c285fb0c32 0x139411189c10cba) (w 0x101429f849f01ca 0xee427481690a92 0x1a2414b86830d1a 0x150c14c86a3051a)) (q (w 0x271402384f089e7 0x1a3429d82b70ee2 0xa6435185430532 0x2dc2278c4f30a86) (w 0x19742e342bb8576 0x19dc3b844f380c6 0x5dc08c821304de 0x185405b88d5005e))) (q (q (w 0x180c42f857b0b62 0x14dc29d81310c0e 0x352017c4a90346 0xcec1e983d90112) (w 0xa64146897f0942 0x9d2044c4e90a86 0x16c446a86150232 0x180c42f822f0af6)) (q (w 0x1014098802f0c0e 0x1e2c14c84e90112 0x13cc0d185370eee 0x18c36b828d0e7a) (w 0x162017c543052e 0xbc59b405991aa 0xbe27880630f1e 0x121c3b8854f0305))))) (q (q (q (q (w 0x2de29d83a7075a 0xf1420b84231851 0x96c054862f016e 0x118c0b48313136a) (w 0x14fc24f828d167e 0x13942a182970dae 0x4c205bc4510f16 0x13a405b85f710be)) (q (w 0xa3439e82970dae 0xfa43c140b78a86 0x1e1c4bf80890ef6 0x1dc2044c34f016e) (w 0xfa41a740b78586 0x356044865d0ef6 0xeac24582bb0a59 0x22406a878310ee))) (q (q (w 0xbc027853f0f1e 0x74184408989d2 0x356017804f0112 0x52c08cc49916b9) (w 0x183406a824108e2 0x356017804f0cba 0x90410782f306bd 0x7418480d509d2)) (q (w 0x356044802f009e 0x46612f81850231 0x11c408c814b1389 0xf4412085430cba) (w 0xbfc0b285a88233 0xd1c0b48877104a 0x205c1e4826716ba 0x121c1e8814b0932)))) (q (q (q (w 0x73429f82410232 0x4bc29d82970112 0x1d54274802f009e 0xa6406a86a3051a) (w 0x1b2c29d881b0a86 0x354017804f003a 0x18c027401d8112 0x7460f819f0042)) (q (w 0x1f1a00ec5430532 0x2bf4351865d07f6 0x1074614402f803a 0xbc044c55b0a0a) (w 0xbe29d87710482 0x35601782b51739 0x2c406a83e50a19 0xad409a86a30d96))) (q (q (w 0xee400e8afd005e 0x3561fd86b6805f 0x11c208cc0af1705 0x9ec5fb812f8486) (w 0x18ea098c02f0a76 0xb3c01741658046 0xf6c5cd80d482ef 0xadc3b88241025e)) (q (w 0x2bf403781770cba 0x154400e81310a76 0x257c0eb402f805e 0x2af4054838102ca) (w 0x1be146823f0232 0x1264174848910c5 0xbe017806f030a 0xf4c19d835309bd))))))) (q (q (q (q (q (q (w 0x303c340406f8a4e 0xa4401740d58d6e 0x4660048164805f 0x1262097c2190931) (w 0x61424c4131890e 0x60e0178ace82ef 0x14ac1d6813117ed 0xbc29d8183105a)) (q (w 0xbc0c1839683af 0xe8c4468022841f 0xbc57e86a5051a 0x2a45cd80d88427) (w 0x15240c2802307c2 0x2bf4352801d0306 0x8be10981d7005e 0x8bc17c84870c09))) (q (q (w 0xbc29d820f0ee2 0x8be1208bf6841f 0x107c0a5832301b1 0x84c117820f07c2) (w 0x60c4168afd03ae 0x36629d801d005e 0x20b406c83170ff5 0x1e44017c02f0306)) (q (w 0x52e017893281b3 0x2abc32082c30c35 0x60e05880a90486 0xeac385806f12bd) (w 0xfec3bd83e50f06 0x60c1a7825d14b6 0x156c57e802f003a 0x60e09783ca80df)))) (q (q (q (w 0xbc00e8371069d 0x2e42037c06f1252 0x2243c7865d00b2 0x1e1c122833f0966) (w 0x5a42a4830b16ba 0xd3c3c583bf0626 0xbc06c86570eee 0x22659d826680b3)) (q (w 0xbc36b873d00b2 0x2c9c5d2821900de 0x16409783c880b3 0xcbc05b878e80b3) (w 0x2c412e814b0d62 0x7429d806f00b2 0xfc43c0402f805e 0x16600e834f005e))) (q (q (w 0x51a037c3f1069d 0x2de01781790532 0x13f406ccb010605 0x1a042b088930282) (w 0x137411184b3140e 0x1a8c2ad85590d3e 0x2dc031801d15fa 0xfb432e8690816f)) (q (w 0x88c27289c100c6 0xadc3b889c502d2 0x39400e80b70a76 0xa64550414b805e) (w 0x2faa05bc0b70296 0x2e9434182991196 0x2de02c8063016e 0x52e0318b270d11))))) (q (q (q (q (w 0x2c9c10c88cb0c69 0x16405b814b0532 0x1ba205bc02f009e 0x13a0a5c54902de) (w 0x15c402c802f08ba 0x75e20287ea80b3 0x16605b802f00b2 0x83e02c82991585)) (q (w 0x83c10c88cb0c11 0x16605b80590532 0x28430d818516a1 0x18c02c86810532) (w 0x11c167802f009e 0x2de017804f00b2 0x1a0c11184b301b1 0x13f410a8ab30b0a))) (q (q (w 0x1a6c2b285611126 0x15640a0857109ba 0x11c0bc86810d46 0xbc027806300b2) (w 0x10e206cc0b7003a 0xe8c282855b06ca 0x28414c802f003a 0x172c37f420f80b2)) (q (w 0xa64050820f0fc2 0x16402380b701b2 0x11e29d802f009e 0x1bc023802f01c9) (w 0x76017804f003a 0xbe00e83ef0c6d 0x18dc05783ef0c49 0x64423c4047803a)))) (q (q (q (w 0x1892037c54900b3 0xc2c02383c9005e 0x3fc2ad402f861e 0x2de0058118808f) (w 0x113206cc16d0dd9 0x18c3f940e581de 0x106421640ef8d46 0x91405483228233)) (q (w 0x5dc12f83c8841f 0x25044e8863682ef 0x1eb414242138082 0x1ac410b86cc845f) (w 0x14ec2a1829b0d02 0x1d8c4b48554842f 0x210446a863904ae 0x85c129829c84b7))) (q (q (w 0x25fc0ff80d484bb 0x1a9c3638ad50d86 0x1af400e86ad042e 0x9740de86b100c6) (w 0x183406ac6cd0d02 0xfd432e86b6837b 0xa720ffc0d50d02 0xb34365425d842e)) (q (w 0x18645008c1f04df 0x5c43588a4f0b5a 0x1adc12e801d043a 0x1a040ff86bd0cba) (w 0x1b1c0de86c301aa 0x2f9206ac2170d4e 0x1b3406a828d13b6 0x154408c855a81ab)))))) (q (q (q (q (q (w 0x7fe10a84be837b 0x6f412ec2c90d95 0x3543588299050a 0x35414c822e84eb) (w 0xa141628570845f 0x354358822f0532 0xa4c1ca86ac84f7 0x1b1c35386b10446)) (q (w 0x9ec3618217045e 0x35606a8299050a 0x1adc1f68b230d79 0x8bc2a880d50cba) (w 0x1aea06ac54304ea 0x1b242ad85050cb6 0x17240cd421781aa 0x954087419b85b2))) (q (q (w 0xa2c51685c3060e 0x3c2087c2f10d56 0x1b32078c23f0516 0xf02117c2df0ad2) (w 0x13f411742558516 0x3e06a86c9001e 0x254c09583ef0289 0x167410380630606)) (q (w 0x440e3896d15a6 0x3c52281a30956 0x18a42dd86b30c8a 0x236431985b110a6) (w 0x35436486b10d4e 0x232c1d1861a801f 0x1ac41158be50516 0x443fb86cc8023)))) (q (q (q (w 0x1ab435880630d02 0x234366400f801e 0x4402b835e8023 0x2c645f340118d9a) (w 0x8ac5f2816f052a 0x18c340800f0022 0x154408c400f8d62 0x2b242768b2e8023)) (q (w 0x186a02bc63911aa 0x85c12e41199632 0xb3435841458d62 0x1b2a0e3c2170d96) (w 0x81e3588217056e 0x3e4033805b01b5 0x12fc17a8037089a 0xe4c03a856908ea))) (q (q (w 0x88c288851709fa 0x3c31885930772 0xfcc35b84af0482 0x1aac10b86cb09ca) (w 0x35436486c7028a 0x46201bc0630d02 0xdc353816f08f6 0x236400783990d86)) (q (w 0x43c35580d50d92 0x18c34082070d5e 0xde0a281c70d62 0xfcc1cd806108e9) (w 0x87c2b784130bda 0x115431c86b30c8a 0x145c31588d504ee 0x164c272851109fa))))) (q (q (q (q (w 0x1b2411184bb0c62 0x1b1c10b86cb01aa 0x9cc095815480b7 0x11d411780610606) (w 0x214c31485bb0c8a 0x1b2429988d90c66 0x11ac283861301aa 0x16c11e83a90406)) (q (w 0x1b2c272851109fa 0x164c31485bb042e 0x14cc00788d90c62 0x81c357810f0d5a) (w 0x35436484bb038e 0xdc14a86a70446 0x18c34081450d56 0xde36686b10d8e))) (q (q (w 0x186c0ee8bab09b1 0x3c22c82090142 0x3e0a286ab0482 0x3c36183ef006d) (w 0x18c34082070d5e 0x71c06a86c90d62 0xe040af8bbe801f 0x223413086810046)) (q (w 0x3c35e82411336 0x8c5fa403792ae 0x1ac202dc0af0152 0x3c35e843f006e) (w 0x3c32586bc806f 0x1d635784db00cf 0xa841c081dd0d69 0x97c05780a900b6)))) (q (q (q (w 0xdbc49240db8482 0x145c22a8b91054e 0x1b0c07cc4bb09ca 0x72403e80670412) (w 0x271410c81690c36 0x12ec111807501b6 0x3c35e86450382 0x18ac46a86330b62)) (q (w 0xdc46c86310b26 0x1ac406a86c90d8e 0x134423d805a80eb 0x190c1ff86b681b7) (w 0x9cc35f80bb0756 0x1abc17082390ba2 0x1a04356853301b6 0x1d435382950512))) (q (q (w 0x18a42dd800f0d7a 0x354364803711b2 0xb3403340378d62 0x1aaa01bc6b1006e) (w 0x2c8c3d640678f5a 0x1aac00786bd0592 0xde358803700eb 0x1eb206dc00f0291)) (q (w 0xb14358410f8ae2 0x9bc00783588233 0xff4340412b8d62 0x62430d847d028b) (w 0x1b2408c86ab0256 0x64c133803701aa 0x52608c86ab047e 0x1af40a2c0af0289))))))))) (q (q (q (q (q (q (q (q (w 0x4ac08c86ab001e 0x5220aac0d50d92 0x4ac00786bd028a 0x35436481190d56) (w 0x1b241fe812a828b 0x13240e1414981aa 0x86c0ac81a30d5e 0x18a42dd80370956)) (q (w 0x1aac46c86330b62 0x35436486b10232 0x5160aa81450d5a 0x1a9c14a816b12ad) (w 0x5540a48681028a 0x46635881190d56 0x1af410c820f0c35 0x14ba0a2c119001e))) (q (q (w 0x3c35e86cb173a 0x1ac40a286ab0592 0x46408741458232 0x8fc001852c821f) (w 0xebc1de41498a92 0x1aac15886af144a 0x52600786bd0292 0x1eb20aac2c91739)) (q (w 0x16c35581550abe 0x3c35e814908b6 0x5260a281190d62 0xc0aac2431131) (w 0x230400786bd00b6 0xdc06086a701ce 0x52435681450232 0xe06a86c90d62)))) (q (q (q (w 0xe640ea87c11285 0x43c35580af00b6 0x3540a480030d5e 0x464358800f0d7a) (w 0x10943574003828a 0x514358805b056e 0x1af40fb86bb075a 0xc0c886cb001e)) (q (w 0xc0c880670232 0x1d435840038232 0x1ac456881f880cf 0x1d6033800f0d7a) (w 0xbb40e080610139 0xc1c35682a105be 0x56c0ee86cd0ef2 0x1d44e2868100b6))) (q (q (w 0x45415b81690d5e 0x1b0c01b86b30c8a 0x36c36582530006 0x10fc06a86c90d62) (w 0x1104033800f0d7a 0x36c36580030d86 0x19e1d6813080c3 0xcea03ac4e70d8d)) (q (w 0x1b2204ec87701a6 0x1b0a060c0d511b2 0x1d6030800300ea 0x1afa069c12b00c1) (w 0x35436480d307c6 0xc4c00786bd1636 0x30431588d508c6 0x1b0c01b84510946))))) (q (q (q (q (w 0x2e7406a86c90006 0x1af43588061059a 0x2d2001c075001e 0x169c0d4400f875e) (w 0xe3c100845308aa 0x18cc31585b111aa 0x144417584e702e2 0x8742dc81150c32)) (q (w 0xde0b884b509ce 0x1e4441582cb0039 0xc16689aa80c3 0x743c8817900c2) (w 0x1a92030c0dd1056 0x186415806115fa 0x1d634e8acf1059 0x5a403e80f90391))) (q (q (w 0x1dd418b8c0b02ca 0x164c16782b70006 0x18ac31885b111aa 0x2b3c41682eb0c66) (w 0x88c1dc84b50cfa 0x1d441382e70de6 0x4c01b407580c2 0x1841dc882700ea)) (q (w 0xe4201bc2e70de6 0x11a43ad8507063a 0x5c403184e70a72 0x68441384b508a6) (w 0x164c0e1896b0392 0x18ac31885b111aa 0xcfc25a89a50c66 0x1a94067875700c2)))) (q (q (q (w 0x5c401b87f500c6 0x206417386f30436 0x1d5c1c4806080eb 0x30603186a5019e) (w 0xe0c069c429099d 0x42c0f682ae81ab 0x36e1208219138a 0x145c5bf839301ca)) (q (w 0x34c06a855f09ba 0x1dd43188593096a 0x88c15a882d028e 0x18441380c1059e) (w 0x18c35282e70de6 0x1d440c80370fea 0x206401b87f507de 0xfbc1c340d580c2))) (q (q (w 0x3e61c980630d4a 0x102c10f807d0c09 0x145c3ba804101f2 0x216441684e5056e) (w 0x209c11180d50006 0x18c446a86390b26 0x1fd403a80c10c56 0x12d43da867d006e)) (q (w 0x18417386f31032 0x1fd41dd8060806f 0x1f656787f480eb 0x1f2201bc0370f21) (w 0x306030803707e6 0x100415083a300b5 0x3043fa869d01ab 0x9ac15b87750482)))))) (q (q (q (q (q (w 0x20b43c882cd0a76 0x1ea2060c06105ce 0x1d5a07cc061006e 0x3e435280cf0182) (w 0xdc3e483f300fa 0xb2c2b8403780c2 0xdc2ad86db0006 0x884352407d8f22)) (q (w 0xff43fa87c91006 0x1841f783f907c6 0x2c45c040c1806e 0x33e03086a50006) (w 0x12641ff882f0f91 0x33c2b98075084e 0x1a9400180c1006e 0xb34104406180c2))) (q (q (w 0x20b401b82b70eea 0xc03080ab00fa 0x17a441640378f22 0x14ba01bc03700fa) (w 0xd432440618866 0xd625f80fb01ea 0x1e6203ac4270005 0x1f63e281b30286)) (q (w 0xb4402ac0550005 0x33e02080028183 0xde01b88690e71 0x1eb207ac0ad0005) (w 0xa00bc983002e 0xb440de40f9829e 0x1b5c0e6803681f7 0x46657e810f8a76)))) (q (q (q (w 0x1b82095c37717ad 0xff434141318832 0x1a20a1c1190dde 0x2c400140699736) (w 0xc4c0b4817e8163 0x1b5a0a2c18304ce 0xfb43bd4147805a 0x56600f8a888293)) (q (w 0x1cda0afc1470f19 0x23401b416b89f2 0x5e62b18036811b 0x1e2a0bfc565006d) (w 0x12320c9c21b0476 0x82c3c741a18226 0xe7c1e441a38e3a 0xc2c29581a98c4a))) (q (q (w 0x70e1f7824d049e 0x5a40ba80590c11 0x1c424e40598616 0xcf432e81bb0b9a) (w 0x1642b88609072a 0x88c0e0830d0c6a 0x13741628037001a 0xa432086250ab2)) (q (w 0x189c12385290226 0x93c0e186370482 0xc2c0d4400d849a 0x189c164800c8053) (w 0x36126824f0482 0x342fa89a90af9 0x70c31b80290c5e 0x934185830d0a56))))) (q (q (q (q (w 0xc7c320400d849e 0x904313862f0592 0x36126824f001a 0x1cd2014c2d30e39) (w 0x10a44aa4059850a 0x6343c140718832 0x1b5c03186e28353 0x1c41ee87dc8377)) (q (w 0x12b2038c41906ae 0x6b40b341c3931a 0x53e0a78212838f 0x257a0e6c0ef0f1d) (w 0x2ce11b89290166 0x38a0fcc1b9092d 0xdcc22142018592 0xeac1fe8423078a))) (q (q (w 0x81e06e87a50b0e 0x38a105c893006d 0xfdc13680610182 0x1862c380dd0f4a) (w 0x37422d809d0165 0x20c1ea409d931a 0xeac494809d000a 0x81c4c68a8d00c2)) (q (w 0xff42c380dd0f4a 0xcec11b8200800b 0x1e942c388770ef6 0x1600287c701ba) (w 0x81c002841712f9 0xda002c3fd0b0e 0x13bc0e140618a12 0x107c001408391b6)))) (q (q (q (w 0x2ce1678002813b 0x5f20d0c1a10005 0xeb417440c38186 0x70e210800282fb) (w 0x8063c584bd0ef5 0x81e22d818911dd 0x1f7210bc94b0c6d 0x85a10ec41b0856)) (q (w 0x2eca10bcabb138e 0xdfc21b421f91a2 0x4a609480028443 0x8ae129823f17bd) (w 0xdb2117c2f1006d 0x263c0df42379576 0x116c0ee8307042e 0x9044e285130142))) (q (q (w 0x152411b82950456 0x85e15a8002837f 0x6fc3b882398156 0xadc41441bf8f1a) (w 0x6fc55d83228477 0x37c53f8856837f 0xc02e82050156 0xa9415a81fb034e)) (q (w 0xd8c11b878d052a 0x1760df83b90a92 0x27140fd81dd0a25 0x1743b842058a92) (w 0xee40df8363040a 0x774157405d8a92 0x271409f8513040b 0x20a415b87710482))))))) (q (q (q (q (q (q (w 0x116402e8191012e 0x1762a4878d037e 0x8ea04bc1e5034d 0x69e3c687710ab2) (w 0x7540fd806b05d9 0x2ca035c1dd060e 0x27120dfc2a9023e 0xdc0d3806b0a26)) (q (w 0x96421d803680d7 0x20a411b878d04be 0x1e32035c06b0ab2 0x88410941a78476) (w 0xd6c111833d01be 0x1d4c16780031046 0x20543c688af0456 0x1ac26e83b900ba))) (q (q (w 0xdc0d387711052 0x8740a7405d846e 0x69c3b8878d0166 0x156a02ec05d1052) (w 0x144c059c1dd06c2 0x17403583e701b6 0x940a0800281b7 0x9610c86590156)) (q (w 0x9431b8107042d 0x88c03583e7080e 0x1d4c06d8771115e 0x8dc3c688230456) (w 0x47c10b402580ba 0xed40f9809101da 0xf9c289863704ce 0x1e3406d877100d6)))) (q (q (q (w 0x96012805d046e 0x1dc401282390431 0x14c55d878d01b6 0x96035805d07ce) (w 0x14e1d68417078d 0x1fc412080af0875 0x11843c68037004a 0x166a02ec0250fe2)) (q (w 0x1743b8823b004a 0x4bc1e340258f1a 0x1ae44a87ea80bb 0x1aa048c2cd102d) (w 0x24416580030926 0x246159876a80d7 0x19d206dc2c905c9 0xe340a8804315ba))) (q (q (w 0x5fc17682c70006 0xdc19c83fd05ca 0xa1206dc0db0fe6 0x36c3f8801d06ba) (w 0x37e2b0803681b7 0xf7a027c04f09c5 0x129408d40ed8276 0xc34a80370672)) (q (w 0xb92027c0db009e 0x812027c04f058a 0xfbc02740db827e 0xab417680368237) (w 0x2cf400c80008277 0x12bc0ad847b08a2 0xb1402c40018382 0xb3c00680028033))))) (q (q (q (q (w 0x29c320414195da 0x19041278068829f 0x10416480ef029e 0xb1416380031306) (w 0xdc252864080d3 0x260c03480030082 0x1a616482c5058e 0x17c076c0ed006d)) (q (w 0x4ea0adc101029f 0x56c1638003001a 0xb1c001800d058a 0x113c22881948277) (w 0x17c3b18463152e 0xeb44b281030626 0x220c1c684dd15ee 0xc7c08d892d015a))) (q (q (w 0x12bc29e862b11aa 0x7c297876f0ed6 0x94c16287711616 0xac416380030276) (w 0x111a00fc03700d2 0x2c2c11280ad0236 0xf6a056c14d0ee2 0x2b4252800d0082)) (q (w 0xb1c0018069003e 0x3601b82c50562 0x18c0cf811b0d41 0x2e4c05b401f809e) (w 0xc006855903b6 0x3603482c5058e 0x5e2020c42f099d 0x1cc001406989fa)))) (q (q (q (w 0x1f141e781d280e7 0x141403840ad81a2 0x1e0a038c55b183e 0xf4177410387d6) (w 0x13c3c0413b88b2 0x161ff800482b7 0xe72012c01d0049 0xa5c0874195803a)) (q (w 0x19e1208066821f 0xd0a0d3c24d090d 0x12cc2ae41d38a56 0x666259819883ab) (w 0x1eb201ac28f0069 0x2b401f41e58602 0x8161268470807f 0x100200bc341002d))) (q (q (w 0x7406a4213803a 0x12e0ba804a81ab 0xda10bc17504b5 0xbd401b421d85ee) (w 0xde17980368443 0xa082c1050005 0x4040014107820e 0x42608480028203)) (q (w 0xa112c4310005 0x29400140ab8156 0x29e0538002814b 0xa04fc09f0005) (w 0x10c001414d829a 0x8ae20d80028087 0xa11bc42b0005 0x48c001415182a2)))))) (q (q (q (q (q (w 0x49e09380028247 0xa090c1210005 0x47c0014125824a 0x436089810c8007) (w 0x55a08fc1130871 0x27c31741138226 0x8e60bd877a82af 0x210a11dc337166d)) (q (w 0x5fa12cc263048a 0x2cea12dc0df0996 0x18ba12ec2670ae6 0xa5c12c426d814a) (w 0x7430681e684b3 0x12520f3c25904b6 0x235411d8a69089e 0x12cc27386d70b56))) (q (q (w 0x96c11d426f8dae 0x64c273817b0ef6 0x9ce3c5834f003a 0x13f453488d703a9) (w 0x9cc24a849b089e 0x9bc1c7819d0966 0x139c0bd877b098e 0x7412d81690326)) (q (w 0x1e1c36b878b069e 0x79c12c8b270a02 0x674121862e833b 0x8ec335419d83ce) (w 0x139c0bd877b098e 0x96c3c5878703be 0x7436b8193069e 0x99c294824304ba)))) (q (q (q (w 0x676593819d1396 0x2e41bd865d0651 0x96c1dc84c108de 0x139c0bd81628173) (w 0x64c05c878703be 0x96c00e878b0dae 0x2e612d8585069e 0x1b5c26381930471)) (q (w 0x1e2c27385850a82 0x5a41a7825b003a 0x5ee0ce80b904be 0x97c0bd83510f0d) (w 0x2e60ce825b0172 0x5ee2e3899d0d19 0x41408481a70c5d 0xe84021807a833b))) (q (q (w 0x843c740398072 0x5ee619817a83cf 0xa7438e8551148d 0x8e606e80b902f6) (w 0x8cc11881a50eb1 0x151a0d2c0b90e3a 0x95c2db885514d6 0x2640ba8239034a)) (q (w 0x5ec36b83f50ef6 0x4204cc0b90e3a 0x156c1f8802105a2 0x2e438e80990f1e) (w 0x69643f878e8133 0x26604c878b09ca 0x2e438e80fb0041 0x8dc11586628043))))) (q (q (q (q (w 0x1e3c16a80f903ca 0x1a3401080b90e3a 0x26c02540218132 0x1c7432b873d0462) (w 0x860a480208097 0x9ac088409b8cba 0x16ec43c85b10096 0x12cc05c85f70bfe)) (q (w 0xcfc0bd86d70f16 0x26c04c868d0042 0x29ac4ac81a48043 0x1c743c5809b0042) (w 0x860bd86d70172 0x12e296808f0559 0x84047c60d0f0d 0x266138802184b6))) (q (q (w 0x5e204dc48f01bd 0x27433140b9845e 0x2c433c40fb844a 0x15c16b84690816) (w 0x5c4088c5ab11aa 0x840ad808f11ca 0x2643c7878b09d6 0x722047c01d0326)) (q (w 0xf43c381df0222 0x840ad808f0ef6 0x2643c7878b09d6 0x23e00e81930382) (w 0xd3c047803102c5 0x1e1c08b8c1a8063 0x127c10084b310c6 0x840ad878b0062)))) (q (q (q (w 0x1e0a018c1c115fa 0x840ad83e910ee 0x25fc19d877b069e 0x2b5439e408f8062) (w 0xc404787871156 0x150a018c01d0f16 0xc457e808f821e 0x12640538b5c8063)) (q (w 0x29e010815b0c5e 0x7740d38109055d 0x3d403a83cc8213 0x45e04e88be8223) (w 0x284a0a4c25b0c19 0x2bcc043862f049a 0xc438e802102b6 0x29a043c0990f1e))) (q (q (w 0x2b644c183410212 0x21c018871d0132 0x2b6404e40878292 0x56c04383790cc6) (w 0xc438e80990042 0x21c12d865c810f 0xd041028498810f 0x3ec1e240a79306)) (q (w 0x96c010815b014e 0xc438e8ad9010e 0x3d449440218132 0x1e3c16a802c8063) (w 0x1e0a043c0210f1a 0xcdc60b40998b46 0xfac261815b0f06 0x843c6800507ee)))))))) (q (q (q (q (q (q (q (w 0x10c09240a78d1a 0x841f9878c81f7 0x32c07481d08293 0x1c7415c8a1c8197) (w 0x28ec1478975015e 0x3a4065828281d3 0xa3c51d8b430356 0x3a605b86628197)) (q (w 0x2c004830f0239 0x1f1a0b1c417015e 0xfcc348417b87e6 0x1ac3c341938b0e) (w 0x13e031804e80d7 0x16a0d2c3c30651 0x74656281ab91a6 0x16a100c37d0251))) (q (q (w 0x1d402e4205860e 0x1d449442318162 0x60413342338162 0x81426841818486) (w 0x8061008110840b 0x1e3a11cc3fd0d45 0xecc187423b801a 0x1cda12bc33707a6)) (q (w 0x7f42374259801a 0x93c126862684bb 0x97e0068080849b 0x592137c84d02fd) (w 0x97c06e8243048a 0x9d615b873a84e7 0x9a213dc245147d 0x2edc16582838156)))) (q (q (q (w 0x14cc0688754851f 0xf7440042918a62 0xa5e021805e8527 0x4f2080c1010559) (w 0xa662ad85050386 0x75a083c107024d 0x205a093c0ab0162 0x156440b42998532)) (q (w 0x4f408582ae8537 0x271414d81db03da 0xa6415a876b0482 0x4f20f6c8170432) (w 0x4f640b80410ce2 0xad43b580b3034d 0x4f40eb80a10c12 0x2ce40b829903da))) (q (q (w 0x90405982cf0211 0xb7c07081be8213 0x41415682af03d6 0x277c31982cf10a6) (w 0x2844e2814b0446 0x90405981090c12 0x38600e88150a66 0x75a080c2210201)) (q (w 0x170c30440e181c2 0x3843a6822f060e 0xadc3b540e183ae 0x38640980b301c2) (w 0x45c1e48b5316b9 0x384093812f0213 0x242059c0b3059e 0x27b2048c0b30482))))) (q (q (q (q (w 0x1eea048c091024e 0xa2c14f82550372 0x205403580b281c3 0xb34059406b8122) (w 0x24409a88168123 0x2cc165806b03ae 0x904076406b8f0e 0x1ac006872e8123)) (q (w 0x3941e6406b8f0e 0x236c5eb837b06ee 0x3d410040b3931a 0xd1422640e580ea) (w 0x4be03084be824f 0x8209ec22100bd 0x343c6414b801a 0x1e320a5c14b0373))) (q (q (w 0x1640128afd059a 0x102c0f2414b8296 0x1e2c0ba8551054e 0x1b5c0a580f900d6) (w 0x15342a7819a837f 0x2cc42aa83150636 0x18ba0cdc63911aa 0x6bc13480c7030a)) (q (w 0x84402f41858516 0x13f40bc849b026e 0xe4c1a583490a1e 0x1dec42880f3089a) (w 0x32410c862e826f 0x3263bd8185026e 0x162c13f84ff03e9 0x48c02180c908a2)))) (q (q (q (w 0x103420985530252 0x195c07c819b0816 0x164c31485330eee 0x235422a82770c62) (w 0x61439e85af0c56 0x12d4272871d0156 0x8c40ad806b0292 0x52c0df878b0e3a)) (q (w 0x112c0cc40c98dae 0xa9c5ba840b0c32 0x77c03580f90f16 0x3260a586d70192) (w 0x40407682970251 0x6161f98722826f 0x40402f4199801a 0xfcc3af819b8122))) (q (q (w 0x4a415b8043155e 0x1d7a0dfc2a70816 0x5a41f982b7138a 0x1ac0cc80ab037e) (w 0x186422585168333 0x12d41538b750816 0x1c9a0dfc4e50446 0x340ebc22b046e)) (q (w 0x41431341eb8192 0x48c2b581ed819e 0x342a880f903d6 0x33c2b541eb8192) (w 0x15440f5809f0c4e 0x5e20fac0c9001a 0x102c2aa85210bb6 0x3cc02180bb0252)))))) (q (q (q (q (q (w 0x24408087bb00be 0x2ee05580f90482 0xe6c283875b08d9 0x80c0ec85eb0c16) (w 0x155418d85210a9a 0x14441828b31062a 0xdd411184e50a2e 0x18e42c985170726)) (q (w 0x18c42dd85b111aa 0x14cc31486330c56 0x139411184b5088a 0x1d120bcc0f9067e) (w 0x9a4145822b046e 0x66c13a41d98156 0x7640948043153a 0x5a4134828b02f2))) (q (q (w 0x6640fa80ab037e 0xee406480f90186 0x1b720bcc14b00d6 0x6660bc814b07e6) (w 0x10c28f886d0251 0x235431c819b08ca 0x11145b5862b0482 0x2d5a0dfc4af0aa2)) (q (w 0xa2c0a9826901c2 0x2ac08a81bf0da6 0x2ec292807a81c3 0x4043dd80430742) (w 0x66c2dd86390b26 0x18ac31882410122 0x11142998b6b0c52 0x5a4134828b0da6)))) (q (q (q (w 0x12bc5ca80ab01c2 0x30c39f855101f2 0x1ac1dc81790332 0x7aa03dc0c90296) (w 0x1ec0ad823101ea 0x1e3203dc0c9059a 0x3402c40bb8042 0x20a2070c0250193)) (q (w 0x45602c8afd037a 0x52e0d080f9088d 0x12dc259865d1045 0x4520a9c06b0e3e) (w 0x45605d807b001a 0x5e603d800d03cd 0x6660b4827b04cd 0xac3aa8bf301e5))) (q (q (w 0x18ac0e4844507ba 0x3742ff88d50b62 0xca0dfc223096a 0x164c0e485170eb6) (w 0x277c31986310b62 0x119418d831d0a36 0xce11184b508d2 0xf743aa80f11001)) (q (w 0x1f8413340f1888a 0x3cc04581d984f6 0x7240d0802b0246 0x2ac11184b501f2) (w 0x13f4334402b8b62 0x6e00d80df0726 0x3c431981990055 0x1ac39b80ab02f6))))) (q (q (q (q (w 0x79c1dc80c3037a 0xae0bc807b022a 0x8c4078cc1f0e6d 0x664015815a8333) (w 0x1bc2015c07b02f2 0x1ec0158179837a 0xcfc0df80328057 0x139c0b880dd02f6)) (q (w 0x14c4400403380d6 0x56c16d807503e2 0xb1439b80ab0066 0x1ec07c878f104a) (w 0xae035802b022a 0xaa019cc1f02b5 0xae03d8179037a 0x18c350801d0191))) (q (q (w 0x17208ac0bb00f7 0x8c40ad41798162 0x2ec064811502f7 0x148c10b41158056) (w 0x23541fb846502b6 0x1b5415385530c56 0x1ac27284b502ea 0x1c7449a817a82eb)) (q (w 0x1a3408a878b02ea 0x4560de878f0056 0x5d61158237016d 0x3ec094808502c9) (w 0x10c0a88175019e 0xadc34582410336 0x67c0e6800d0d0e 0x1a1a042c3b900c6)))) (q (q (q (w 0x3ea094c00d02f2 0x40402f815103da 0x3ee15b871b01da 0x5e4139800d00ea) (w 0x2140ad80750252 0x1a8a094c02b022a 0x5e439b4175833e 0x4a4006815b00ea)) (q (w 0x454042815b183e 0x2ec16680858056 0x293c17f8a2a822b 0xc4c23485ff0b62) (w 0x2c414683cd0eaa 0x54c412805909ce 0x1d42a1853f001a 0x454077882902ea))) (q (q (w 0xac05d821b037a 0x3be035808502e2 0xb6c11985310f05 0xb4c38e83f702b6) (w 0x1ac07780850f16 0x1e3a08ac02b0d1a 0xb6a08ac115037a 0x307c41288010a62)) (q (w 0x18c0ad825f0466 0x21407782cd02ea 0x21608a802b00d6 0x36446785f90289) (w 0x9ac0358c1f1582 0x14c413982630542 0x1d405889290dca 0x1b4408c86ef0376))))))) (w 0x1b5c0158683001a 0xef810a 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,32520496780346618056715609215201725905661147103238),(1,720660612707876892),(2,13422764057),(3,136347495350312),(4,14631403667),(5,14631403683),(6,532533),(7,1031441426817654949),(8,139103052759068),(9,36574175462412936437669929),(10,8449568162992671105068),(11,138552760074293),(12,98964100096045),(13,911172230411445495620128219177),(14,16711589932),(15,1139547059394904129),(16,2039872),(17,89070240276505),(18,99516070953004),(19,14094319715),(20,98964435632173),(21,1026913084285648924),(22,9297704002035135094812),(23,6678451021944929919020),(24,990910129816936476),(25,16979329108),(26,6752292050231859773536),(27,12819325103),(28,497705094764506066768378560540),(30,1031441426146566246),(31,8449509606851800801382),(32,139102516781100),(33,79724055724060),(34,136349643186249),(35,16979329088),(36,112159850864685),(37,8338892208197959377074),(38,990879888683671648),(39,14227611673),(40,136901345747107),(41,120410818642016),(42,16979230748),(43,126035128849273411609141289),(44,12080578612),(45,959366237305086017),(46,990909028157784108),(47,11678236816),(48,16040452198),(49,5704785945),(50,824258248752439443),(51,959382731657486380),(52,1556591),(53,1867876),(54,1062975420436734133),(55,9335083949869669720108),(56,139104865665120),(57,95668316930076),(58,121510329843740),(59,14765138016),(60,837753101963763736),(61,684613119762767916),(62,1031441424938508390),(63,139100503080984),(64,12080021529),(65,1139536614437593184),(66,1026913080459993116),(67,1134960436706713641),(68,815241703380385856),(70,1532048),(71,136901345607720),(72,102816485335084),(73,959367887847833664),(74,1135043453861503001),(75,71333486316264248367480876),(76,959377228394315840),(77,15637733478),(78,121510733455388),(79,84122639949852),(82,99515802738716),(83,1031416683845959744),(85,99516071190556),(86,8449509606301105332326),(88,117110136283164),(89,76472970765291342579630125),(90,1031440325292630162),(91,119860458881089),(92,15973441719),(93,983104),(95,911200342216918585003840700457),(96,139093858492461),(97,14228070512),(98,4612231000715839316012),(100,12080578625),(101,7859137227051079213120),(103,102815276302364),(104,100616656592982),(105,139101979017260),(106,527417469538887550520183496748),(107,689098026283089960),(108,917544),(109,8338914712451395379244),(111,238),(112,84120693121068),(113,12080840756),(114,68916630931817159900004380),(115,125905424130092),(116,14631403672),(117,16980410413),(118,102816284008492),(119,1026913080460017692),(120,959365684998701108),(122,117108257234972),(123,66498779220542402140995720),(124,88520954478620),(125,4462575825019321321418086475464732),(126,6752319071829623316532),(127,139103052759104),(128,102816283877404),(129,117655864868889),(130,102814740275228),(131,8117553762124323455004),(132,1026937827122905116),(133,120409073926299),(134,837756402512576541),(135,1121498024188772392),(136,959374483037880348),(137,725166411089715229),(139,120410818641948),(141,116556353511489),(142,959382180223680658),(143,8154442781860312129565),(144,8117288053044910587932),(145,990879889287708700),(146,990879889287643164),(147,8117472725371932901472),(149,130307430424621),(150,990910129817010329),(151,1076448831896076384),(152,9335047908976143106088),(153,860289795624386721),(154,16980287516),(155,66497819962816876515786780),(157,71939535839743625263366246),(158,105015911235728),(159,124259512238235),(160,810746349486055489),(161,815243901732134952),(163,9297915684413975822364),(164,5704851520),(165,84120961810460),(166,88520954880028),(167,842270997457535020),(168,88520417607708),(170,125908175724707),(171,729667262273290268),(172,100067638714487),(173,1736788),(174,1031423831812808851),(175,9298275998222688714780),(176,1067479020399124524),(177,8154420259462585720928),(178,89070643593281),(181,138550545121325),(182,1384560),(183,99517145063468),(185,14429659283),(186,83571205996568),(187,7859195782644207231020),(190,1017933926604660917),(191,190),(192,99517145047188),(193,8117526766917120065580),(194,900818889641467956),(195,125905155678252),(197,97318121644076),(198,963886878691082305),(200,139104127590444),(201,954873082366861397),(202,815242252062228524),(203,56523960527012504185045016),(205,6899897532966125273116),(206,842258346764763164),(207,139098422247448),(209,9298154425227576025152),(210,995407681258299541),(211,119859318120492),(212,117661972496470),(213,7859141737248850092097),(214,92919941062758),(215,824258247879999636),(216,96218610196582),(217,100616656707686),(218,102262970908737),(219,100616522457190),(220,16643981365),(221,116559507161113),(222,16979329052),(225,139103053766684),(226,918844285884956768),(227,68310876614821645363994726),(229,981896881100972090),(230,138552693424252),(231,1062946280492531756),(232,9298118381037461774401),(233,1031440325292490898),(234,13577312605488040747049),(235,995394480138256412),(236,9297974246055827439660),(237,139104127393836),(238,102815814148140),(239,1026913078312542245),(240,95668988559405),(241,102266259726381),(242,9298149893038833926197),(243,68176163897388),(244,8449433037409784758374),(246,6899893016715940167708),(247,130303604662316),(248,990910129817165977),(249,130303202009132),(251,130307497500716),(252,8781695138456392818790),(253,1062942981554798636),(254,138554371571757),(255,1076465325107781728),(258,64382310499499660645244972),(259,8560320691627378516131),(260,1031427131152957484),(261,63),(262,1135043453592805421),(263,1031441424804110380),(265,6715430092229567479852),(268,99516742271020),(270,12819292335),(271,74961850253654616991539320),(272,12819325087),(274,121510330736668),(275,1139536611148349484),(276,97318121750572),(277,121510732496924),(278,100617461899412),(279,12819325111),(280,959366232875040796),(282,8117526748223476236409),(284,1134990677303566433),(285,16912449589),(294,102816418258996),(296,981896881436541108),(299,118210990194790),(300,138550545711169),(301,103),(302,76170886956408315099004973),(310,815240602995654684),(311,12483739793),(312,16979230784),(313,12013019161),(314,837769594638180406),(316,139104060285024),(317,138550613270652),(318,1031439775671165030),(320,968374537346556052),(321,828761848245592092),(322,16711581748),(327,5111622836764806992965769844236333),(328,9297920205607601643639),(329,1135024762164027477),(337,828761849185247276),(339,37783396483985288825479204),(351,959366237372227628),(365,299617156988159735089160626217),(366,824258248618221716),(369,1031441426414854188),(372,124258908299445),(380,959369537115160723),(382,959367338092019865),(387,104466155331628),(389,13221773458),(390,13355991186),(391,14161297554),(392,15235039378),(396,1067479020064022676),(401,1031423832416747564),(402,8560320691627646812204),(404,116561924391109),(405,102262970515501),(406,1139532213839986740),(409,1139541013222342803),(410,16979460192),(416,16911867949),(422,1031444725486919776),(426,138550545227821),(429,138554371768539),(433,8707894643664815759462),(434,14698168466),(435,69218825407669225529745510),(436,8449568162992671064166),(437,100617462030380),(450,1116992224732848248),(453,767592950393370124673956110389),(460,1031427131354554412),(464,114912455172192),(465,101167217795116),(466,1044945625341378696),(475,981902380739747986),(491,1062975417483559014),(519,16912957485),(523,121510733455456),(524,139103053766752),(529,121510330736736),(530,125908175773859),(532,139103053652064),(538,990909026882715794),(542,124259243827347),(545,14765654112),(546,1693419987928916023),(547,14765260896),(548,14631403719),(555,9335083936124767092780),(556,15369789542),(559,125359560605799),(560,136353737048184),(573,842266049990410284),(575,837753097936936984),(576,7708197127078654145447116806094949),(577,1031432078149599276),(578,7859263336088862007444),(584,131406874599526),(586,70126036357782601903415398),(588,14295916706),(595,810731501515186228),(600,110511657197664),(604,110511187435616),(607,95668317397088),(609,128108474212454),(610,128108473950310),(612,102816485113893),(614,7416419872882147139734),(617,887308643468460076),(618,115461003173990),(619,7859218298442515480729),(624,117659824758903),(641,6641589058989466239028),(642,2072781),(654,13208413752811003355206),(663,139103590645804),(666,1134990673343520792),(674,139103053717532),(676,125906229436460),(677,69219341984063878125723757),(693,138550948823105),(696,16980418604),(697,125906229420180),(705,76472712533407704160846004),(710,959366237774971033),(713,3481969),(715,1139527817404776500),(721,118211795820646),(727,206716307046455),(730,139104864895072),(733,3383607),(749,11437841578103627202582),(755,1139536613565079654),(760,1135006073418686504),(765,3449189),(774,16711983206),(787,98966919331892),(790,1062975420436652134),(791,10872832064),(796,3416445),(799,8707894651365021622436),(800,138549337931900),(806,1139547059999383672),(807,1031442525658071142),(808,1031441426146426982),(810,968384433085423718),(816,118210788843673),(817,14631403584),(823,855784545454309478),(824,16980336853),(880,119860459012136),(912,990909029164671124),(915,119860459110452),(920,7416487432919978786868),(928,815240603264786496),(935,1031423831544315944),(950,102266661511197),(973,1071982616738316390),(976,138548666081304),(983,837762449692139585),(990,1031432078150107238),(1048,8449599695338834174049),(1050,117657945710689),(1055,125908175700070),(1062,105015844192401),(1064,117659959255191),(1065,3547457),(1071,3383655),(1072,124259512311955),(1082,120960574496915),(1083,14430150854),(1093,3449209),(1094,117110337872019),(1104,138550679355445),(1111,833265447134494760),(1112,833265447134036008),(1114,102265454215226),(1118,206716307120231),(1121,833258850064269364),(1125,101167217713299),(1127,1693419988264558693),(1128,125906430894243),(1130,3416421),(1147,88521357598816),(1153,139104865656952),(1172,120960709206164),(1175,102816686710932),(1177,139103053717568),(1178,83571004579904),(1183,138550947881005),(1190,959367338091946137),(1199,124259244089522),(1200,116558434082913),(1202,1139531116543770772),(1208,7932928714643804045465),(1217,16912957493),(1230,16711491737),(1238,7896062250293172306071),(1241,828749752879448200),(1244,139102919499930),(1249,11437949698034016698423),(1250,102816485245076),(1258,120960977117331),(1263,1693419988264558633),(1266,62870636635070971071570060),(1280,111225344823623436009480237),(1288,109959283810345),(1291,7416419872882147139732),(1297,117657945710677),(1298,124258908332215),(1299,1135033010379825176),(1302,104466155479194),(1303,9335169524312118607992),(1306,1135009369000779805),(1317,9335083946572611223604),(1324,6899902031618554380340),(1331,64684320575458385446764693),(1336,99517144965184),(1341,9150400304462475493524),(1351,990908476992716921),(1352,1139547059998621724),(1358,12148170806),(1364,12080619579),(1365,9187293793158845071384),(1367,12148170810),(1369,16040444007),(1371,124259512262803),(1381,842272647463247916),(1384,959369537115160729),(1388,16911867933),(1401,120960574709908),(1403,119860459159610),(1405,815244451554738204),(1406,16711590041),(1415,11806353092076257017881),(1416,16980484301),(1420,828761848245592211),(1421,120960709206212),(1428,990909030103941189),(1446,7896035225396269170774),(1449,119861063262405),(1460,125908712857797),(1461,1135009371953569832),(1470,114912388489360),(1484,100617462030484),(1486,121510330073116),(1501,138550546071592),(1507,824258247879131176),(1509,544750141209182828712700510236),(1517,1117018610058854465),(1520,1116958681775538200),(1524,138550545227805),(1531,102262970974273),(1542,9335047913926362038324),(1551,16980287584),(1556,14631403698),(1557,16980328626)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2478455 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x3bc1668c1f0de1 0x21436b86830376 0xb5438e402b8056 0x111c0ff817e810b) (w 0x1e3c07f80ef81be 0xfdc0194115810a 0x2143c78115033e 0x4f40bf40338176)) (q (w 0x1dec3ac84b90122 0xa9c0a482c303be 0x1ac01980bb0f16 0x4560ad802b082a) (w 0x7c443b84230891 0x1d6208cc0af00a6 0xa9c26481298586 0x58a09ec06b0176))) (q (q (w 0xcc08a81458846 0xb6c02e41538056 0x1e0c298878b0772 0x1ac05d80af0232) (w 0xac019811502a6 0x4661fb80ba822b 0x774150822f0555 0x18bc55782610eb2)) (q (w 0x8409e80a90586 0x1ac15381df02d2 0x4640ad80330176 0xce01581150d1a) (w 0x2a605d83eb0d19 0x110c03b834516f9 0x2a43c188771636 0x56c3c580330816)))) (q (q (q (w 0xce08a868d0232 0xce01980470f1d 0x3ba03bc3dd0e55 0xb3c1638737065a) (w 0xaa054c0330056 0x4660198115859e 0xcc01582cb0049 0x222c222413d8152)) (q (w 0x8bc00d87550c32 0x1dcc048817f097e 0x10640e58c2a8037 0xad400d80d301de) (w 0x4f4061806b0596 0x2a4019802b0232 0x18c16781748037 0xcc015815b0036))) (q (q (w 0x4c0a2805c8037 0x1d52048c0af0772 0x24460f80af045a 0x46409e80a9104a) (w 0x6c60f806b0036 0xb3c00680f08123 0x3c612080d48153 0x1a616f806903a9)) (q (w 0xa1a09ec2cd01e1 0x14b40458ab30922 0x28b407683070046 0x8fc11780b900ce) (w 0x9cc16580d48047 0x244054811902ea 0x54e019802b0036 0x58e00e8c1f1051))))) (q (q (q (q (w 0x2a460f80231469 0x5d4019801b0056 0xb2c0a980910232 0xa1200dc02b0066) (w 0x45436b4023801a 0x4c42ad40338036 0x6c01986f101a6 0x1b5c165802a8067)) (q (w 0x48a00dc0330036 0x67449a80f902ae 0x68c15e8759019e 0x2ec0ad85510e3a) (w 0x2ac4588a168057 0x24d4019c1c101f2 0x6c0a4877b0056 0x66a015c15b0176))) (q (q (w 0xb5401540918482 0x6c53889348057 0xac38e815b0176 0x14c429980d68057) (w 0x154400b40a98176 0xaa069c02b0e3a 0x2bca06bc0d30462 0x22c40578265028a)) (q (w 0x176a08ac01b0382 0xc1c299823d017a 0xdac317873d0002 0x2354161875905f2) (w 0x195c314862b0b76 0x13940b782530eee 0x26400240018176 0x429e88bd0a62)))) (q (q (q (w 0x1a343c580bb095e 0x5bc015806b022a 0x606b801b01a6 0x2bc2428145078d) (w 0x600081e68057 0x5243bd80330051 0xa600d800105ae 0x4cc17d81390999)) (q (w 0xce06f817f042a 0x3fc2ab812b0885 0x56c00080290f1e 0x4cc42681c48053) (w 0x37c0bf8429042a 0xac00d409981de 0x3e407240bd8052 0x1c7446180bc81a7))) (q (q (w 0x6c06980bd85a2 0x442069c0290002 0x2f403a80f9024e 0x6c000878310ee) (w 0x12205ec0d30052 0xc844288121009a 0x3e407a811101e6 0x1e3a024c03b00ea)) (q (w 0xf3c02482d50166 0x401480d3017a 0x3da026c01b1186 0xb4438e80af028a) (w 0xf3c02680490076 0x6c00080d3017a 0x8740bf40498052 0xa402480cb006a)))))) (q (q (q (q (q (w 0x54425840298036 0xd4046832a806b 0x56c0a4877b0f1e 0x1e3c16b81bd0002) (w 0x40a01ac0470002 0xb4c38e80b11252 0x1d405d80290d1a 0x307c000878f006a)) (q (w 0xb5c3c74029806a 0xd2000c0290002 0x2792000c001183e 0x8a402f80430742) (w 0xa607c810101da 0x3403b40358282 0x5bc14a8282808f 0x136080814e8093))) (q (q (w 0x11e1678049008d 0x1dca03bc04904b1 0xb1c39b82b51596 0x11e070804700ee) (w 0x56a059c00d01f9 0x62c01c4047808e 0x1ea01cc09102a2 0x11c0c6815b07ba)) (q (w 0x1c8c01a871a808f 0xb3c024800d056e 0xd6070815b07e6 0xb1c39b82950545) (w 0x16ec0a5820b1386 0x1d5414884450c52 0xd40b683cf01a2 0x6c000804701c2)))) (q (q (q (w 0x1ec0ad403580d6 0x64c01c868a808f 0x3416782b70d0e 0x56c023806302ea) (w 0x1ee00686868073 0xd400080390035 0xe61668000806b 0xe44148afd06a9)) (q (w 0xe414940918002 0xa5414740918122 0x2440b9803906aa 0xd40ad80010036) (w 0x18c16681748123 0x4048815b006a 0x18c070819e806b 0xa544658b4c8123))) (q (q (w 0x267403840bd8e56 0x18c01a819f0036 0x189a038c00102b6 0x5cc04c8acb034e) (w 0x1cc2065c0ef0832 0x198414a83310a3a 0x12e4046805f0066 0xf3c314885f0196)) (q (w 0x37c0bf821509fa 0x26414a803280bf 0x17c2228a590e32 0x18c0cf8071001a) (w 0x4035815b0122 0xce00d803502da 0x7040198bc70165 0x40ad8063033e))))) (q (q (q (q (w 0x42019c01b006a 0x67c01980ef0596 0x40ad8063006a 0x20a416680e08023) (w 0xce000801b133a 0x84a01ac00d0001 0x9cc167805f8162 0x16400e81630d42)) (q (w 0xcc0088001006a 0x74003407184d6 0x1c4003c00d00b2 0x1c6000801b0382) (w 0x1640e0808f0419 0x40388033001a 0xce0088c1f0036 0x2bcc3d7802901c9))) (q (q (w 0x6c07c80f500ea 0x416780110002 0x1c401a873680e3 0xaa038c00106aa) (w 0xae008801b052a 0x1c2046c00d0a05 0x65c03c402b8056 0x1a1c0b782cf0772)) (q (w 0x4400d803500e3 0xb34000802b0d46 0xae01586a30002 0xd614481ab1731) (w 0x37403a805f01f5 0xb3c1358273001a 0x40158011059a 0xd6c11481ce811f)))) (q (q (q (w 0x8140ee81a70442 0xad4109877300b6 0x4400d805f02de 0x1cdc135827301ba) (w 0x4015800d011e 0x11a424c8b2880b7 0x23540c0826702d2 0x139c25784450c56)) (q (w 0x1ac03a816d0162 0x1cdc01982730036 0x4015800d011e 0x16c165805b0022) (w 0x7b415640338002 0x1c6415b871b045e 0x17e1b5805e80b7 0x374008801b00b6))) (q (q (w 0xcc0158273001a 0x416780390002 0x1cdc01a87548057 0x6c00680330056) (w 0x4460f80110002 0x7401286a08003 0x275408684088023 0x6e20b83ad00a6)) (q (w 0x82012c0870dad 0xb543c740238046 0x4011800d02be 0x1c7408d80588047) (w 0x2ea011c0010046 0xce0ad802b87de 0x741668afd0399 0xe61f78010806b))))))) (q (q (q (q (q (q (w 0xfbc0ad405b859a 0x56c02d8829010f 0x40118033006a 0xce04380008047) (w 0xd6006801100b1 0x13202dc11b0191 0xc4c0bb408f829a 0x24bc56888d508ce)) (q (w 0x1c741618759015e 0x16bc315805705aa 0x9c05d84b50822 0x2bc12080670992) (w 0x18ac38e875900ae 0x1cf42d782d50586 0x1b5c03584b50822 0x24a02bc0010176))) (q (q (w 0x15c042823f0516 0x840af878f0d1a 0x189a010c0230002 0x10c0018105001a) (w 0x3d416680cf009a 0x50416782cd011e 0x84011856b00f6 0x19c16781088007)) (q (w 0x89457b4043815e 0xb3415b811700ba 0x2bc02e404d815e 0x10c167804c80af) (w 0xc0108023059a 0x10c09e80788087 0x13600180210046 0x17611781051459)))) (q (q (q (w 0x2c410c816500f2 0x13402182cd059e 0xe01080230006 0x8412c8afd1051) (w 0x15a021c0030d46 0x4c412404d973a 0x1ac3aa83b9009a 0x119c18983c88027)) (q (w 0x19c568802702d2 0xad416587730482 0x16bc31588d50026 0x1ac25a80af0eaa) (w 0x9640578043045a 0x8401180030d46 0x4e01085f10007 0x15c112809d0dc1))) (q (q (w 0x1a0c00982cf059a 0x8c01080030de2 0x4e1fe80ba8007 0x8e00180218002) (w 0x29ec0ca805d17ed 0x9cc06e801d01aa 0x56c00680590162 0x41fe82cd00c6)) (q (w 0x8c16780030046 0x400e80948047 0x9e3c7800d0e6e 0x214c30c8069161d) (w 0x10e10d85ff0bf6 0x1361898b9d0799 0x2c4026804308d1 0x12cc273800d0e6e))))) (q (q (q (q (w 0x1ac0138171104a 0x1e3c00080dd039a 0x732021c0230006 0x2e2026c78f01aa) (w 0x117c04582870922 0x14b415683070622 0x9cc51a8067045e 0x734026800d0e6e)) (q (w 0x3439b827301ba 0x10c01180030f1e 0x8c3c780430596 0x340a186d08047) (w 0xc06e80230dae 0x23c09b40038002 0x41f782708047 0xfe43bd40438176))) (q (q (w 0x1760218002809b 0x402e83b900b5 0x26004802e80b7 0x8b2017c0a502c9) (w 0xe402d40698156 0x76c2cb40398002 0x30342af405b858e 0x4d4163805b0082)) (q (w 0xc01c815b00ba 0x134c08380b680b7 0x60c2af8a7b03e6 0x742a280b100ae) (w 0x19c400440578082 0x22e00082bf0082 0x22c03f80f108fd 0xe40ad805b00ae)))) (q (q (q (w 0xc075800300ba 0x7600e89028073 0x56c006805901d6 0xe400180bb00c6) (w 0xe000803907fa 0x33c07a84990901 0xaf43ac88d5095e 0x2a4467862b0c72)) (q (w 0x2ec27281c10d1a 0x56c3c780850e3a 0x9a201cc16d0056 0xe40b788b1015e) (w 0x704346802b02b6 0x15e0c080888073 0x400180210071 0x2bcc011402180d6))) (q (q (w 0xd4010402381ea 0x89404e8726806b 0x12415b871b0046 0xe6006811b059e) (w 0xe408d800d00e1 0x840008003006a 0xd408d80208073 0x1dc35140358002)) (q (w 0x1dcc0b78ad080b7 0x16c16382b50e6e 0xc01c80350d46 0xb3c02f40358042) (w 0x9cc00680dd00b2 0xc1fe806302b6 0x9c0108001006a 0x9e0218021806a)))))) (q (q (q (q (q (w 0x70c0744035801a 0x16201cc5050ab6 0x408d8011006a 0xd60108135004e) (w 0x9cc0ad805f0101 0xd406e800d00c6 0x9a01ac0270006 0x7402c404381c2)) (q (w 0x840218047001a 0x2c004401d804e 0x2f2004c41d0e4e 0x1c6c23d812d07c6) (w 0x1632021c009056a 0x34021404782de 0xf12021c0470082 0xeb426e84630626))) (q (q (w 0x114400487270abe 0x46c02080470086 0x111431588d5095e 0x19c40744009801a) (w 0x74004811b0082 0xd4010800300d6 0xe2004c0270002 0x1c84614401d933a)) (q (w 0x124046403592ca 0xe409a801e8073 0x9c0108003003a 0x704003401d8012) (w 0xa5454e82a2800f 0x42c074401f811a 0x1db41178307055a 0x46c03d82730082)))) (q (q (q (w 0x1c00f800d0e32 0xdac1fe86888073 0x74003801f0072 0x8400180010012) (w 0x1e001816d004e 0x24fa004c0bb06aa 0x70445780ab125e 0x2405d80070006)) (q (w 0x56c0318535003b 0xe1200fc0bb000e 0x43c0e8402195fa 0x7c00e820d0382) (w 0x2405d80070006 0xabc01b81e08013 0xb4c538871c803b 0x744043401f8f1e))) (q (q (w 0x7c162816b052a 0x400480070006 0x9e1fe868c803f 0xde00f80090002) (w 0x7c01b82cd0471 0x2600480070002 0x6605d8019000d 0x2f845558051005d)) (q (w 0x15200fc2530382 0x64010801f00c6 0x6600480030176 0xf3407a811716a5) (w 0x18c42c98a010e46 0x138406c82c5119e 0x46c2a280f50062 0x1c00181c100d6))))) (q (q (q (q (w 0x7e00c80010012 0xc00f82b315f5 0xcc00c401f800e 0x841dc80c08043) (w 0x7c00480070e3a 0x7e001801f14e2 0x7c00382c501c5 0x60405882348043)) (q (w 0x844b085450162 0x6400480030002 0x400f8027003e 0xb2c00340098032) (w 0x90c18540198012 0x26cc1378112803f 0x2bc26b894d125e 0x56c168871d1186))) (q (q (w 0x2ec013803b0056 0x2400380030002 0xfe405d40038032 0x400c80030ef6) (w 0xe05186268003 0xa044b881b70e81 0x4a2003c28b047e 0x2aa438d4009859e)) (q (w 0x97200cc0090462 0x13140c78477064e 0x22d2010c00108b2 0x2c4104820f0ae6) (w 0x152c2aa40278002 0x153c21a830b0816 0x2c42b9820f004e 0x3c29640278002)))) (q (q (q (w 0x3e000824104ce 0xeb431382e301d1 0x5ac139852d075e 0x406e84590e3a) (w 0x15240588a7a8057 0x9cc13340338002 0xde000818f00ae 0xca016c2cd0059)) (q (w 0xce05880dd006e 0xcc01082cd0dad 0xa84497840e8043 0x2c401980210382) (w 0xb3c026402181ba 0x2adc0aa830a8067 0x120c19280e9075a 0x42a48459098a))) (q (q (w 0xa841cc8008806f 0xb5c00080dd006e 0x762010c02b0042 0x1f1a015c001041e) (w 0x1cdc414803d07fe 0xc62010c0010042 0x18b432881870006 0xfe402c40038002)) (q (w 0x18fa001c0030e46 0xa01bc00108b2 0x1d4011400382d6 0xc15b871b059e) (w 0x84343871d02d6 0x904033852c8007 0x4346845900f2 0x992011c68d059a)))))))) (q (q (q (q (q (q (q (w 0x63c0ae8477003e 0x2bc22c84c5052a 0x2dac36b401f8002 0x51c01381b48073) (w 0x14f431586390012 0x9e29980391422 0x6401382750e79 0x11640088209002a)) (q (w 0x84011801f015e 0xda2008c0010006 0x1d6200ac001015e 0x422c82c1001e) (w 0x442007c0af059a 0x4057805316d2 0x8c00780108033 0x20a2001c0210006))) (q (q (w 0x2bc015400f87f2 0x1e3c00780190596 0x1cdc35180150f8e 0x2892001c0210006) (w 0xb8c393400f875a 0x3c29683af0c4e 0x15ac0008459048e 0x1c7416680030e3a)) (q (w 0x22343a7400f8e6e 0x63c00040118002 0x664188000802b 0x200fc4790001) (w 0x7dc000402188e6 0x9e0c480008047 0x2015c4770001 0x23440004039945e)))) (q (q (q (w 0x1061048000807b 0x2021cb690001 0x289c00040479496 0x1365ed80008093) (w 0x2028c1610001 0x1ef40004053816a 0x15e327800080ab 0x202dc6510001)) (q (w 0x1164000405d8986 0x19e1eb800080bf 0x2035c79b0001 0x179c0004071898a) (w 0x1de306800080eb 0x203cc3670001 0x15c4000407b83d2 0x2160ae80008103))) (q (q (w 0x2044c3630001 0x1b4000408b869a 0x23641f800080db 0x2047c1d30001) (w 0xccc0004091884a 0xfe01f80008127 0x204ac4830001 0x61c00040998a5e)) (q (w 0x28e1cc8000813b 0x2054c2270001 0x64400040b38a92 0x2de22b8000816b) (w 0x205cc0bf0001 0x39c00040bb8646 0x1be0378000817b 0x205fc1550001))))) (q (q (q (q (w 0x15cc000407d80fa 0x32e10380008193 0x2056c0ad0001 0x20c00040d18276) (w 0x34e10f80008107 0x2053c0a70001 0x35624c800184fa 0x98206bc2890285)) (q (w 0x4611f80d70022 0x32e02e80cb01a9 0xba453d83af00a5 0x7a06bc05f0162) (w 0x7e02180e90046 0x32c00880330059 0x2c45cc80d68023 0xb6026878c8047))) (q (q (w 0xfa019c05f02f9 0x26b4337403f8512 0x34403081e3045e 0x2c02184231636) (w 0x17c01381670066 0x7c008823f036e 0xb402f8033004e 0x9c06a400b81aa)) (q (w 0x2e00580af05ba 0x7a008c0af05b9 0x4605980110166 0xcc00882cb0045) (w 0x2c17e805f0f1e 0x1dc001800f047e 0x2e021802a8007 0x168c00280450d21)))) (q (q (q (w 0x10c010400f906a 0x17c24a830d00a2 0x6e2008c09d017a 0xc2a00fc003001e) (w 0x143d04023835a 0xc0dc800300b6 0x1740458010804f 0x34002868c8023)) (q (w 0x7c00180110372 0x154400182d3004e 0x46001823b000b 0x1184008800f183d) (w 0x7bc0924005800a 0x2008c167027e 0x1f4002401f80da 0x5c16a815e804f))) (q (q (w 0xc006878f004e 0xce5888c28804f 0x1640be8039003d 0x9c02f8c1f001e) (w 0x24cc04c4005800a 0x1400683b90182 0x92002c077004e 0x105c223400f801a)) (q (w 0x2c430830a804b 0x1c405e809508f6 0xc4c1800f00be 0x218404883648017) (w 0x2c00b400f875a 0xd04001400b8006 0x6c403540038016 0x5e04080028017)))))) (q (q (q (q (q (w 0x26e41ea80cd0219 0x1074007803110ea 0x30412640278756 0x10c58d40318772) (w 0x257c00b80310b06 0x14001805f004e 0x10f405f811c804f 0x17c1d58027015e)) (q (w 0x107400c4027800a 0x660018027075a 0x9e1dc80c1008d 0x11600c8003002e) (w 0x30a2023c0330abd 0x11421782510062 0x6600b80030032 0xeb455b80bf06c9))) (q (q (w 0x2c4401b403180be 0xf2c01a83af00a6 0x140188043015e 0x151416589328063) (w 0x5c00180190062 0x23dc00d80f88033 0x640418025001e 0x16001800500be)) (q (w 0x1354046824b06c9 0xae4313400f875a 0x3c0134019916a 0x6e00280170006) (w 0xc217800f1851 0x92c1238018804b 0x5c00d80250492 0xcc00f4019800a)))) (q (q (q (w 0x64001800f047e 0x3040014005800a 0x1402c80170772 0xc3268030801f) (w 0xe03b800f000a 0x2a002c01500cd 0xc043400b80c2 0x5e1688080801f)) (q (w 0x6603c80850045 0x12a00dc0630091 0x23c1d98105003a 0x10404b401d8192) (w 0xde40d281fb0432 0x1bc05b80990112 0xc02f80b50166 0xc055801c803f))) (q (q (w 0x20a200ec05f0a5a 0x960078023805a 0x940078a910abd 0xe40e1855a804f) (w 0x9e0078025004e 0x940078059002e 0xb6201811e802f 0x9c3c682cb003d)) (q (w 0x5e0078025002e 0xadc38d824d0051 0x5ac39b80630d0e 0x7e001815b0e3a) (w 0x56c06782571445 0x9600f83410006 0x33c014824f0749 0x1c401283410076))))) (q (q (q (q (w 0x5c00f8983003e 0x96253871c803f 0x9e001818502b5 0x3400180c502b5) (w 0xd04013823b004e 0x189a00fc01f004e 0x75c0678bcb013e 0x9e07c82b70e36)) (q (w 0x1cdc38e816b004a 0xa600b80030e52 0x792018ca2302b5 0x3e400680358346) (w 0xc02f838b0062 0x277c31485bb00ba 0x30c0ac8bbb1142 0xfcc3bd40318006))) (q (q (w 0xc4006800302b6 0x7e00b801f0052 0x1cdc00f82cf0e39 0xa456c801e8053) (w 0x29ec01e826c803f 0x6b400840298542 0x1400a805f0486 0x3a41158ab706ca)) (q (w 0x17c00a802b06f6 0x2c039800500e2 0x54015837b03fa 0x46002807100be) (w 0xec429682410011 0xf740d480e900be 0x54015837b0022 0x56c002807100be)))) (q (q (q (w 0x640018017003e 0x17c03880150056 0x2ea008c01f0006 0xa200cc245014a) (w 0x2cc1d18a7b005e 0xbc13640298542 0xbc5578262805f 0xa8401482c1007a)) (q (w 0x22014c01f0022 0xa416b802f8146 0x46008801f0542 0x86455782b70c5d) (w 0x6605580190176 0x72014c2cd0eb1 0xb04014401d8482 0x7400f80110032))) (q (q (w 0x6600f80110032 0x28418780db034d 0x2cc12089c50a5a 0x6402f80090053) (w 0x6416b801f0022 0x2ac13d80ba8013 0xad401487728023 0x17c3c781cd0022)) (q (w 0x460018009003e 0x7200cc03d0c81 0x73415987730596 0x7c00480110f1e) (w 0x2c4413c40098006 0xb44165871c8023 0x2404081bd003b 0x1064019401f802e))))))) (q (q (q (q (q (w 0x71a014c2410ab6 0xc600a805f0486 0xc2c019cab70125 0x2c01481e30062) (w 0x2a400a800500aa 0x5c004801f00be 0x18c42c980b8800b 0x155c06f853d09fa)) (q (w 0x198c25d85330832 0x2e008873d0dae 0x1064223812f01bd 0x20416581bc802b) (w 0xcd4002800b003f 0x8c002c0170012 0x1600b80050b6a 0x2602f806103f1))) (q (q (w 0x2a3a005c00312c1 0x1cc00680030346 0x1402e80090016 0x64c001815b004a) (w 0x9416a800302b6 0x26001815b039a 0x2e056803b00f5 0xd54001811b004d)) (q (w 0x57a00bc7370e3a 0xc01a40238236 0x5c01180f9001a 0x14004800b0006) (w 0x2b645f4871c8013 0x15c53340098012 0x6cc01f8b990512 0x6c00280a7047e)))) (q (q (q (w 0x2e001800902b6 0x36002800900d2 0xba00bc28b1195 0x6200dc2d70516) (w 0x2c00d828b002e 0x260028009001a 0x2e03f83f702b5 0x360018009000a)) (q (w 0x6f200bc0810011 0x7400cc009001e 0x13c0094017802e 0xd92009c00300fe) (w 0xa2c023803d1196 0x8fc001802d0026 0x2403a80050002 0x14a009c019002e))) (q (q (w 0x66010802b0066 0x14a005c0030015 0x6e16e81af018e 0x28400ac015076d) (w 0x4c00586550036 0x5c00480010006 0x2c6400a400b800a 0x1c14580010006)) (q (w 0x14c04d8064800f 0x7c00340138002 0x4419480190026 0x4005800f001a) (w 0xc02f8009002e 0x6e402c4001800a 0xa2c06940078002 0x1fc43c680630d42))))) (w 0x1c11f80030002 0x12d8077000a 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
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
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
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
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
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
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2612 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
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
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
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
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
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
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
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
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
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
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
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
  intro h28 h30 h44 h58 h63 h64 h66 h96 h111 h117 h120 h122 h123 h125 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478455 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4145,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u7 Z1139 7),Z2276,Z3784⟩,⟨Z410,(R Z1390 u123 123),Z2615,Z3939⟩,⟨Z628,(R u30 Z1609 30),Z2810,Z4005⟩,⟨Z892,(R u101 Z1940 101),Z3359,(R Z4070 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4161 u63 63),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1199,Z2365,Z3833⟩,⟨Z469,(R Z1445 u96 96),Z2648,Z3957⟩,⟨Z700,Z1749,(R u57 Z2925 57),Z4021⟩,⟨Z922,Z2055,Z3475,Z4090⟩⟩,⟨⟨(R Z191 u66 66),(R u121 Z1268 121),(R u44 Z2453 44),Z3881⟩,⟨Z503,(R u30 Z1509 30),Z2675,Z3973⟩,⟨Z774,Z1825,(R (R (R Z3100 u122 122) u123 123) u128 128),Z4038⟩,⟨Z970,Z2152,Z3578,Z4108⟩⟩,⟨⟨Z334,(R (R Z1336 u94 94) u122 122),Z2541,Z3920⟩,⟨Z551,Z1554,Z2758,Z3989⟩,⟨(R u65 Z845 65),(R u101 Z1890 101),(R (R (R (R Z3258 u111 111) u123 123) u125 125) u128 128),Z4054⟩,⟨(R (R Z1072 u69 69) u117 117),(R u44 Z2228 44),Z3645,Z4129⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4149 u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u71 Z1163 71),(R (R Z2325 u111 111) u125 125),Z3818⟩,⟨(R u65 Z422 65),Z1422,Z2621,Z3943⟩,⟨Z635,(R u37 (R u1 Z1678 1) 37),Z2850,Z4009⟩,⟨Z899,(R u37 (R u7 Z1971 7) 37),Z3386,(R Z4074 u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4165,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1209,Z2369,Z3858⟩,⟨Z476,Z1487,Z2654,Z3961⟩,⟨(R Z704 u94 94),(R Z1760 u66 66),(R u121 Z2943 121),Z4025⟩,⟨Z943,(R u57 Z2074 57),Z3508,Z4094⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),(R u121 Z1276 121),(R (R Z2485 u111 111) u128 128),Z3900⟩,⟨Z523,(R u30 Z1513 30),Z2682,Z3977⟩,⟨Z788,Z1851,(R (R (R Z3104 u108 108) u122 122) u128 128),Z4042⟩,⟨(R Z996 u28 28),(R (R Z2167 u108 108) u122 122),Z3604,(R Z4113 u63 63)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z1340 u94 94) u122 122),(R Z2567 u58 58),Z3925⟩,⟨Z574,Z1565,Z2767,Z3993⟩,⟨Z864,Z1905,(R (R (R Z3263 u111 111) u123 123) u125 125),Z4058⟩,⟨Z1105,(R u44 Z2232 44),Z3670,Z4133⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4153,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u71 Z1172 71),Z2345,Z3824⟩,⟨Z436,Z1429,Z2633,Z3948⟩,⟨(R Z651 u69 69),(R u101 (R u65 Z1704 65) 101),(R Z2881 u64 64),(R Z4013 u120 120)⟩,⟨Z908,(R u101 (R u71 Z2000 71) 101),Z3405,(R (R Z4078 u63 63) u96 96)⟩⟩,⟨⟨Z161,(R u57 Z1239 57),Z2373,Z3862⟩,⟨Z485,(R u30 Z1501 30),Z2659,(R Z3965 u96 96)⟩,⟨(R u71 Z736 71),Z1765,(R u57 Z3002 57),Z4029⟩,⟨Z950,(R u121 Z2102 121),Z3515,Z4099⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1282,(R u57 Z2490 57),Z3906⟩,⟨Z531,(R u30 Z1517 30),Z2689,Z3981⟩,⟨Z799,Z1867,Z3158,(R Z4046 u120 120)⟩,⟨Z1017,(R u44 Z2179 44),Z3615,Z4118⟩⟩,⟨⟨(R u71 Z366 71),(R Z1363 u28 28),Z2586,Z3930⟩,⟨Z593,Z1592,Z2797,Z3997⟩,⟨Z877,(R u37 Z1913 37),Z3322,Z4062⟩,⟨Z1115,(R u44 Z2236 44),Z3708,Z4137⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R Z4157 u63 63),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1189,Z2358,Z3828⟩,⟨Z456,Z1436,(R Z2644 u123 123),Z3953⟩,⟨Z683,Z1728,(R u57 Z2919 57),Z4017⟩,⟨(R Z915 u66 66),Z2031,Z3436,Z4086⟩⟩,⟨⟨Z186,(R u57 Z1248 57),Z2377,Z3874⟩,⟨(R Z491 u66 66),(R u30 Z1505 30),Z2664,Z3969⟩,⟨(R u71 Z748 71),Z1813,(R u57 Z3015 57),(R Z4033 u63 63)⟩,⟨Z961,Z2117,Z3570,Z4103⟩⟩,⟨⟨(R u71 Z327 71),Z1316,(R u121 Z2516 121),(R Z3910 u96 96)⟩,⟨Z544,(R u30 Z1521 30),(R u37 Z2712 37),Z3985⟩,⟨(R Z809 u96 96),(R u37 Z1873 37),(R (R (R (R Z3206 u94 94) u122 122) u125 125) u128 128),(R Z4050 u96 96)⟩,⟨Z1050,(R (R (R Z2221 u108 108) u111 111) u123 123),Z3620,(R Z4125 u120 120)⟩⟩,⟨⟨(R u71 Z370 71),Z1372,(R Z2592 u122 122),Z3935⟩,⟨(R Z597 u108 108),Z1598,(R (R Z2802 u117 117) u120 120),Z4001⟩,⟨Z882,(R u101 Z1936 101),Z3335,(R Z4066 u96 96)⟩,⟨(R Z1126 u94 94),(R u44 Z2240 44),Z3776,Z4141⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z4146 u63 63),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u7 Z1148 7),(R u101 Z2307 101),Z3786⟩,⟨(R u65 Z415 65),(R Z1391 u123 123),Z2616,Z3940⟩,⟨Z629,(R (R Z1631 u28 28) u64 64),Z2813,Z4006⟩,⟨Z894,(R u101 Z1941 101),Z3382,(R Z4071 u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4162 u120 120),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1200,Z2366,Z3835⟩,⟨Z470,(R Z1446 u96 96),Z2649,Z3958⟩,⟨(R Z701 u94 94),Z1750,(R u57 Z2927 57),Z4022⟩,⟨Z926,(R Z2060 u120 120),Z3495,Z4091⟩⟩,⟨⟨Z287,(R u121 Z1270 121),(R (R (R Z2482 u108 108) u111 111) u128 128),Z3896⟩,⟨Z509,(R u30 Z1510 30),Z2676,Z3974⟩,⟨Z777,Z1831,(R (R (R (R Z3101 u108 108) u122 122) u123 123) u128 128),Z4039⟩,⟨(R Z992 u28 28),Z2161,Z3579,(R Z4110 u120 120)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z1337 u94 94) u122 122),(R Z2562 u58 58),Z3922⟩,⟨(R u44 Z555 44),Z1558,Z2760,Z3990⟩,⟨(R u65 Z847 65),(R u101 Z1891 101),(R (R (R Z3259 u123 123) u125 125) u128 128),Z4055⟩,⟨(R (R Z1073 u69 69) u117 117),(R u44 Z2229 44),Z3651,(R Z4130 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4150,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u71 Z1165 71),Z2329,Z3820⟩,⟨(R u65 Z424 65),Z1423,Z2623,Z3944⟩,⟨Z644,(R u101 (R u65 Z1692 65) 101),(R (R Z2855 u117 117) u120 120),Z4010⟩,⟨Z901,(R u37 (R u7 Z1974 7) 37),Z3388,(R (R Z4075 u96 96) u120 120)⟩⟩,⟨⟨⟨Z141,(R Z4166 u63 63),Z141,Z141⟩,Z1220,Z2370,Z3859⟩,⟨Z478,(R (R Z1495 u94 94) u125 125),Z2656,Z3962⟩,⟨(R u7 Z710 7),(R Z1761 u66 66),(R u121 Z2944 121),Z4026⟩,⟨Z945,(R u121 Z2093 121),Z3509,(R Z4096 u120 120)⟩⟩,⟨⟨(R u7 Z306 7),(R u121 Z1277 121),(R (R (R Z2486 u108 108) u111 111) u128 128),Z3902⟩,⟨Z525,(R u30 Z1514 30),Z2683,Z3978⟩,⟨Z791,Z1863,(R u57 Z3110 57),Z4043⟩,⟨Z1001,(R Z2168 u122 122),Z3610,Z4114⟩⟩,⟨⟨(R u71 Z363 71),Z1341,Z2568,Z3926⟩,⟨Z575,(R Z1577 u63 63),Z2768,Z3994⟩,⟨Z866,(R u37 Z1906 37),Z3317,Z4059⟩,⟨Z1108,(R u44 Z2233 44),Z3690,Z4134⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z4154 u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u71 Z1174 71),Z2346,Z3825⟩,⟨Z440,Z1430,Z2639,Z3949⟩,⟨Z652,Z1712,Z2882,Z4014⟩,⟨(R Z911 u66 66),Z2011,Z3408,Z4079⟩⟩,⟨⟨Z163,(R u57 Z1242 57),Z2374,Z3864⟩,⟨(R Z487 u66 66),(R u30 Z1502 30),Z2660,Z3966⟩,⟨(R u71 Z739 71),Z1773,(R u57 Z3003 57),(R Z4030 u120 120)⟩,⟨Z952,(R u121 Z2106 121),Z3563,Z4100⟩⟩,⟨⟨(R u71 Z319 71),Z1288,(R u57 Z2493 57),Z3907⟩,⟨Z535,(R u30 Z1518 30),Z2693,Z3982⟩,⟨Z802,(R Z1868 u108 108),(R u30 Z3168 30),Z4047⟩,⟨Z1018,(R (R (R Z2217 u108 108) u111 111) u123 123),Z3616,Z4120⟩⟩,⟨⟨(R u71 Z367 71),(R Z1364 u28 28),(R Z2588 u122 122),(R Z3931 u120 120)⟩,⟨(R Z594 u108 108),Z1594,Z2798,(R Z3998 u63 63)⟩,⟨Z878,(R u101 Z1932 101),Z3325,Z4063⟩,⟨Z1121,(R u44 Z2237 44),Z3756,Z4138⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4158 u120 120),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1193,Z2359,Z3829⟩,⟨Z460,Z1440,(R Z2645 u123 123),Z3954⟩,⟨Z685,Z1729,(R u57 Z2920 57),Z4018⟩,⟨(R Z916 u66 66),Z2033,Z3469,Z4087⟩⟩,⟨⟨Z187,(R u57 Z1250 57),Z2379,Z3875⟩,⟨Z493,(R u30 Z1506 30),Z2665,Z3970⟩,⟨Z758,Z1814,Z3052,Z4034⟩,⟨Z964,Z2122,Z3572,Z4105⟩⟩,⟨⟨(R u71 Z328 71),Z1317,(R u121 Z2523 121),Z3914⟩,⟨Z545,(R u30 Z1524 30),(R u37 Z2714 37),Z3986⟩,⟨Z811,(R u37 Z1879 37),(R (R (R (R Z3207 u94 94) u122 122) u125 125) u128 128),Z4051⟩,⟨Z1051,(R (R Z2222 u111 111) u123 123),Z3632,Z4126⟩⟩,⟨⟨Z386,Z1373,(R Z2593 u122 122),Z3936⟩,⟨(R Z598 u108 108),(R Z1600 u96 96),(R (R Z2803 u117 117) u120 120),(R Z4002 u96 96)⟩,⟨Z884,(R u101 Z1937 101),Z3339,(R Z4067 u96 96)⟩,⟨(R Z1127 u94 94),(R u44 Z2241 44),Z3778,Z4142⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4147,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u71 Z1158 71),(R u101 Z2311 101),Z3789⟩,⟨(R u65 Z418 65),(R Z1392 u123 123),Z2618,Z3941⟩,⟨Z631,(R u37 (R u1 Z1666 1) 37),(R Z2830 u63 63),Z4007⟩,⟨Z895,Z1957,Z3384,(R Z4072 u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4163 u120 120),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1201,Z2367,Z3841⟩,⟨Z472,Z1447,Z2651,(R Z3959 u63 63)⟩,⟨(R Z702 u94 94),Z1752,(R (R u57 Z2929 57) u58 58),Z4023⟩,⟨Z932,(R Z2061 u120 120),Z3496,Z4092⟩⟩,⟨⟨Z288,(R u121 Z1271 121),(R (R Z2483 u108 108) u111 111),Z3897⟩,⟨Z520,(R u30 Z1511 30),Z2677,Z3975⟩,⟨Z780,Z1845,(R (R (R Z3102 u108 108) u122 122) u123 123),Z4040⟩,⟨(R Z994 u28 28),(R (R Z2164 u108 108) u122 122),Z3601,Z4111⟩⟩,⟨⟨(R u7 Z340 7),(R Z1338 u122 122),(R Z2563 u58 58),Z3923⟩,⟨Z557,Z1559,Z2764,Z3991⟩,⟨(R u65 Z856 65),(R u101 Z1898 101),(R (R (R (R Z3260 u111 111) u123 123) u125 125) u128 128),Z4056⟩,⟨(R (R Z1075 u69 69) u117 117),(R u44 Z2230 44),Z3663,(R Z4131 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z4151,(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,(R u71 Z1169 71),Z2335,Z3821⟩,⟨(R u65 Z430 65),Z1424,Z2626,(R Z3945 u96 96)⟩,⟨(R Z646 u69 69),(R u101 (R u65 Z1698 65) 101),(R (R Z2856 u117 117) u120 120),Z4011⟩,⟨Z903,(R u101 (R u71 Z1988 71) 101),Z3390,(R Z4076 u96 96)⟩⟩,⟨⟨⟨Z155,(R Z4167 u63 63),Z155,Z155⟩,(R (R Z1233 u96 96) u120 120),Z2371,Z3860⟩,⟨Z479,(R (R Z1496 u94 94) u125 125),Z2657,Z3963⟩,⟨(R u7 Z722 7),(R Z1762 u66 66),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),Z4027⟩,⟨Z947,(R u121 Z2096 121),Z3510,Z4097⟩⟩,⟨⟨(R u7 Z315 7),(R u121 Z1279 121),(R (R Z2487 u108 108) u128 128),Z3903⟩,⟨Z526,(R u30 Z1515 30),Z2687,(R Z3979 u63 63)⟩,⟨Z795,(R Z1865 u108 108),(R u57 Z3111 57),Z4044⟩,⟨Z1011,(R (R Z2169 u108 108) u122 122),Z3613,Z4115⟩⟩,⟨⟨(R u71 Z364 71),Z1359,Z2577,Z3927⟩,⟨Z578,Z1590,Z2771,(R Z3995 u120 120)⟩,⟨Z868,(R u37 Z1908 37),Z3319,Z4060⟩,⟨Z1109,(R u44 Z2234 44),Z3691,Z4135⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4155,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u71 Z1175 71),Z2348,Z3826⟩,⟨Z444,Z1434,(R Z2641 u123 123),Z3951⟩,⟨Z679,Z1724,(R Z2884 u64 64),Z4015⟩,⟨(R Z913 u66 66),Z2025,Z3412,Z4080⟩⟩,⟨⟨Z184,(R u57 Z1244 57),Z2375,Z3866⟩,⟨(R Z488 u66 66),(R u30 Z1503 30),Z2662,Z3967⟩,⟨(R u71 Z742 71),Z1787,(R u57 Z3013 57),Z4031⟩,⟨Z956,(R u121 Z2109 121),Z3564,(R Z4101 u63 63)⟩⟩,⟨⟨(R u71 Z320 71),(R u30 Z1305 30),(R u57 Z2497 57),Z3908⟩,⟨Z540,(R u30 Z1519 30),(R Z2696 u120 120),Z3983⟩,⟨(R Z805 u96 96),(R Z1869 u108 108),(R (R Z3179 u58 58) u64 64),Z4048⟩,⟨Z1019,(R (R (R Z2219 u108 108) u111 111) u123 123),Z3617,Z4122⟩⟩,⟨⟨(R u71 Z368 71),(R Z1365 u28 28),(R Z2589 u122 122),(R Z3932 u120 120)⟩,⟨(R Z595 u108 108),Z1595,Z2799,Z3999⟩,⟨Z879,(R u101 Z1933 101),Z3328,(R Z4064 u63 63)⟩,⟨(R Z1123 u94 94),(R u44 Z2238 44),Z3763,(R Z4139 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4159,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1195,Z2361,Z3830⟩,⟨Z462,(R Z1441 u96 96),(R Z2646 u123 123),Z3955⟩,⟨Z689,Z1732,(R u57 Z2922 57),(R Z4019 u96 96)⟩,⟨Z917,Z2048,Z3470,Z4088⟩⟩,⟨⟨(R Z188 u66 66),(R u57 Z1251 57),Z2380,Z3876⟩,⟨Z496,(R u30 Z1507 30),Z2666,Z3971⟩,⟨Z768,Z1817,(R (R (R Z3074 u28 28) u58 58) u64 64),(R Z4035 u96 96)⟩,⟨Z966,(R Z2142 u58 58),Z3574,Z4106⟩⟩,⟨⟨(R u71 Z330 71),Z1322,(R u121 Z2529 121),Z3916⟩,⟨Z546,(R u30 Z1525 30),Z2753,Z3987⟩,⟨(R u65 Z840 65),(R u37 Z1880 37),(R (R (R Z3208 u94 94) u125 125) u128 128),Z4052⟩,⟨Z1054,(R u44 Z2226 44),Z3635,Z4127⟩⟩,⟨⟨Z387,Z1384,Z2594,(R Z3937 u63 63)⟩,⟨Z599,(R Z1603 u96 96),Z2806,Z4003⟩,⟨Z885,(R u101 Z1938 101),Z3351,(R Z4068 u96 96)⟩,⟨(R Z1128 u94 94),(R u44 Z2242 44),Z3780,(R Z4143 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z4148,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u71 Z1161 71),(R u101 Z2320 101),Z3792⟩,⟨(R u65 Z421 65),(R Z1393 u123 123),Z2619,Z3942⟩,⟨Z632,(R u37 (R u1 Z1672 1) 37),(R Z2832 u63 63),Z4008⟩,⟨Z897,(R u37 (R u7 Z1962 7) 37),Z3385,(R Z4073 u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4164 u63 63) u120 120),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1202,Z2368,Z3854⟩,⟨Z473,Z1485,Z2652,Z3960⟩,⟨(R Z703 u94 94),Z1755,(R u121 Z2942 121),Z4024⟩,⟨Z935,Z2064,Z3506,Z4093⟩⟩,⟨⟨Z293,(R u121 Z1274 121),(R (R (R Z2484 u108 108) u111 111) u128 128),Z3898⟩,⟨Z522,(R u30 Z1512 30),Z2681,(R Z3976 u120 120)⟩,⟨Z785,Z1847,(R (R (R Z3103 u108 108) u123 123) u128 128),Z4041⟩,⟨(R Z995 u28 28),(R (R Z2166 u108 108) u122 122),Z3602,Z4112⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z1339 u94 94) u122 122),(R Z2565 u58 58),Z3924⟩,⟨(R Z567 u28 28),Z1564,Z2766,Z3992⟩,⟨Z859,(R (R u101 (R Z1904 u69 69) 101) u117 117),(R (R (R Z3262 u111 111) u123 123) u128 128),Z4057⟩,⟨Z1076,(R u44 Z2231 44),Z3665,Z4132⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z4152 u63 63),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u71 Z1171 71),Z2341,Z3823⟩,⟨(R u65 Z431 65),Z1428,Z2627,Z3947⟩,⟨(R Z647 u69 69),(R u101 (R u65 Z1703 65) 101),(R Z2880 u64 64),Z4012⟩,⟨Z905,(R u101 (R u71 Z1997 71) 101),Z3401,(R Z4077 u96 96)⟩⟩,⟨⟨Z158,Z1235,Z2372,Z3861⟩,⟨Z482,(R (R Z1498 u94 94) u125 125),Z2658,Z3964⟩,⟨(R u71 Z733 71),(R Z1763 u66 66),(R u57 Z3001 57),Z4028⟩,⟨Z948,(R u121 Z2100 121),Z3512,Z4098⟩⟩,⟨⟨(R u7 Z316 7),(R u121 Z1280 121),Z2488,Z3904⟩,⟨Z529,(R u30 Z1516 30),Z2688,Z3980⟩,⟨Z797,(R Z1866 u108 108),(R u57 Z3112 57),Z4045⟩,⟨Z1014,Z2170,Z3614,Z4116⟩⟩,⟨⟨(R u71 Z365 71),(R Z1362 u28 28),Z2580,Z3928⟩,⟨Z584,Z1591,Z2796,Z3996⟩,⟨Z876,(R u37 Z1910 37),Z3321,(R Z4061 u120 120)⟩,⟨Z1112,(R u44 Z2235 44),Z3696,(R Z4136 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4156,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1182,Z2356,Z3827⟩,⟨Z450,Z1435,(R Z2642 u123 123),Z3952⟩,⟨Z682,Z1726,(R Z2885 u64 64),(R Z4016 u63 63)⟩,⟨(R Z914 u66 66),Z2028,Z3432,Z4083⟩⟩,⟨⟨Z185,(R u57 Z1245 57),Z2376,Z3868⟩,⟨(R Z490 u66 66),(R u30 Z1504 30),Z2663,Z3968⟩,⟨(R u71 Z745 71),Z1799,(R u57 Z3014 57),Z4032⟩,⟨Z958,Z2112,Z3568,(R Z4102 u63 63)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z1312 u28 28) u58 58),(R u57 Z2503 57),(R Z3909 u96 96)⟩,⟨Z541,(R u30 Z1520 30),(R Z2699 u120 120),(R Z3984 u96 96)⟩,⟨(R Z808 u96 96),(R Z1870 u108 108),(R (R (R Z3205 u122 122) u125 125) u128 128),(R Z4049 u63 63)⟩,⟨Z1020,(R (R Z2220 u108 108) u123 123),Z3619,(R Z4124 u120 120)⟩⟩,⟨⟨(R u71 Z369 71),(R Z1366 u28 28),(R Z2591 u122 122),Z3934⟩,⟨(R Z596 u108 108),Z1597,(R (R Z2800 u117 117) u120 120),Z4000⟩,⟨Z880,(R u101 Z1934 101),Z3331,(R Z4065 u96 96)⟩,⟨(R Z1124 u94 94),(R u44 Z2239 44),Z3775,Z4140⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4160,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1197,Z2362,Z3832⟩,⟨Z467,(R Z1442 u96 96),Z2647,(R Z3956 u120 120)⟩,⟨(R Z699 u94 94),Z1734,(R u57 Z2923 57),Z4020⟩,⟨Z919,Z2052,Z3471,Z4089⟩⟩,⟨⟨(R Z189 u66 66),(R u121 Z1265 121),Z2435,Z3877⟩,⟨Z499,(R u30 Z1508 30),Z2667,Z3972⟩,⟨Z770,Z1818,(R (R (R (R Z3099 u108 108) u122 122) u123 123) u128 128),Z4037⟩,⟨Z968,Z2148,Z3577,Z4107⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1328,(R Z2537 u117 117),Z3919⟩,⟨Z547,Z1553,Z2754,Z3988⟩,⟨(R u65 Z843 65),(R u37 (R Z1888 u5 5) 37),(R (R (R Z3209 u94 94) u122 122) u125 125),Z4053⟩,⟨Z1060,(R u44 Z2227 44),Z3644,Z4128⟩⟩,⟨⟨(R u1 Z389 1),(R Z1389 u123 123),Z2612,(R Z3938 u63 63)⟩,⟨Z626,(R Z1604 u96 96),Z2807,Z4004⟩,⟨Z891,(R u101 Z1939 101),Z3353,(R Z4069 u96 96)⟩,⟨(R u7 Z1137 7),(R u44 Z2243 44),Z3783,Z4144⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
