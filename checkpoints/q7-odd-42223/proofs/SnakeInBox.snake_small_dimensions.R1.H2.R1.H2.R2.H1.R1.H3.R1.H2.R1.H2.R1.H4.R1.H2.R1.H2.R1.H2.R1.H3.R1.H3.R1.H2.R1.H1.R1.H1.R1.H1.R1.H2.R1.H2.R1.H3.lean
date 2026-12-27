import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2478316 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 138550679928886) (lf 155653) (lf 155653)) (lf 6715398561535624495238) (lf 12544200349672429617172) (lf 3252619)) (node (node (lf 927837191354318982) (lf 138553498501216) (lf 927837191354318982) (lf 927837191354318982)) (lf 3288670225) (lf 121510330736797) (lf 3342663)) (node (lf 2214797335) (lf 139101174472861) (lf 130857454854310) (lf 3506557)) (node (lf 123708011454623) (lf 8412670172895966150788) (lf 1007715) (lf 10469531676))) (node (node (node (lf 10000343173) (lf 12885549120) (lf 10000343173) (lf 10000343173)) (lf 25841543503907) (lf 53332287348821) (lf 3244303)) (node (lf 1237139) (lf 1499283) (lf 8265145767599913156766) (lf 3227993)) (node (lf 10404369013426501148690) (lf 69823216705567) (lf 15638241449) (lf 12080021511)) (node (lf 11208532131) (lf 1044953874766004360) (lf 17181769944) (lf 11274936360))) (node (node (node (lf 1630343) (lf 15301640259) (lf 1630343) (lf 1630343)) (lf 97318390292645) (lf 14564368537) (lf 3440941)) (node (lf 99516339626131) (lf 4362526773) (lf 141302345474209) (lf 3506533)) (node (lf 8117414157133615890572) (lf 9371806279240076607646) (lf 7315497005) (lf 15301640199)) (node (lf 55528357404677) (lf 5167947789) (lf 141304224522429) (lf 116559775957036))) (node (node (node (lf 95118293082253) (lf 16913129596) (lf 95118293082253) (lf 95118293082253)) (lf 11879702695) (lf 53332555767885) (lf 3391803)) (node (lf 1237015) (lf 12550758555) (lf 13134568226422339960868) (lf 3457393)) (node (lf 14966579351) (lf 581699) (lf 110621361574202983892762670) (lf 13087473688)) (node (lf 125906229436549) (lf 1712209) (lf 140754603065534) (lf 123157382692916)))) (node (node (node (node (lf 1597573) (lf 13087752250) (lf 1597573) (lf 1597573)) (lf 26940786663461) (lf 118761551593620) (lf 3449251)) (node (node (lf 5436219409) (lf 139653278580836) (lf 5436219409) (lf 5436219409)) (lf 106114751783081) (lf 8265136760400524181660) (lf 3342667)) (node (lf 88520954912905) (lf 139100905906333) (lf 7047274597) (lf 3408255)) (node (lf 106113677893777) (lf 15503909063) (lf 8523800679) (lf 123155772080156))) (node (node (node (lf 11074117765) (lf 123158187999296) (lf 11074117765) (lf 11074117765)) (lf 58827831877675) (lf 1549287205854937112) (lf 3162391)) (node (lf 46732801122323) (lf 3557072917) (lf 53332690051153) (lf 3277151)) (node (lf 981886983952621714) (lf 106115691405495) (lf 109412288176133265261609002) (lf 12482723847)) (node (lf 29139809902627) (lf 12175328519692063703106) (lf 8389615675) (lf 123156577386536))) (node (node (node (lf 10268778629) (lf 16912449603) (lf 10268778629) (lf 10268778629)) (lf 103915728511117) (lf 1777817) (lf 3211569)) (node (lf 99516339658901) (lf 4362526745) (lf 6778806307) (lf 3424615)) (node (lf 4228112411) (lf 1441187619047604256) (lf 130307900350637) (lf 16912449543)) (node (lf 125905424130211) (lf 14832738501) (lf 1153060608667254972) (lf 126455380754476))) (node (node (node (lf 385031) (lf 123159530176596) (lf 385031) (lf 385031)) (lf 12819226791) (lf 53332555702301) (lf 3326271)) (node (lf 84022336846697872777953286) (lf 106115557187741) (lf 127558718357668) (lf 3424627)) (node (lf 18143888220177) (lf 1630403) (lf 7449976913) (lf 117657945423896)) (node (lf 56628003282983) (lf 1008921229322190992) (lf 141304359002305) (lf 139650057355316)))) (node (node (node (node (lf 1597603) (lf 117660227125306) (lf 1597603) (lf 1597603)) (lf 89464347790445215167578120) (lf 103367511432038939215151174) (lf 3178761)) (node (lf 11879587985) (lf 797232803100295312) (lf 1826911) (lf 3424597)) (node (lf 972865490711134344) (lf 35738356244527) (lf 15638257893) (lf 3539327)) (node (lf 123708011454617) (lf 14564237449) (lf 7986798647) (lf 139648446742556))) (node (node (node (lf 7231862348606289805445) (lf 139650862661696) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 102816082665643) (lf 15101272279) (lf 3490079)) (node (lf 46732801155093) (lf 103366241058964) (lf 53332555735073) (lf 3408225)) (node (lf 88521223397525) (lf 106115691372719) (lf 8389501035) (lf 1597575)) (node (lf 55528894275619) (lf 1794243) (lf 8255266875) (lf 139649252048936))) (node (node (node (lf 11342585993) (lf 14228774996) (lf 11342585993) (lf 11342585993)) (lf 1433647) (lf 14967087323) (lf 3473717)) (node (lf 117110136316053) (lf 3557105689) (lf 57731139264581) (lf 3359083)) (node (lf 6375858207) (lf 141300197728417) (lf 139104127393965) (lf 85772107743256)) (node (lf 99517413531813) (lf 663631) (lf 14093884496544902529118) (lf 102266661453876))) (node (node (node (lf 9961593105864873607174) (lf 139652204838996) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 3288719405) (lf 68725718491165) (lf 3440961)) (node (lf 118208171548823) (lf 139100906021045) (lf 57731273482311) (lf 3449251)) (node (lf 53328528744465) (lf 11953868503918561476612) (lf 1657385143260479568) (lf 138548666662936)) (node (lf 56628540203047) (lf 6107619411) (lf 17249050849) (lf 13087719478)))) (node (node (node (node (lf 1409392645) (lf 138550948364346) (lf 1409392645) (lf 1409392645)) (lf 1044931881915957412) (lf 122060287959190) (lf 3293453)) (node (lf 1204243) (lf 1482915) (lf 53332690001951) (lf 3359063)) (node (lf 32437539397651) (lf 69823350956079) (lf 15638257833) (lf 10470088732)) (node (lf 1335331) (lf 972891882010476680) (lf 2097384) (lf 102265856147496))) (node (node (node (lf 581639) (lf 14362001475) (lf 581639) (lf 581639)) (lf 11068532859376786292772) (lf 15101272277) (lf 3522857)) (node (lf 83417800140907063963435012) (lf 3691307031) (lf 12986944728738332016672) (lf 3375461)) (node (lf 121508719763613) (lf 140200686117023) (lf 7315693645) (lf 14362001415)) (node (lf 55528894308389) (lf 5436448837) (lf 208915598884972) (lf 105564659515436))) (node (node (node (lf 24740957888517) (lf 15302516836) (lf 24740957888517) (lf 24740957888517)) (lf 3154468903) (lf 53332555817045) (lf 3473719)) (node (lf 117110136283269) (lf 1531963) (lf 13134568226422340206660) (lf 3342703)) (node (lf 14966595743) (lf 1153027620231151776) (lf 8523735147) (lf 100065759117336)) (node (lf 125906229469349) (lf 1712335) (lf 14093884494345342271550) (lf 12080242740))) (node (node (node (lf 1302663) (lf 138552827412566) (lf 1302663) (lf 1302663)) (lf 3288703017) (lf 121510733455517) (lf 3178821)) (node (lf 7896026205551422750854) (lf 106115557138589) (lf 108203214755541699262988326) (lf 3391869)) (node (lf 88521357631641) (lf 15369674949) (lf 1657384043480219696) (lf 98966515908636)) (node (lf 127004935774371) (lf 12544200349672429731908) (lf 1157564759124213952) (lf 117659958689846))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 139650191573046) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8486285992611741450374) (lf 121510599237781) (lf 3293443)) (node (node (lf 3288473613) (lf 139653010145376) (lf 3288473613) (lf 3288473613)) (lf 4362477585) (lf 139103053717661) (lf 3162443)) (node (lf 2214797333) (lf 103915996946589) (lf 127558852591782) (lf 3539325)) (node (lf 88521223381137) (lf 1630279) (lf 1007699) (lf 13087506460))) (node (node (node (lf 11074084997) (lf 13893107776) (lf 11074084997) (lf 11074084997)) (lf 32438747504683) (lf 48934106603545) (lf 3260687)) (node (lf 1220629) (lf 1532067) (lf 9371954918371161129118) (lf 3359067)) (node (lf 102815008792731) (lf 69823216672815) (lf 1908905) (lf 12080701492)) (node (lf 1351843) (lf 647245) (lf 8523849851) (lf 13892911144))) (node (node (node (lf 1122313) (lf 15302418532) (lf 1122313) (lf 1122313)) (lf 97318390292621) (lf 1843417) (lf 3457325)) (node (lf 117108525670547) (lf 3691421737) (lf 9445746397715736690848) (lf 3539301)) (node (lf 2214846487) (lf 1581121) (lf 68726792429613) (lf 15301927012)) (node (lf 55528894275589) (lf 100344827939109294114897932) (lf 140754468831420) (lf 117659287601196))) (node (node (node (lf 95118293049477) (lf 17046683727) (lf 95118293049477) (lf 95118293049477)) (lf 12819243183) (lf 68725987057749) (lf 3473723)) (node (lf 47832447000599) (lf 855787295844155546) (lf 130307766132901) (lf 3482023)) (node (lf 14966841503) (lf 680003) (lf 140203773452463) (lf 10201194520)) (node (lf 8412490009117514285188) (lf 6510223437) (lf 140754602934462) (lf 125356405981236)))) (node (node (node (node (lf 1204359) (lf 12482895930) (lf 1204359) (lf 1204359)) (lf 2751782949) (lf 120960574849172) (lf 3482023)) (node (node (lf 11879456909) (lf 138553901154406) (lf 11879456909) (lf 11879456909)) (lf 106114751766697) (lf 9298167940976811344028) (lf 3490125)) (node (lf 720660063086346376) (lf 9298023808194401632412) (lf 57731273498665) (lf 3441023)) (node (lf 123708011454621) (lf 8486466157489704943750) (lf 8523800663) (lf 125354795368476))) (node (node (node (lf 11074183301) (lf 125357211287616) (lf 11074183301) (lf 11074183301)) (lf 58827831861283) (lf 14564384981) (lf 3408153)) (node (lf 29139004497941) (lf 169328347742228) (lf 53332690018385) (lf 3318163)) (node (lf 1286173) (lf 106115691405487) (lf 16040960235) (lf 12483354682)) (node (lf 55528088969251) (lf 1679555) (lf 8523833451) (lf 125355600674856))) (node (node (node (lf 11342520453) (lf 16913031292) (lf 11342520453) (lf 11342520453)) (lf 6936768500368374268044) (lf 1794139) (lf 3260721)) (node (lf 117108525703317) (lf 3691323417) (lf 7181492323) (lf 3457383)) (node (lf 6375596059) (lf 141300197744817) (lf 139104127639725) (lf 16912539772)) (node (lf 99517413499043) (lf 15906480325) (lf 2089087) (lf 138550008840236))) (node (node (node (lf 385055) (lf 125358553464916) (lf 385055) (lf 385055)) (lf 16040452263) (lf 68725987057693) (lf 3350935)) (node (lf 100615582834835) (lf 139101174472891) (lf 129757741613220) (lf 3473779)) (node (lf 53328528777241) (lf 1613893) (lf 7449976881) (lf 123155503644696)) (node (lf 56628540153895) (lf 5839167571) (lf 17249067233) (lf 102266795671606)))) (node (node (node (node (lf 873787397950718084) (lf 123157785346106) (lf 873787397950718084) (lf 873787397950718084)) (lf 97318121824393) (lf 103367511432038939215151126) (lf 3178765)) (node (lf 14027071633) (lf 864788446912544912) (lf 53332690034775) (lf 3473749)) (node (lf 972865490711117960) (lf 35738356244511) (lf 15638257893) (lf 10200743943)) (node (lf 123708011454609) (lf 15637979273) (lf 7986667575) (lf 94569274638376))) (node (node (node (lf 73735) (lf 1695939) (lf 73735) (lf 73735)) (lf 129205167038635) (lf 1777879) (lf 3178785)) (node (lf 29139004465157) (lf 1499191) (lf 12986944728738600517712) (lf 3440993)) (node (lf 88521223397517) (lf 106115691372703) (lf 68726792478821) (lf 1695879)) (node (lf 29140078370853) (lf 1925315) (lf 8255135803) (lf 98967589650476))) (node (node (node (lf 11342651529) (lf 14362001487) (lf 11342651529) (lf 11342651529)) (lf 3288719399) (lf 14832853147) (lf 3506485)) (node (lf 99516339626117) (lf 4362412057) (lf 59930162520133) (lf 3457387)) (node (lf 86441664369572614550798358) (lf 141300197630113) (lf 1067481769849749676) (lf 92369177608216)) (node (lf 95119098552453) (lf 647239) (lf 14093884496544902529086) (lf 105565196386356))) (node (node (node (lf 1187975) (lf 123159664394326) (lf 1187975) (lf 1187975)) (lf 3288719401) (lf 139103322218715) (lf 3473729)) (node (lf 118209782161559) (lf 103916399599773) (lf 108203214782563847118798918) (lf 3187075)) (node (lf 53330676293657) (lf 11953940561512599404548) (lf 1657385143260479536) (lf 139648178307096)) (node (lf 88858040197222780681601030) (lf 5839151123) (lf 17249050817) (lf 12214460470)))) (node (node (node (node (lf 4630618117) (lf 139650460008506) (lf 4630618117) (lf 4630618117)) (lf 1044928033423917192) (lf 118761685827734) (lf 3326221)) (node (lf 10134659219) (lf 1482899) (lf 69825498701855) (lf 3408215)) (node (lf 50029725442067) (lf 69823350956063) (lf 15638257833) (lf 11274616839)) (node (lf 2617548835) (lf 1044949476048404616) (lf 2097368) (lf 105564391079976))) (node (node (node (lf 1122439) (lf 14362894422) (lf 1122439) (lf 1122439)) (lf 90673421184014633310388236) (lf 15101272277) (lf 3195179)) (node (lf 86321931657363) (lf 11437512784544503480342) (lf 12986944727638820388896) (lf 3391845)) (node (lf 6936696433977169445004) (lf 140200551866551) (lf 7315693613) (lf 14362402902)) (node (lf 55528088969221) (lf 6241787981) (lf 208915598884956) (lf 13087637548))) (node (node (node (lf 42334217805837) (lf 15435874383) (lf 42334217805837) (lf 42334217805837)) (lf 7449468971) (lf 68725987057755) (lf 3227961)) (node (lf 7822122132367603810436) (lf 1414197357364863018) (lf 13134568226422340206628) (lf 3375473)) (node (lf 10671579287) (lf 1153027620231053472) (lf 8523735143) (lf 102264782405656)) (node (lf 125905424130181) (lf 1695943) (lf 141304358887615) (lf 13893009460))) (node (node (node (lf 1433735) (lf 139652339056726) (lf 1433735) (lf 1433735)) (lf 4362477613) (lf 139103053766813) (lf 3227973)) (node (lf 1253401) (lf 139101174472885) (lf 108203214782563847118569510) (lf 3416479)) (node (lf 106113677910173) (lf 14295801989) (lf 1007735) (lf 100066027552796)) (node (lf 100617059377319) (lf 12544200349672429731860) (lf 3187075) (lf 123157516910646))))) (node (node (node (node (node (lf 1106053) (lf 105565599039546) (lf 1106053) (lf 1106053)) (lf 8486322024707295297670) (lf 120960776315076) (lf 3326211)) (node (node (lf 5435957261) (lf 126459138850916) (lf 5435957261) (lf 5435957261)) (lf 91880723694654925561987088) (lf 139103053652125) (lf 3195211)) (node (lf 84628054144109948558278664) (lf 139100905971885) (lf 130857387475110) (lf 3359103)) (node (lf 106113677893785) (lf 12027664488512300269574) (lf 811091) (lf 116558702215196))) (node (node (node (lf 13221568645) (lf 116561118134336) (lf 13221568645) (lf 13221568645)) (lf 32438613270563) (lf 53332287348761) (lf 3326223)) (node (lf 46730922074131) (lf 1532051) (lf 1843297) (lf 3490139)) (node (lf 102814874558611) (lf 69823216672799) (lf 7449976939) (lf 12214255623)) (node (lf 1368227) (lf 745551) (lf 8389615723) (lf 116559507521576))) (node (node (node (lf 9740061023700435124228) (lf 15435874371) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 97318390243469) (lf 15101272217) (lf 3522861)) (node (lf 117110136283283) (lf 3691421721) (lf 6913040483) (lf 3359079)) (node (lf 4228128799) (lf 4362592305) (lf 59930162339885) (lf 15435874311)) (node (lf 95119098552483) (lf 14027432133) (lf 140754468700348) (lf 123156845821996))) (node (node (node (lf 112711552966797) (lf 17047347326) (lf 112711552966797) (lf 112711552966797)) (lf 16040468655) (lf 53332555767837) (lf 3522875)) (node (lf 47832446984211) (lf 106115557187765) (lf 129757943210180) (lf 3359091)) (node (lf 1318945) (lf 811075) (lf 1076488969238724782) (lf 13892780056)) (node (lf 1368103) (lf 5436448785) (lf 140203706269886) (lf 126455917625396)))) (node (node (node (node (lf 1335431) (lf 13893058618) (lf 1335431) (lf 1335431)) (lf 3288670247) (lf 990910679573102740) (lf 3514795)) (node (node (lf 11879456905) (lf 139653412798566) (lf 11879456905) (lf 11879456905)) (lf 106114751766673) (lf 9298167940976811278492) (lf 3375445)) (node (lf 972865490711134356) (lf 1564735) (lf 7047274537) (lf 3473791)) (node (lf 106113677861009) (lf 14564253833) (lf 8523800631) (lf 126454307012636))) (node (node (node (lf 13221666949) (lf 126456722931776) (lf 13221666949) (lf 13221666949)) (lf 10994736874783114616866) (lf 14564384981) (lf 3326235)) (node (lf 46731190542357) (lf 12685058213) (lf 53332689952801) (lf 3342687)) (node (lf 10478164982626875818004) (lf 106115691405471) (lf 1941613) (lf 12885426183)) (node (lf 29140078338083) (lf 1794253) (lf 8523833435) (lf 126455112319016))) (node (node (node (lf 92919001391241) (lf 17047249022) (lf 92919001391241) (lf 92919001391241)) (lf 8707709976289488486540) (lf 8255152219) (lf 3375413)) (node (lf 99516071190661) (lf 4362510377) (lf 6913024035) (lf 3506535)) (node (lf 4228112407) (lf 141300197744801) (lf 139104127590573) (lf 17046683655)) (node (lf 125905692565667) (lf 15906611405) (lf 69827243663455) (lf 139649520484396))) (node (node (node (lf 647199) (lf 126458065109076) (lf 647199) (lf 647199)) (lf 16040583343) (lf 68725718556749) (lf 3375425)) (node (lf 118207768879251) (lf 103916399665325) (lf 1062977070777794724) (lf 3539315)) (node (lf 53328528777233) (lf 55531042086981) (lf 7449747505) (lf 125354526933016)) (node (lf 56628003266595) (lf 6107603027) (lf 17249067201) (lf 105565330604086)))) (node (node (node (node (lf 1089541) (lf 125356808634426) (lf 1089541) (lf 1089541)) (lf 97318121808009) (lf 103367511405016791359471638) (lf 3195149)) (node (lf 14027202705) (lf 1499317) (lf 69825498701915) (lf 3490133)) (node (lf 1269787) (lf 69823350956091) (lf 128108608659625) (lf 10201653272)) (node (lf 8264866511433774596240) (lf 15638077577) (lf 17248887001) (lf 98967321215016))) (node (node (node (lf 188423) (lf 14227767363) (lf 188423) (lf 188423)) (lf 1417261) (lf 14564384921) (lf 3211559)) (node (lf 46732801187861) (lf 4228309031) (lf 12986944728738600517664) (lf 3490145)) (node (lf 121506840682651) (lf 140200686117047) (lf 59930565189677) (lf 14227767303)) (node (lf 55528357437477) (lf 1925339) (lf 2072701) (lf 100067101294636))) (node (node (node (lf 6198790635083801870468) (lf 15033172047) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 4228259887) (lf 122060556427418) (lf 3522869)) (node (lf 117108525670533) (lf 1405158271735988264) (lf 55531981545509) (lf 3211631)) (node (lf 10805829783) (lf 869299194305052832) (lf 1957999) (lf 94568200896536)) (node (lf 125905692598437) (lf 778319) (lf 14093884496544902398014) (lf 12080144436))) (node (node (node (lf 1302673) (lf 125358687682646) (lf 1302673) (lf 1302673)) (lf 4362477615) (lf 123709890977949) (lf 3522881)) (node (lf 6715326495144419672198) (lf 139100906021037) (lf 108203214782563847118798886) (lf 3219847)) (node (lf 53330676293649) (lf 14295867589) (lf 1657385143260282928) (lf 92369446043676)) (node (lf 96218610196643) (lf 1744981) (lf 141304224555201) (lf 13893025846)))) (node (node (node (node (lf 4630683653) (lf 12885450816) (lf 4630683653) (lf 4630683653)) (lf 1044931881915957384) (lf 999917878962077846) (lf 3162383)) (node (lf 1220755) (lf 1532087) (lf 69825364418591) (lf 3424599)) (node (lf 50031738724379) (lf 69823216705591) (lf 1908965) (lf 11275395112)) (node (lf 2885984291) (lf 1044953874094915720) (lf 1900760) (lf 11274838056))) (node (node (node (lf 1237127) (lf 15033172035) (lf 1237127) (lf 1237127)) (lf 11068532859376786292748) (lf 1777877) (lf 3244331)) (node (lf 99516071190675) (lf 12282290327) (lf 123710025212121) (lf 3424613)) (node (lf 8117414157133615939732) (lf 140200551833759) (lf 8389501005) (lf 15033171975)) (node (lf 29140078338053) (lf 5436448781) (lf 1711436586065690716) (lf 11543371820))) (node (node (node (lf 9887797112474236461060) (lf 15436734566) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 4228243495) (lf 68725718605909) (lf 3277113)) (node (lf 7822230218758660702340) (lf 1414197357364863002) (lf 13134550210374361710628) (lf 3408241)) (node (lf 12819095707) (lf 1153027620096835744) (lf 7449927727) (lf 105563317338136)) (node (lf 99517413499013) (lf 1827023) (lf 141304358756543) (lf 116560312827956))) (node (node (node (lf 1433759) (lf 125359358771296) (lf 1433759) (lf 1433759)) (lf 3288702993) (lf 123709890863261) (lf 3211591)) (node (lf 18143619768341) (lf 106115557073053) (lf 108203214782563297027211302) (lf 3441021)) (node (lf 106113677910169) (lf 15369543813) (lf 974947) (lf 102265050841116)) (node (lf 127005338443943) (lf 12544182333624451366932) (lf 3195139) (lf 125356540198966))))) (node (node (node (node (node (lf 1335429) (lf 12482797626) (lf 1335429) (lf 1335429)) (lf 1384489) (lf 120960776315028) (lf 3350935)) (node (node (lf 5436088337) (lf 138553766936676) (lf 5436088337) (lf 5436088337)) (lf 106114751783085) (lf 9298167940976811344076) (lf 3244363)) (node (lf 84122774184073) (lf 139100905971869) (lf 1908841) (lf 3383707)) (node (lf 123705863938201) (lf 12027736546106338197510) (lf 1666398940256026706) (lf 117658213859356))) (node (node (node (lf 10000375941) (lf 117660629778496) (lf 10000375941) (lf 10000375941)) (lf 58826892337187) (lf 53332287332377) (lf 3195157)) (node (lf 29139004465171) (lf 1482805) (lf 53332690051161) (lf 3211615)) (node (lf 120409073885339) (lf 96111964126363120197550110) (lf 7449960547) (lf 12214919222)) (node (lf 1351717) (lf 876623) (lf 8389615707) (lf 117659019165736))) (node (node (node (lf 92919001325701) (lf 15436636262) (lf 92919001325701) (lf 92919001325701)) (lf 130304007577765) (lf 15101272217) (lf 3178801)) (node (lf 86321931657349) (lf 4362526761) (lf 7181475939) (lf 3408231)) (node (lf 6375612447) (lf 4362477601) (lf 139104127639781) (lf 15436144742)) (node (lf 99517145063587) (lf 15906513101) (lf 139104060407996) (lf 125355869110316))) (node (node (node (lf 647185) (lf 117661971955796) (lf 647185) (lf 647185)) (lf 11745452199) (lf 68725987057741) (lf 3277119)) (node (lf 47832447049751) (lf 106115557187757) (lf 129757943210148) (lf 3391859)) (node (lf 18144022470681) (lf 1614019) (lf 1144045712696787118) (lf 116558433779736)) (node (lf 56627600613411) (lf 6510223377) (lf 17249067261) (lf 138550545711156)))) (node (node (node (node (lf 1597587) (lf 116560715481146) (lf 1597587) (lf 1597587)) (lf 3288670245) (lf 1761367) (lf 3547567)) (node (node (lf 14026940553) (lf 139654889193596) (lf 14026940553) (lf 14026940553)) (lf 106114751733905) (lf 9298167940976408625308) (lf 3391829)) (node (lf 972861642219094152) (lf 35738356244535) (lf 7047258153) (lf 3506559)) (node (lf 123705863905425) (lf 15637995657) (lf 7986798679) (lf 138548935098396))) (node (node (node (lf 13221798021) (lf 138551351017536) (lf 13221798021) (lf 13221798021)) (lf 10994736881380318601250) (lf 119311441764505) (lf 3522845)) (node (lf 46730922074117) (lf 12148056213) (lf 53332555800657) (lf 3375457)) (node (lf 10478164982626875768844) (lf 140200686117051) (lf 7315742821) (lf 12886007872)) (node (lf 55528357404707) (lf 1925325) (lf 8523833403) (lf 138549740404776))) (node (node (node (lf 10268844169) (lf 14227767375) (lf 10268844169) (lf 10268844169)) (lf 8707709976289488437388) (lf 104576584825608357357961242) (lf 3424565)) (node (lf 117108257235077) (lf 4362510361) (lf 1876069) (lf 3539303)) (node (lf 6375596055) (lf 141300197728433) (lf 130307497500845) (lf 17046757502)) (node (lf 125906229436579) (lf 14832738445) (lf 69826438225983) (lf 100067638165556))) (node (node (node (lf 647215) (lf 138552693194836) (lf 647215) (lf 647215)) (lf 1450033) (lf 68725718556701) (lf 3408193)) (node (lf 100615985504407) (lf 103916399665309) (lf 1892455) (lf 3252619)) (node (lf 53330676293661) (lf 55531042021381) (lf 7315529777) (lf 126454038577176)) (node (lf 56628540137507) (lf 5704933395) (lf 141304358772929) (lf 12214362166)))) (node (node (node (node (lf 4630585349) (lf 126456320278586) (lf 4630585349) (lf 4630585349)) (lf 792726454291169416) (lf 122060287959238) (lf 3244301)) (node (lf 7674638256168252833928) (lf 1532085) (lf 69825498701911) (lf 3539285)) (node (lf 32437673631771) (lf 69823350956087) (lf 1908967) (lf 10469212167)) (node (lf 8265006124671624773776) (lf 1044953874766020804) (lf 17181769944) (lf 100066832859176))) (node (node (node (lf 319495) (lf 14228676692) (lf 319495) (lf 319495)) (lf 26941055131685) (lf 14564384921) (lf 3227943)) (node (lf 46732801122309) (lf 4228309015) (lf 12986944728738600452128) (lf 3514795)) (node (lf 121506840682645) (lf 140200686117039) (lf 8389501029) (lf 14228185172)) (node (lf 29139809902597) (lf 1053962173398220994) (lf 1711436586065690716) (lf 102266124582956))) (node (node (node (lf 24740957921293) (lf 15301640271) (lf 24740957921293) (lf 24740957921293)) (lf 7449485359) (lf 1810525) (lf 3424567)) (node (lf 117110136348821) (lf 1405158271735889944) (lf 59930162274341) (lf 3285391)) (node (lf 12819112095) (lf 1153027620231151792) (lf 7449960551) (lf 98966247473176)) (node (lf 99517145063557) (lf 909391) (lf 14093884496544365527102) (lf 13087703092))) (node (node (node (lf 1433745) (lf 126458199326806) (lf 1433745) (lf 1433745)) (lf 26941055115281) (lf 139103053766869) (lf 3547567)) (node (lf 7895918115861830975622) (lf 106115557138605) (lf 108202919607636519910162470) (lf 3375485)) (node (lf 87045020344130017658339344) (lf 15369609413) (lf 1657385142991847472) (lf 94568469331996)) (node (lf 100616656707747) (lf 48933972254741) (lf 17248821441) (lf 116560447045686)))) (node (node (node (node (lf 4630814725) (lf 13087801408) (lf 4630814725) (lf 4630814725)) (lf 1044931881915941000) (lf 1777753) (lf 3211535)) (node (lf 10403111059) (lf 1499299) (lf 105784551419033653416149022) (lf 3490135)) (node (lf 50031738707987) (lf 69823216705583) (lf 15638241449) (lf 11543830572)) (node (lf 2886000675) (lf 1044953874766020744) (lf 17181769944) (lf 13087604776))) (node (node (node (lf 1368199) (lf 15033983072) (lf 1368199) (lf 1368199)) (lf 11068532859376786243596) (lf 14564368537) (lf 3309867)) (node (lf 117108257235091) (lf 104465886920854) (lf 123709890961569) (lf 3457381)) (node (lf 8117414157133615939724) (lf 9371810785588751483038) (lf 8389500973) (lf 15033491552)) (node (lf 55528894341157) (lf 6241755205) (lf 208915598770268) (lf 13892943916))) (node (node (node (lf 9887797121270329483268) (lf 16912449615) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 7449600047) (lf 68725718605853) (lf 3359035)) (node (lf 7822230220957683957892) (lf 1414197357163397146) (lf 13134568224772871192612) (lf 3441009)) (node (lf 12819095703) (lf 565315) (lf 8523735087) (lf 10201096216)) (node (lf 125906229502117) (lf 1958095) (lf 140754603065566) (lf 117659824472116))) (node (node (node (lf 1695919) (lf 126458870415456) (lf 1695919) (lf 1695919)) (lf 4362477609) (lf 139103053717709) (lf 3227975)) (node (lf 1677910037) (lf 139101174472877) (lf 130857454854342) (lf 3473789)) (node (lf 123705863954585) (lf 125908377182341) (lf 974931) (lf 105563585773596)) (node (lf 127005875314855) (lf 12544200348022960848916) (lf 3227907) (lf 126456051843126))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x224616082c90ead 0x11a61f184690975 0x7c60f8855d09e9 0x191a1d9c3b30025) (w 0x16e2323c61d0de6 0x182432748938b52 0x225e17d85c2912b 0xea42ff86ef0d0d)) (q (w 0x1bec34748998006 0x19d630786749137 0x194444ec6e30d7d 0xc30085fe913f) (w 0x17c08c86170bff 0x187a300c12f025a 0xc03885fd0dea 0x16408c81170c2f))) (q (q (w 0x1b12450c12f025a 0x229635c88a38e0e 0x1be2453c4410b35 0x22ae33788a98df6) (w 0x1bf2306c60d0d29 0x64c04048ad912a 0x11ac25a48af8302 0x1c430386249163)) (q (w 0x93a312c6810c0f 0x1bcc30848b380c2 0x11603880450c3a 0x202308c6e50b0d) (w 0x11bc2dd418f831e 0x22de3068652916b 0x1b9445cc7070ded 0x1952372c5870b76)))) (q (q (q (w 0x1c1c33646558c1e 0x22f6378869c9177 0x1bc432b48bf8e16 0x230624b84b48caf) (w 0x230e36486f10e15 0x1ae4462c7070e09 0x23260b78348918f 0x232e232816f0969)) (q (w 0x1c12364c6f10d91 0x231436d47059176 0x23362b985d11177 0x1ac2467c8a90db9) (w 0x1be637c88d18df6 0x11042ce48d3896a 0x1ad635b86b491ab 0x1a1246bc5110b31))) (q (q (w 0x1c41d4861f0dea 0x236e2ae855711b3 0x1b6a46ec31d0ba9 0x10b42cd48df8e0e) (w 0x238e46286ae91c3 0x1bcc31448e58ba2 0x1c141a446298cf2 0x239e28f85a08e0b)) (q (w 0x21c2474c4490b41 0x43a475c8690bd6 0x17cc3f348ed81a2 0x112447648ef8fa6) (w 0x11140c8811091db 0x23ce28e85a091e3 0x2026404872b0025 0x20235ec6f10d79))))) (q (q (q (q (w 0x168247ac73710a2 0x17c42d048f78be6 0x4a47dc44311f3 0x148c2d04837906e) (w 0x23f6291821a8b43 0x167231dc6f50c75 0x234434748ff8a3a 0x234620f859c8d1f)) (q (w 0x23fa480c3890a05 0xfac1fe49038892 0x241e224859c920b 0x1aca484c46b025d) (w 0xf141c0490b8c12 0x1672486c39f073a 0x2446224890f8a46 0x1aea489c449021d))) (q (q (w 0x245636e86bb8df6 0x190a48bc2890101 0x18ba321c6ff0dc6 0x112447b460f8c1e) (w 0xf641ed839e8c5f 0x246635b870091ef 0x7ec48dc331057d 0x1afc3718692923b)) (q (w 0xcb61968080923f 0x24861b383690739 0xcd42f049238026 0xe741ba83e8924b) (w 0x7d410b4927873e 0x24a61bc84e883eb 0x1dc4495c5f30b31 0x24be21e859c925b)))) (q (q (q (w 0x1b8c37f49318a46 0x8fc32185b89267 0x249e493890c8c87 0x16e249ac5a90b75) (w 0x106a49bc5a30a86 0xddc1f449398712 0x24ee47b839d073e 0x166a47cc44711f1)) (q (w 0xa8c009493d8be6 0x22dc155493f854a 0x2506065810e916f 0x10cc1fe83eb0ed1) (w 0x179c2cb4943883e 0x25062208940928b 0x12ea362c8df0d89 0x68410f48df88c6))) (q (q (w 0xce404041a1843a 0x231437b4947866e 0x16724a5c5d51293 0x253e291894d8886) (w 0x17524a8c52311d1 0xcac1964953892e 0x255632a82aa865b 0xea24abc5e70b89)) (q (w 0x148c49546858d0a 0x256e2f485c292b3 0x13924aec55b0ae1 0x9a410e495f86f2) (w 0x1a46378869092c3 0x22ac1a449638dfa 0x16a418788ab8b76 0x9ac132821c92cb)))))) (q (q (q (q (q (w 0x6140c3882892cf 0x25ae2d782da92d3 0x175e2ec857b0bad 0x13622ecc3eb0825) (w 0x16e2292c5250a4e 0x16e2293c2ab115a 0x146c1c548ad8b46 0x25be1f3857892db)) (q (w 0x131426d49718506 0x156c24b85d692e7 0x17ec34183a892eb 0x24413280808bf7) (w 0x25de067840884cb 0x13a245cc8b90cbd 0xbec2e2497983b6 0x256e17d895a92f7))) (q (q (w 0x2460ac80910101 0x147c4bec1db0435 0x188c36b866692ff 0x1a6638386988ccf) (w 0x17434186f30c25 0x1a0e1f183e70752 0x260626d85810b71 0x118c2ea89490b75)) (q (w 0x260e2c585a3092e 0xc742c6894b0b71 0x5fc0c7494b8b52 0x16f42c084da82ff) (w 0x182c37e86bf031f 0x182632786510c12 0xff2305c37d09d1 0x17cc2e4464f8162)))) (q (q (q (w 0x111c2cd45c985fe 0x23ce22188f2930b 0x26124c3c4370b35 0x11242cd49898be2) (w 0x2636219859a9317 0x263e262853b09b5 0x106a4c8c2d10f61 0x1a1c1d4499381e6)) (q (w 0x26561c185028d0f 0xd224cbc5f11105 0x17c42cd49998cea 0x2676079810e9337) (w 0x165a4cfc4430b35 0x227c15549a18a2e 0x268e26284f2913f 0x1c24d2c43d0809))) (q (q (w 0xb3c418461f8c3e 0x26a621d859a934f 0x166a4d5c5370b71 0x1afa4d6c43b0bee) (w 0x191c03846bf9266 0xa1c0404647850a 0x233c2bc4933851a 0x166a4d8c5b9135f)) (q (w 0x26d62fb89b38862 0x16f44dbc96307f5 0x26ee2c183fa9373 0x22624dec46307f5) (w 0xe724dfc4cb099a 0x2706224852300a6 0xac24e1c6bf09b5 0x258c2dd49c585f2))))) (q (q (q (q (w 0x120c20349c7937a 0x272e2fc859a9393 0x16ea1d4c6890751 0x27362d4868988d6) (w 0x200a4e7c28b06ad 0x200a4e8c87b0b26 0x1a724e9c88d0b22 0x104c25a869d9216)) (q (w 0xe82485c0e302d6 0x2756224852300a6 0x19ea4ebc0530439 0x168c2ea467b8dde) (w 0x276e248841893b3 0x25f2395c72b0101 0xeb4245497d8096 0x158c280448b891e))) (q (q (w 0xfac20a41fd83fa 0x1a5448c85be882b 0x1a560798110891f 0x1eaa48bc28f122d) (w 0xe5a48cc1bf0366 0xcc404049dd86d6 0xac06f49df8666 0x27761c189dc81bf)) (q (w 0x10624f0c3eb07f5 0xd9c1c049e381da 0x206c24b88108703 0x18c49f49e59026) (w 0x1f1a49fc4530276 0x1b5c31149e78372 0x199e33380708c47 0x10724f4c5fb0cf1)))) (q (q (q (w 0x168c2dd49eb8712 0x27be2ad881693db 0xd0603b80750681 0x5dc30e86f30c65) (w 0x1b5c325417780e2 0x192e29585de8c67 0x16ea36bc80d0e55 0xf3c126472b936e)) (q (w 0x11442f143cf879a 0x27c62488416901b 0x197a308c7070c21 0x19dc332465f8e0e) (w 0x17f62fe80028ccb 0xc9a4f9c4d50c9d 0x15cc0a882810cce 0x174c2b982730ba2))) (q (q (w 0x188e31180708ccf 0x27d61f580e30825 0x16ea4fbc38909fd 0x131427a49f99376) (w 0xe2a4fec55b13f7 0xf74250438b86d2 0x159e1ef85668943 0x812251c3dd0945)) (q (w 0xfc1004205807e 0x15961ef85648403 0x3d2101c03f0405 0xf407c40f5807a) (w 0x3de01e80f681f3 0x1521ecc3d907d1 0xf7404840558076 0x9961ef82648123))))))) (q (q (q (q (q (q (w 0xe1a1c2c0390709 0xd7c1b843878072 0xf761ea849e86e3 0xdca1f4c3d70ac1) (w 0xd4074437386be 0x7ce01b81f281d3 0x7c224fc36912d9 0x108c4fa41f18b22)) (q (w 0x11601980448ac3 0x26fa486c9211219 0x11244a1496d86ca 0x1a0e1e886829287) (w 0x249a49fc3b1127d 0x181400149219242 0xe30180028c0b 0x1c2301c62100e1))) (q (q (w 0x18c40a940718c3a 0xf0e34583c282a7 0x113a30ec6a5089d 0x1b4c294444f8d46) (w 0x14a636885288c43 0x161a318c6e70b0d 0x1bb42c3468b8dd2 0x161e37585868d47)) (q (w 0x14a2227c707089d 0x1b8c36545298e0e 0x1b2e37186e08d4b 0x1a7a310c6e30c41) (w 0x1adc0a9469f8d6e 0xf0e35b83c282a7 0x198230ec6b70c39 0x1bec31846618df6)))) (q (q (q (w 0x1a2e378868a8c63 0x18e2322c6770c89 0x1bcc03846398cee 0x185637a861480e3) (w 0x17f2313c6f50c4d 0x1bd434245fd8dea 0x19fe377867e8cef 0x196a31bc6ef0c6d)) (q (w 0x1bbc350465b8dde 0x186635586188d0b 0x186a001c6ab0005 0x19ac316461b8cd6) (w 0x19a633586688c5b 0x4a302c66b0c09 0xeac009436786ce 0xda61b480128757))) (q (q (w 0x4a1d8c3b10025 0x1eec009466b9066 0x1aae3cf80128d43 0x4a35bc84d0025) (w 0x1e0c00946d19086 0x1b8642380128da7 0x4a371c83b0025 0x207c00946e78fae)) (q (w 0x1bae3f880128dd3 0x4a376c7610025 0x20fc00946ef9096 0x3e00783b68027) (w 0xeda004c009076d 0x1cc41db40118022 0xe161b08384876f 0xe121c3c361070d))))) (q (q (q (q (w 0xf4c1c3438587a6 0x19ae399866a870f 0xda21c5c3db0715 0x1ccc1db43698082) (w 0x127e1ed849e876f 0x1aaa350c71f0d41 0x1d3c35b46ab8e3a 0x1b463a186d08d6f)) (q (w 0x1b82369c7190da5 0x1cec37146e18e8e 0x1bc639b88368dc7 0x1ba2373c7230dcd) (w 0x1c9c37546e98e5e 0x1bb638a86ec8dd7 0x4a377c74b0ddd 0x164c2b040138e7e))) (q (q (w 0x149e2d485268ac3 0x2482379c2f3127d 0xd9c20546f59276 0x1bee00786f08817) (w 0x1e2a383c2a50761 0x1c1a38cc7750372 0x48c17147078546 0x1eaa38fc32d0102)) (q (w 0x132430847318a6e 0xa1c146871e8e67 0xa2c1aa471f85ce 0x56c04f80f88e6f) (w 0xb1c1648752813f 0x88e11186168ec3 0x185e2f985f11051 0x185c41785f71101)))) (q (q (q (w 0x11944f047838b36 0x1eee21987a68f3f 0x279237dc0110df5 0x10cc43c47d78866) (w 0x207e46285d28fe3 0xe001863f0459 0x1402419c3e311b1 0xa6437748378a2e)) (q (w 0x20fe21985969077 0x10c42cf48438a2e 0x212e17f85c4908f 0x4400780090dd1) (w 0x24864c68826909b 0x249e2f985e71061 0x8fa49dc3ef07f5 0x236213bc27700ae))) (q (q (w 0x167249fc4950936 0x131427c49bf8866 0x27d62c881eb0a16 0x27fe301867f070d) (w 0x174a500c2cb0ee1 0x1672501c5890ab6 0x281e2198a058a2e 0x19da4a9c58b12a5)) (q (w 0xa543ab4a098ab2 0x174445f84109417 0x283628e8598917f 0x13fc281826b0acd) (w 0x283e28e89be8acf 0x139a508c5af1405 0x16bc4a94a138a22 0x2b423283fa942b)))))) (q (q (q (q (q (w 0x24542b94a17884e 0x2400786ea9433 0x159250dc7f50022 0x6d426d4a1d8a56) (w 0x16bc18a8952943f 0x131428584da9443 0xc6418d86029447 0xc6e503882c8633)) (q (w 0x17441c1855509fd 0x6cc4f344ff8822 0x28961f58a1693cf 0x1ffa426c8231099) (w 0x263e3da87fd131e 0x289643f8a2510ed 0xd741ac83331265 0xdc64f48370944f))) (q (q (w 0x1bea4f4c3070b89 0x22ec2b946fb8012 0x14342ad88cc9453 0x28ae19085d4919b) (w 0x28b62ac852f0ae5 0x28be1f6845907f5 0x28c629784c709b5 0x28ce2ad85890ba1)) (q (w 0x289a51ac4431409 0x156c45f4a3785fe 0x284251cc58f0b5e 0x3c3554a3b862a) (w 0xac251ec0090022 0x29060698a3f83ba 0x1402521c68b0e15 0x1e8c51e4a458aaa)))) (q (q (q (w 0x291e1678794947b 0x28c4270836d0ced 0xc7c2af85d29493 0xf8c5044a4b8b5e) (w 0x28aa504c5790ae6 0x1842515c5af0936 0x1742526c36306ca 0x1752527c3d707aa)) (q (w 0x113a0a3c145028e 0x29461f68459092a 0xff2529c30d1405 0x12ca1fec3fb077e) (w 0x12e252ac3e308c2 0xdca52bc3d107aa 0x17ec30286790e66 0xee420047338752))) (q (q (w 0xf5c2bb43bb8776 0xc1c3bf4a5987a2 0x116425a4a5b85f6 0x30406986ec94bb) (w 0x28241f3861e94bf 0x5b425d4a098af2 0x298e0d584da94c3 0x299619283230c3d)) (q (w 0x299e13c827f0f71 0x19da37dc8510df5 0x21465188a490a72 0x2362524c55709e5) (w 0x29a642b88410e82 0x15c2531c4c914c5 0xfe2535c3d107ae 0x1baa536c36306be))))) (q (q (q (q (w 0xf542594a6f8536 0xc742e94a7187a2 0x29d614d86ec94e7 0x19fc46c849d0709) (w 0x131c26c4a778d0e 0x22d62d488b494f3 0x29ee06980c10de1 0x50e0a1814f0969)) (q (w 0xd641ae828d128d 0x29f62638a1e829f 0x1b82459c28d1165 0x8f253fc78d0182) (w 0x1a44200423d8452 0x4745284a818dfa 0x2a0e21389bc94a3 0x13d2542c5170fc9))) (q (q (w 0x156c2c485730412 0x2a262f68598950f 0x26f420980fd0969 0x118c1f5858b092e) (w 0xf9c1f188da81fb 0x4b246dc5790ae6 0x237a0b3c11702ce 0x5c621383e702e2)) (q (w 0x1fb2545c42313c1 0x2412546c2cb05a6 0x34c37549058846 0x34c53f4a8f8ef6) (w 0x26d443b4a7f8f1a 0x7843504a9190fe 0x2a4e14d829903be 0x2c43f44a958562)))) (q (q (q (w 0x1a4435a83fb01fa 0x1bdc37e87010d32 0xfac21184630b6e 0x239647284b2952f) (w 0x53a54cc51d1299 0x9e44d8414f85ee 0x150c50f4a9b8a7e 0x131c1b68732953b)) (q (w 0x18441fc80a5015e 0x158454585930926 0x158634c842707d6 0x2b42378a811169) (w 0x1a6446284fe8e67 0x233c2b844ff8b16 0x125c2e84a818b72 0x1bfc2dc4a9f8b16))) (q (q (w 0x2a742a18aa1913a 0x2a9646785729547 0x2a1c26d4aa7915a 0x228c35e8a878d96) (w 0x16dc37b86fd0dfe 0x205440b8537098a 0x168c283851d0a2e 0x206c40984631553)) (q (w 0x15c2555c5ed0bee 0x202245dc5d11176 0xa6c14c84eb005a 0x77e0ef82f70562) (w 0x13ae14f82a106cd 0x1eba29ac53514f9 0x1f9a53ec2cb0a46 0x148c3d782d1052a)))))))) (q (q (q (q (q (q (q (w 0x2ab453e8800955b 0x1896312838494fb 0x2ab627a84f303d2 0x2abe1c2867f0d0d) (w 0x52402f86150c3d 0x17820a4c12d025e 0x13a2134c26904d6 0x26dc45a426b83b2)) (q (w 0x19ca4dbc0ad08de 0x5944cc46738d96 0x1fac2d488009333 0xdfe1bf83669563) (w 0xac2559c43f0811 0xde42044ab583b2 0x2ae621e8408956f 0x102414d829906fd))) (q (q (w 0x2aee2f3859a86ff 0x2af60eb81c71011 0x2a7a55fc43d0b35 0x179c2cc4ac19452) (w 0x26961bc89a49587 0x1932562c92f101d 0x145c40b4ac78c22 0x136448f83f89593)) (q (w 0x2b2e2f888a6923f 0x1044566c89b0d35 0x2632567c3eb07f6 0xa543e84ad18be6) (w 0x2b56291879895a7 0x159256bc583153d 0x112449e4ad9866e 0xa5416587ea95b7)))) (q (q (q (w 0x1f4256ecadb0eb6 0x2b6c3ad8add05a2 0x13ca56ac92b15aa 0x10f449e4add8d8a) (w 0x2b8644d83fa95bf 0x2682571c5070b31 0x11dc2e24ae5887a 0x2ba629d857295cf)) (q (w 0x1662575cadd0aed 0x148c2cc4aed8a32 0x288e0dc8a2295df 0x25da419c3e71065) (w 0xdec202497786f6 0x2bc62d685d086f7 0x33c2048025021d 0x2bd62d688d895e7))) (q (q (w 0x280c2eb85ab127d 0x3cc4084af78ab6 0x2bee1f5841095f3 0x17257ac5ab15e9) (w 0x1faa038c0710c26 0xb3c3e882c9052a 0x2bf656987ea8c27 0x184e22486130eb5)) (q (w 0x12d257fc4330715 0x184c402468f8d1e 0x2bf2309c59d15aa 0x2bf63cc82cd058e) (w 0x184c56a88050a46 0x2b5649983568c27 0xaac1ff84d70b79 0x184432a868d0dee))))) (q (q (q (q (w 0x11ac3be43ff8d46 0x4443cc81851552 0x106c40d838f0a46 0x166c4da85ed1026) (w 0x135e21b86131032 0x1c3435d86a5150d 0x156c2d185d10e12 0x17dc2f6881b13ca)) (q (w 0x20542cd84c50a6e 0x148c28e84490f32 0x141c26b88110b1e 0x2b4a351c6131032) (w 0x199a543c4db0372 0x166a580c55b0b46 0x2c1640d8b038bda 0x1af446286df1602))) (q (q (w 0x202c4028a870d72 0x1e6422485070e52 0x205429b84c50a46 0x184c40c858f0a3a) (w 0x5341a44b018566 0x12c42c1841311b6 0x16e4254844d095e 0x202c33886fd0b7e)) (q (w 0x15e42c78729100e 0x2a1c35c86bd0d32 0x2a9a226c27f098a 0x17ac40d84b18ab6) (w 0x19c613f8507133e 0x16fa583c0d10811 0x231c2e84b098d7e 0x131429b855b150e)))) (q (q (q (w 0x148c40b87990b12 0x167440a85070a2e 0x206440d85a3141e 0x1e62463c41f0c26) (w 0x231c4084b0b921e 0x17dc4098425094e 0xb4c58548c78bda 0x231e20f88c7100a)) (q (w 0x206c2918aa90f31 0x184c40c88c70bd6 0x205c2628a869553 0x148c28b88150f32) (w 0x204c2128811141e 0x1bf435e85071552 0x184c40c88c70b7e 0x2052463c41f0b3a))) (q (q (w 0x2064463853711fe 0x2be2463c41f0c26 0x145c40b86a31602 0x107c2ce86a3900a) (w 0x2052554c8c70eb6 0x177420c4af98a6e 0x1bf435e8a868bbb 0x205c29b84c50b7e)) (q (w 0x148c28b88150f32 0x184c40c84630a3a 0xa7c4044b018a0e 0x20260798af30542) (w 0x7c2d285a706e1 0x136c2dc85bf077e 0x1b7435d88a909b2 0x205c29b84c5089a)))))) (q (q (q (q (q (w 0x148c28b88150f32 0x203c40488110a3a 0x202c2ce85071602 0x231c3ad841f100e) (w 0xdc630988191552 0x20543cc85370ce1 0x28d428e8523102e 0xdfa1dfc6131032)) (q (w 0xefc2ce467181a2 0x204c554841f077f 0x14244fe437186e2 0x16242ad89a2900f) (w 0x233c22648098a12 0x20543cc85370b72 0x2064351851d0a46 0x167440985070c26))) (q (q (w 0x1a7634e84108d47 0x113436e86bb150d 0x148c40a87990a6e 0x206c2f688050a3a) (w 0x206435185810b46 0x167428388130c26 0x1be4259444d9022 0x113456446a38b6e)) (q (w 0x3cc26b444d8b3a 0xa5416687d089af 0x135c40285230f32 0x1136224859d089a) (w 0x17dc22383bf1009 0x252445643bf889a 0x148c1698798889b 0x135e4df83bf0eb6)))) (q (q (q (w 0x1ac2463c433121d 0x2aac3cc49a395c2 0x206421988c70b3a 0x204426b88050c26) (w 0x231436f866693fb 0x162454386b90d7a 0x205c29b84c50ab6 0x231c28b88150f32)) (q (w 0xacc394880b141e 0x141c30988190b46 0x17b440d842d0b3a 0x135e40884d7100a) (w 0x135e26b89fd101d 0x176e2ed826d067d 0x2b4a394c50909b5 0x27f61df875b059e))) (q (q (w 0x14dc3db81df1029 0x184c40c852d0a7e 0x2a1e0b588b083bf 0x2062554c43d080d) (w 0x24ba555c613115a 0x2aac29b88150a3e 0x1a7c35a80fd101e 0x1c24387889b1152)) (q (w 0x7fc40b855b153e 0xa543e882d10f32 0x135c1df875b06e2 0x206c2d185f71026) (w 0x20644fe88050bda 0x75410c4aab8c26 0x14642804ac98a3e 0x15542ad881715c3))))) (q (q (q (q (w 0x184c40c85a3153e 0x1ad407e8ac49603 0x1c2444d870f0d3e 0x1f4416887991602) (w 0x206426b8aab052a 0x204c1df875b0c26 0x20142f6881b0bee 0x1e64291837113fa)) (q (w 0x1d6c14a87d105a2 0x234c2dd4371877e 0xfac05889bc877f 0x234e23189c689af) (w 0x156446c49c787d6 0x203a4fec55f0ab3 0x24c43cc4aab9262 0x14342ae8576958b))) (q (q (w 0x2c2e1b8859a9603 0x204423184311025 0x184c40c89050802 0x118c2474905883e) (w 0x20443ad881309ae 0x14dc21984490886 0x2c2c20f86131032 0x20541b88a0c9617)) (q (w 0x14fc2df4b0b9616 0x26be4d785be961b 0x6240bd89df15a9 0x2c3e0ac85e295ab) (w 0x2c2c4078371157d 0x14dc0dc897286e3 0xdc61b88ad292e7 0x2b4e24c849311b1)))) (q (q (q (w 0x229a34ec69d0965 0x14442ce4b0b8bda 0xc340b283548a23 0x116c2d385ba9623) (w 0x27be28c89ee9627 0x206c2d185d30b3a 0x167258ac6131032 0x147c57c4b178a3e)) (q (w 0x261257cc6131032 0x24443ad4b198bd6 0x2c76483875a9637 0x2a7a58fc8c71021) (w 0x22a42dc4b21918a 0x156c26284f50d8e 0x205440b853703d6 0x2c74283851d0a2e))) (q (q (w 0x184c40c85a30b1a 0x2c6c3cc83710fd6 0x2c163ad8449160a 0x2bf258ec45b0b7d) (w 0x2bf658288051636 0x2c16501855b1451 0xdc43f582cb15f9 0x2c8e2f5859e9637)) (q (w 0x2c9638486bb09b1 0x12d2514ca290ba5 0x2c8a471c5d511c6 0x118c25a4b238886) (w 0x3d2593c173084e 0x17dc2cf40f582c2 0x2cae17c835c9653 0x2b12596c5eb0b35))))))) (q (q (q (q (q (q (w 0xa6c55e4ac59636 0x28c056877d138a 0x2af658d879915fa 0x1df42fb818b1655) (w 0x2a2c541846f1026 0xfac57e86131032 0x1afc4564b2b957a 0x2bf42138aaa965f)) (q (w 0x2c12555cb1b0f32 0x2442f14b318a12 0xa242f6894706b2 0x231c4f24b33851e) (w 0x2cd62218b2893cb 0x10b42034b378a46 0x2cee2f68aee9673 0x77c2ad8ae3154d))) (q (q (w 0x205c309881904de 0x2cf658d879915da 0x2c6c3cc8af90b71 0x2be630988190b46) (w 0x2b1440780fd163d 0x2044595880e963f 0x12943eb443b8876 0x211c21d4b2b8b96)) (q (w 0x2c5459588130bee 0x1bf4462869113b2 0x201458d87990dee 0x2bf416287d10592) (w 0x163430988190b96 0x22b221dc3710fd6 0x206421d884783be 0x1f4416488050c26)))) (q (q (q (w 0xdc43f58afd058a 0x2be44a485d28877 0x27944ec4af993de 0x2c6c3cc86131032) (w 0x20142fb858d0b96 0xdc43f58afd0592 0x14fc2dc88a90e12 0x1e641458b3d0f6e)) (q (w 0x1f4416488051636 0xdc43f58afd058a 0x276630988190b46 0x1e644ec8af90875) (w 0x184c40c85a31636 0x10ee1b887eb0b1a 0x184c40c88a9108d 0xb143e882c9100a))) (q (q (w 0x211e1b887eb15fa 0x1f4416481df1009 0xdc43f58afd058a 0x41400b804483bf) (w 0x203c55e890502e2 0x2c6c4058165158a 0xc9415b82c50fa2 0x204c555862b0646)) (q (w 0x1bf434885990bee 0x20642d181df0b72 0x10ec42386b10c26 0x1fac57e82c9100a) (w 0x1f5c543401786e2 0x5c1aa82f90efa 0x204c55582c50fa2 0x184c40c85990bee))))) (q (q (q (q (w 0x10ec18688470d62 0x2bf416488050b96 0x5e2ce83710fd6 0x27bc40b89fb1029) (w 0x5c28385190a3e 0x2c6c3cc88470d8e 0x1fac21d82b50b1a 0x1ad458f401786e2)) (q (w 0x1bf438086990d22 0x204c2dc8aab0dee 0x2cf43db85f70a7e 0x2c6c3cc80170516) (w 0xb143e882c9100a 0x168c1b887eb15fa 0x206a00bc6131032 0xb2440280171676))) (q (q (w 0x1fac57e8b1b0f32 0x2b642ef401786e2 0x992022c451101a 0xcd41ac8357161e) (w 0x77e0c2835c820b 0xc8e0c4817b0101 0x17fa192c1b909c1 0x94c27a43718362)) (q (w 0x18dc301443b84ae 0x2240a886028c57 0x1ede12a84bb096a 0x5560898155021d) (w 0x24da3ebc0ef0221 0x10bc20d480f9386 0x3bc15f442f81e6 0xa244ef80811027)))) (q (q (q (w 0x156c27a4819851e 0x24164dd85b6908f 0x140a4e1c5190b39 0x140a4ecc1ff0a32) (w 0x27960ed81c906d2 0x176c0e980750525 0xa7c14e834b06d2 0x1a262d1868893df)) (q (w 0x872543c1ff15c1 0x140c1c6821b13de 0x2a1c57681ff04da 0x149a4f7c5190b3a) (w 0x21f43f080ab0a76 0x2aae3b587c51102 0x2af605a80ab0ecd 0x2734437879f10f1))) (q (q (w 0x194c44a860d0dfa 0x2a5a3cfcabd0556 0x1d5c3ef85af0a76 0x1ecc3f187dd11de) (w 0x1e7e555879f0fd2 0x125c0588463159d 0x1de43c8878f0b16 0x1e1c3a887890f0a)) (q (w 0x17cc2f6897f0f3e 0x74c03a82930686 0x8744b380f7034e 0x11244988a350436) (w 0xda400b8383071a 0xafc14f829d0a06 0x281c1508a8713de 0x2bb42ce841f052a)))))) (q (q (q (q (q (w 0x176a3cfc1ff0a32 0x3dc14e82bf0696 0xda22edc0750542 0x11bc5454967853e) (w 0x183437e89f892ff 0x1e9a4f7c653112a 0x2aae3d287a90842 0x2b1616682c30fd9)) (q (w 0x2b143cd82c10f2d 0x2b66168875c959f 0xb3c3a94ae1859a 0x1c0a570cae10f36) (w 0x227c4c04af992aa 0x141c28e87ab0e62 0x184a57ccaf90b3a 0x1b243858a3b053a))) (q (q (w 0x1ec43d683831012 0x3cc2f38a070836 0x207a309ca0f0f56 0x22b455386f7068a) (w 0x207e2d185890ab6 0x15c22eec5dd057d 0x22a436d85bf095e 0x13de27b86c71146)) (q (w 0x119c34386850851 0x1dd2214c45b08c6 0xd241b48149018e 0xf8c2b6829f0542) (w 0x25c420c8491096e 0x19d430786cb0d6a 0x16fc38186ff0e02 0x13dc2ab855d0852)))) (q (q (q (w 0x24640e185dd03ca 0x43c0b280a315f2 0x1ea41c1838f0222 0x207c3d885eb1326) (w 0x141c28b87ad098a 0x103c38d879d0f42 0x1cc43d580f3059e 0x2b8430987af141e)) (q (w 0x167420f879b159e 0x840884429883e 0x12ac2e8445b821a 0x2314284855b12ba) (w 0x119e37f86cb0dee 0x16dc25384af1175 0x1eb42c4855b08ce 0x168c2ce8a070a0e))) (q (q (w 0x1ea43d887ab0e62 0x17dc2f68a0f0f5e 0x10a6214841f0be6 0x129e419856d0a51) (w 0x87a257c051043d 0x243a27bc52300a6 0xa5c00b45dd883e 0x1a1613d87b48c27)) (q (w 0x1fda57cc8910f9d 0x1fec2138afd9262 0x107c3ac87ed1652 0x1f4c162875c962b) (w 0x1dac21087689637 0x108c4394b1f8ece 0x10944334b2b884e 0x2c7e58f8b2b10d2))))) (q (q (q (q (w 0x20943ae8423104d 0x2ca620f8b1f1652 0x2cae262850909e9 0x104a15dc31d0575) (w 0x1b2434f870b15ae 0x125c2ad8b2b0d9a 0x1bdc4518b2a95af 0x242a59fc55b167b)) (q (w 0x22a449b490b88ca 0x11ac0b583be926f 0x1b9c16786e89683 0x2d160fb82a11687) (w 0x1fb257cc2cf15f1 0x2d145a3caf91636 0x2d2614a87f4968b 0x1dec05183030561))) (q (q (w 0x5c55889b7138e 0x1ed41f582971697 0x1fe43fb87fb1002 0x2d36164827b052a) (w 0x6945a7c29b0dd1 0x2d4e2d4861296a3 0x2d345a84b55938e 0x17b45a288c71262)) (q (w 0x12c10c85eb0bce 0x1774291826f043e 0x2d4622185f8969b 0x5a5abc2951005) (w 0xbe41728791136e 0x2d6e14d86b696b3 0xa8435b4b5d834a 0x1fa4162880303ee)))) (q (q (q (w 0x8645778b4d16ba 0x148c137821f0096 0x1a342b58b20969b 0x168c2e584d7152e) (w 0x2cfe2c48b3e9643 0x15bc4724b5d8b6e 0x1fe416287de91cb 0x1fdc59087fa96bf)) (q (w 0x156c4724b61858a 0x1f942318a97092e 0x162c5b087dd0fc2 0x7dc0fc88c716be) (w 0x23962d185cb1262 0x1f7c3f18537152d 0x4a54bc7dd0fc2 0x2d8415086f11642))) (q (q (w 0x1b8c1508b5e9643 0xe442748a971642 0x168c472859d118e 0x9bc10f804b0432) (w 0x17dc2e589310a46 0x2a5e15086ee91cb 0x1f9c162880103ee 0x148c47285989643)) (q (w 0x2d8e14d86ee91cb 0x148c4958b21034a 0x38c56b86e096cb 0x1b4437585670b16) (w 0x13a400983b30dc6 0x79414a81a50536 0x2d9e1c685cb007e 0x167446385f70722))))))))) (q (q (q (q (q (q (q (q (w 0x8645b288e50b32 0x148c137821f0096 0x1f7a472cb4d0bba 0x17e42cc4b65859e) (w 0x2d944134b698a46 0x148c4a68b6896cb 0x16745a8859896d3 0x172c2da8b6896a3)) (q (w 0x87c0258b4496d3 0x148c472826f0432 0x23944638b6691cb 0x2d342ce83910886) (w 0x9bc10f804b0432 0x238a472c5dd0a46 0x21bc3c2849708d6 0x1fa25a2c58b10d2))) (q (q (w 0x24c43b349a7934e 0x2d9e4638768969b 0x2d725b5c589100d 0x13b25aec5370b46) (w 0x1a94595876d0a9a 0x1dcc2ad89750e1a 0x237a2a6c58f16a2 0x228c35a8b2b0ada)) (q (w 0x14dc2df86f70e02 0x1dc423184e90eda 0x1d542c7854d0bce 0x22422a6c75d04f6) (w 0x7e43ac86ed0536 0xd1c2a6876f03fe 0x8640f2875d068a 0x231c3b485dd0096)))) (q (q (q (w 0x148c137821f0722 0x110c3b5843d0ece 0x12ca0fcc8e5121e 0x22a435a85b70ade) (w 0x1a8a1a2c7090e1e 0xd1454f856d0ad6 0x168c24b8463068b 0x17cc3b98771068f)) (q (w 0x1d9c3b581f90bda 0x1da4487843d0886 0x7e647285dd118e 0xd162d184970689) (w 0x7e629181f90b31 0x23142ec82b712a5 0x15362c584970d32 0x12d22b5c2eb06ad))) (q (q (w 0xd1c3b4456d9346 0x107c22184330ed6 0x1d9c2eec5230b3a 0xa8437648e59262) (w 0x1d540e981c51347 0x17cc3ae827b16db 0x2bbc0fc88e50ee2 0x9ec0e8875491cb)) (q (w 0x17cc3ae8b6f9122 0x1ca6262872896e3 0x299430f849b0ba9 0x17743b84a658b1a) (w 0x2bbc472875916e2 0x14dc39445dd83f2 0x17762ee8b4c91cb 0x2dbc13d8b6d0eb1))))) (q (q (q (q (w 0x1dcc0fc8b3b0eba 0x118c4f645dd8bba 0x168c24b8b4096db 0x2dbe16788249683) (w 0x2dc601d803f0439 0x2dce3f082c50ff5 0x2dd63fb82c50fb9 0xefc14d84970d6d)) (q (w 0x118c2d489c70206 0x1baa1dfc5ed0c26 0xefc14d86e90592 0x2dde14d8012877f) (w 0xa6c37143bf877e 0xb2440143bf877e 0xb243424b799062 0x75c0e383be8d0b))) (q (q (w 0x2dee30b8880877f 0x75c0e385f3169d 0x75c0e38b6296fb 0xefc3428b6396fa) (w 0x177420f84430866 0x16740fc81d115de 0x3141b343bf8a46 0x1bc2342c407080a)) (q (w 0x167421e8b7d8536 0x2e0635f88e496ff 0x2e0e41285f310dd 0x75c0e3852316fd) (w 0xefe1df81f916ff 0x2e163f482c51005 0x10f42198b6116bd 0xb1458a8801121e)))) (q (q (q (w 0x17dc2f98af90a46 0x2bbc5a385ed170a 0x2d7a5b0c5dd077e 0x10f42198b75068e) (w 0x2d84477890f083e 0x2e142fb8b7315f2 0xefc5778b470bda 0x231c3ef43478bba)) (q (w 0x109c2318345077f 0x1f743e985f70fc2 0xd0c5a84af99262 0x16d429185cb15f2) (w 0x71415086e695f3 0x2d8613d87b303a6 0x2be43f485ed0fa6 0x2be45b088ee95f3))) (q (q (w 0x2d864638b6495f3 0xaaa566cacd0bb1 0x1aec3944b8793de 0x2e26595853b0d8e) (w 0xf84284853b1175 0xe6c24b88870f96 0x12c0ed81d30b5e 0x5c57f8879005e)) (q (w 0xa742ce88c70dde 0x13bc291829f0542 0x148c5b8855b0b12 0x2a5e14f8a9696e3) (w 0x222c0ff821d0046 0x17cc2fb8b7b16e2 0xe344ec4b718a46 0x27662ce81ff043a)))))) (q (q (q (q (q (w 0xa843744b8b8a46 0x2e3e011829f171b 0x74c4158b890f71 0x7945c681a703b6) (w 0x156c5c7821d0342 0x2d942c58b8b105a 0xb3c2918b71118e 0x20bc2f6888e96e3)) (q (w 0x2dc61678b71124e 0x22240ea8b0d0f99 0x1a4444e86fd11ca 0x2412349c1a70d26) (w 0x222429b88e50d7e 0x1a4c26b887b141e 0x118c21380b1034e 0x1a4c5c5888c8d27))) (q (q (w 0x17b449888711106 0xa7400b46938bee 0x2e3e2318b869713 0x2e4e0588b91884e) (w 0x2e2c4364b95834e 0x2e2c43f4b979262 0x9bc2fb8b97172a 0x1f140ea887c972b)) (q (w 0x2e225ccc53f0a6e 0x21a40588b990a4e 0x219a5ccc931034e 0x118c5cdc86b141e) (w 0x231437e8a9f126a 0xaac29b864d112a 0x24c40d38b890a4e 0x2e765cc855b0b46)))) (q (q (q (w 0x2e7e29b8b2f11c9 0x1f0454f853f0899 0x21ac50781d510ce 0x2e645ce80b1173e) (w 0x1a4c2d18b950ab6 0x2dc449881a70bee 0x2412226caf904de 0x20a2349c60d0dfa)) (q (w 0x2da441885eb1722 0x2dc422688250162 0x69c1378af9059e 0x24c457785dd03f2) (w 0x9ec3e041f9868e 0x179c3e6444d904a 0xa541a345dd8f96 0x3fc54541f983f2))) (q (q (w 0x1ac434c889b0bb2 0x1fe21a3c4b50d5e 0x2e461648af9918e 0x2e562128463068d) (w 0x11941a34b9982e6 0x40456689bc868f 0x4061f58b950206 0x2a3c081c1d70561)) (q (w 0xc1c14d82990dd6 0xb2440083470ef6 0x125c5cc81730846 0x3043c543478b16) (w 0xc543824acd8da2 0x2e5617880171442 0x2de21a3c295068d 0xd1e1a18347052a))))) (q (q (q (q (w 0x110c5bcc2950ff5 0xb241a38b99921e 0x2b4237872a868f 0x11bc24783fa973b) (w 0xb245cc448f815a 0x1c411e88329733 0x191418882950e4a 0x118c29f85bf0e06)) (q (w 0xee424c84930c26 0x295c46f8b27015e 0x29b454183f902e2 0x19d434886b50692) (w 0x16fc38186fd0e02 0xfac211853f091e 0x1ed211ec46302e6 0x2d2a5d0c2c9052a))) (q (q (w 0x2e840e88297052a 0x108c16481f9047a 0x148c2cc85e707d6 0x200211ecb99068e) (w 0x8f41648b4b852a 0xd1c29185990bce 0x8f414a8b90847b 0xd1e14a87f6847b)) (q (w 0x14dc5534b919262 0xb2411e8b909733 0x2e464958800847b 0x242a5d0c5230fda) (w 0x34c374490b87d6 0x1dfc158829b0532 0x209c24b890b14b6 0x27125d1c58d1256)))) (q (q (q (w 0xa643c786ef01a6 0x20bc24b890b0536 0x2dec5b18ba310f2 0x243c5948b830886) (w 0x2e842c689310b32 0x2d8e11e88c70a46 0x40a5d0c4970201 0xa643714ba381a6)) (q (w 0x2e9617c829b1746 0x174c0b884690ab1 0x126c46286b51496 0x238c37b870107da) (w 0x168c18e88b5136e 0x184c0b584630b1a 0x1ce44298ba50f0e 0x11a62c68ba11072))) (q (q (w 0xa6c5d182990025 0x2e743c4855985f2 0x168c234887307d6 0x231c1fa8b29166a) (w 0x148c5a88523047a 0x11a65b185b50b96 0x2d125a8c5091731 0x2d163c2886902d6)) (q (w 0x2d144e2829914f5 0x2cdc4988b2910ce 0x2dfc14b8017063a 0x231c291846916d2) (w 0x2d8c2d185b5047a 0x1fec5d08afc88d3 0x1fe459b858b162a 0x148c5b184690fda))))))) (q (q (q (q (q (q (w 0x1e42234c23d118e 0xa644db86b701a6 0xa5c15880170536 0x75c5ad4afd96b2) (w 0x21c41f58afd038e 0x231c2918a8910f6 0x71c0eb8b4e95fb 0x34c4db877e962b)) (q (w 0xa6414b86e9002e 0xfac58a82b10536 0xdac135882a962b 0x1bf434883f90ac2) (w 0x14fc2d485bf0dee 0xc0c17787b9002e 0x2c545aa80ad0efe 0x16642f5882908c6))) (q (q (w 0x20943f6883107d6 0x209c40e872d1042 0x148c4988b2915fa 0x9ae234823d118e) (w 0x15864188ac3105d 0x1584544892b111d 0x8f4291846904d6 0x9ae2c58ba0847b)) (q (w 0x2b4a11ec2950479 0x89c0b788b100ae 0x189c2fe80b90442 0x15d412d80708173) (w 0xd240b784ad02ea 0x105420882b701ce 0xdb405c867d070e 0x26f41fc88e50036)))) (q (q (q (w 0x1b2c35a823f0472 0x19d432286910d7a 0x1bf437f87010d32 0x14dc2df86f70e06) (w 0x1bb43b687550132 0x71c0eb81d903a2 0x1c4c3b182a7034e 0x164c23183eb0ebe)) (q (w 0x22c13082928133 0xc410d821f0492 0xa6c14c86ed0096 0xfe4051836b0562) (w 0x1da41f58523137a 0x16ea018c463118e 0xc434886fd16a6 0x118c14a87590132))) (q (q (w 0x179c20f876b0ee2 0x243c3ae87670bd6 0x148c54489310b32 0x231c11e876903f2) (w 0x12cc2b48a9e8063 0x1bf4359870b0b6e 0x108423184970b46 0x71c0eb8a748117)) (q (w 0xa543ac40998562 0x17644c182b70173 0x162c210808b117a 0x231c3b48b4d092e) (w 0x22e11e80310ee6 0x5d62d185371661 0x8f4045894f0ed5 0x2e540b787508117))))) (q (q (q (q (w 0x88617d875d060e 0xfac0b784650ad9 0x24ac3b38b1f0eba 0xa6452f87511262) (w 0x125c11080990146 0x22c3b888fb0ed6 0x7e429180310ee6 0xc6463823d0ed2)) (q (w 0xaa42df89631379 0x84c281408b88c6 0x24d45c44099871a 0x88629184e88427) (w 0x76c0e4c1c91345 0x74c10d42218442 0x1bb42ed82930132 0x14040fe88c70b3a))) (q (q (w 0x1dbc0ff829f0542 0xdac110876d11ca 0x148c1fd83f90552 0x1dc43ab89310ece) (w 0x1d7444887590bce 0x2d9a110c0310bda 0x89e498876707d6 0x1a4411388d10441)) (q (w 0x118c29182130dfa 0x24c43b385e70ee2 0x17b43ae88910eb2 0x1ca2110c03115de) (w 0x2e2c58f876f0116 0x1db429b8227118e 0x179c3b88757094a 0x22443ac89310ece)))) (q (q (q (w 0xc457785ed0eba 0x76c10f42278442 0x7dc4d1423d8096 0x8f40e485230432) (w 0x1d642918221044e 0x2bbc2f6875d1122 0x1bf410941c98062 0x1d640e486bd0443)) (q (w 0x1d743b8889108c6 0x1d9c57785ed0bce 0x15320e4c0311262 0x1d9c58f87710b46) (w 0x129429189311256 0x2c6c3b481c90ee6 0x268a113c0311122 0x8f41138759053e))) (q (q (w 0x3a2124ca0f0a46 0x2dc05483730c52 0x3a61fd83f90286 0x2dc054896d0c61) (w 0x17ec265868a816f 0xaaa15bc3730cf2 0x2dc4a182b7003e 0x1a7c2ec80e908b2)) (q (w 0x2a7c384870f0e16 0x133c3af87130ec6 0x29541f5859d0b16 0x1d9c3ab84a5163e) (w 0x283c3b484971262 0xc4495875d1122 0x148c0e487730ab6 0x3a62d78b88816f)))))) (q (q (q (q (q (w 0x1d645c5876f016e 0x1dc4495875d1122 0x1a3435786f716da 0x24c43b382490c9a) (w 0x148c0e487730062 0x22b411386f6816f 0x24b40e487730a7e 0x224458d828b0eaa)) (q (w 0x2dc50780310a46 0x1bb41be8978816f 0x2dc3ac829f0542 0x1c2454f40b78a46) (w 0x156c56042498c62 0x1bdc5b6438d8a12 0x1dc449882270ece 0x1dcc4638aef0be6))) (q (q (w 0x1d644488b1b0392 0x233c2db42278062 0x14dc231857308b3 0x14061f5824888d3) (w 0x13142ad88c70ed2 0x153649887670b12 0x15862c58995117d 0x2c7c24b83eb148a)) (q (w 0x129429188c70ed2 0x1dbc0ff89310ece 0x89c074876d0a9a 0x2de0e48773016e) (w 0x148c05b894d0ed5 0x7262ad8b50816f 0xb3c414892b1102 0xadc32742278a46)))) (q (q (q (w 0x149c37e81bd0d22 0x11b42c4853f115a 0x6f6058872b08ba 0x8f40fb82a10025) (w 0x6f43e2828b1592 0x21cc1f5829d002e 0x89c43e8a0f163e 0xb3c414892b1102)) (q (w 0x1f84434883d10aa 0xc40fc8523129e 0x2cd45a341bd816e 0x2dc018852316e6) (w 0x184434889f2844f 0x22b429386f70dfa 0x86a236c0b10a6e 0x2e2c04c82a113ca))) (q (q (w 0x7fc291846d10fa 0x21cc1f5858b083e 0x167449888690866 0xa7449580171102) (w 0x1f8443f82cf1052 0xb3c41640998a46 0x253404c446d8fca 0x2dc0188523037a)) (q (w 0x2e3a04cc2271262 0x2dbc3ee41bd8162 0x148c4958b20844f 0x156c5a8886a8a9b) (w 0x24ac4378b97047a 0x21b22b4c9310a46 0x2a7c2aa855b150e 0x14fc45686f7118a))))) (q (q (q (q (w 0x219c2b4828b0f82 0xa7c15088c70de2 0x148c495893110de 0x180c0d685fe8ad3) (w 0x292c0ff87450f92 0x15fc1f7821b1456 0x2c40de872b034e 0x1a4453686f7118a)) (q (w 0x5c42138a710dfa 0x118c2dd87010d6a 0x1f7c0ff8900835b 0x12c00a81ad0fca) (w 0xb5432d8602835b 0xe431242d58e42 0x161410d81e509fa 0x2c40de872b034e))) (q (q (w 0x156c5158a4b05aa 0x81c0b881ad0b12 0x228c135804b0566 0x1ad453886f7118a) (w 0x109c23185bb0e02 0x182c44341ad8a46 0x222a0dec1a7037e 0x231427f8a9f0ab6)) (q (w 0x125c0de82ab0c9a 0x2c4463887907d6 0x148c0d687e70f96 0xa7c37741ad884e) (w 0xa8446386e2837b 0x2a5c16ac26b053e 0x6b421385231256 0x148c49583430516)))) (q (q (q (w 0x13f65b887e6835b 0x2e4c3f288e50fc5 0x118c2dd86fd0d7a 0x8740d381ff09fa) (w 0x148c025823d043e 0x8f421382d4847b 0x86216ac5231256 0x148c495854d09fa)) (q (w 0x148c495823d05aa 0x7e45c48569035a 0x2bbc04c80b70062 0xc540b98348835b) (w 0x109c1358b60847b 0x7dc0258b8c85ab 0xb3c5b88219043e 0x19d411e41f78a46))) (q (q (w 0x7dc3e98a210e22 0x2e2416a88c716ca 0x28bc26282b683ef 0x226c318864f07fa) (w 0x156c54f87090e16 0xfac2c580b1084e 0x2a1c2aa8560843f 0x87c416823d83fe)) (q (w 0x231c5b2849707d6 0x24c411384270a46 0x87e1678821103a 0x184426284ff1059) (w 0xdbc10f42b78b16 0x148c15b868d0c9e 0xfac24b82cf084e 0x24c411388c716ca)))))))) (q (q (q (q (q (q (q (w 0x15cc29684e4843f 0x1b2c32784f106d6 0x1c24386889b0c62 0x11b42ad8a39153e) (w 0x148c10f882b047a 0x125c2c582cf084e 0x89c4638b6507d6 0x2640d68b891262)) (q (w 0x87e0fc8031016e 0x92215bc5230479 0x11b416ac55b098a 0xfac24b858b056e) (w 0x24c40d68227084e 0xade01880b70132 0x12e025837d0735 0x12c39184eb0735))) (q (q (w 0x8541c884e88097 0x1ad425c83e10096 0xe2c2ad8a9f0e1e 0xadc3f1823d08da) (w 0x103c24b83eb0b3a 0x89c0fb84270a46 0x1c8c0fc8aef1262 0x6b410f87d302e6)) (q (w 0x2d8405b80990062 0x12e05b8031035a 0x1f9a0d6c42504d5 0x7de29181ad1256) (w 0x2d7c0fb89310fb9 0x12c5a38099118e 0x2e420fbc0b70062 0x148c4988b75035a)))) (q (q (q (w 0x7dc1628af9058a 0xc404c804b168e 0x266074804b816e 0xc42918b91168d) (w 0x26402585a3016e 0x2d1a0fbc0b7058a 0x7dc3f380991256 0xc4291804b0b46)) (q (w 0x2a245c2404b816e 0x2dc0188523168e 0x16a445540998096 0x7de186833b002e) (w 0xdcc264822b0a51 0x180c298867b0bfe 0x5c1a4831115a6 0x17942aa829d0932))) (q (q (w 0x124405b817303f2 0x7b459542158132 0x19e42ff838706e6 0x1a1c41985550cfa) (w 0x10542f286770bf6 0xf8c10a857b0b4a 0x2bc24884990926 0x5c446f80ff014a)) (q (w 0x1ad454183f9164e 0x1a6445186750d22 0x1bdc38186fd0e02 0x5cc0fb83eb084e) (w 0x7e404c8463016e 0x148c54487d30426 0x1fa43ec87210faa 0x24c43ee84630096))))) (q (q (q (q (w 0x15ca057c0310132 0x2bc1df40ff8d8a 0x1fa459187e10062 0x12c01885230fce) (w 0x118c3488220815f 0x20bc5b2817189ae 0xc457785ed044e 0x2bc16780991262)) (q (w 0x5ce219841f016e 0x21c443d8171111d 0x12c20f843302e6 0x26449880af016e) (w 0x20a204cc5230b3a 0x220a0b8cb230bda 0x2bba0b9c9a7166e 0xb3c04c817302e2))) (q (q (w 0x2dc0188523015e 0x179c4d340998096 0x12c04c892b0b32 0xc62918031016e) (w 0x12e29b8aa111c9 0x11ac25d86f90b7d 0x345a1409982d6 0x1362057c00b000a)) (q (w 0x101c1b584571612 0x2b742b840b78812 0x5ce0df82aa82e3 0x7b601e803f057d) (w 0x14ec0df889f0e51 0x1fdc164882483ef 0x11bc05689b883f3 0xcdc191421387d6)))) (q (q (q (w 0x2b3210ac35d06ae 0x13ca10fc78b01a6 0x168c2e84221914a 0x8ae49b8708844f) (w 0x13a211ec9491421 0xb0c3fe42b7805a 0x1e5a188c7ab0fc6 0x1e5219dc2c505a2)) (q (w 0xdce19d87cf0596 0xd5c1ac82890645 0xe46018837286fb 0xbfc4e743bf81f6) (w 0x6fc29d872887fb 0x124e07d803088db 0x1e9c05584651515 0x10f421987750f4a))) (q (q (w 0xbfc51b859b15aa 0x12e63d1871d0be6 0x12e43d787311159 0x1ae437b846d0f26) (w 0xb4407d8ae10d1a 0x10cc20b44b9899e 0x89c54f84910f4e 0x135e2ad85890b46)) (q (w 0x2a7a272c5af002d 0x166c21987a701d2 0xe0c26b87af0be6 0x12e445188c51012) (w 0x156c16880fb15c2 0x1ebc08087a481d3 0x24ac20f843d092e 0x283c28e859d0f4e)))))) (q (q (q (q (q (w 0x2b842c480e90f56 0x1e9a074c2d101f6 0x24bc3d281ad140e 0x1eb428b892b0f5e) (w 0x3ec57082d101d2 0x2d74106846881d3 0x166c47785a308c6 0x147454287e30ab6)) (q (w 0x1e54169859d0a0e 0x40624983bf01d2 0x82c2b9891511c9 0x15ca105c537041a) (w 0x1aec36d88e5041e 0x82c59586c71146 0x1f8c2c4855b0a6e 0x141c28e8a8511de))) (q (q (w 0x4043ee892f0b36 0xefc074879505a6 0x16bc12441018926 0x156c262829d002e) (w 0x166428e8a850fc6 0x162c13583eb11de 0x10f421987dd0fbe 0x1e541698101083e)) (q (w 0x3a61df849301d2 0x14ec236891512b9 0x1b243858a108203 0x83628a85028417) (w 0x92629d82710ae5 0x2aba135c52112f9 0x12ba25cc497092a 0x15bc25344af851e)))) (q (q (q (w 0x4400786b6894f 0x3e408844d790ca 0x13c603a804d09d7 0x3e227ec54b0b85) (w 0x26c08840f982aa 0x140e28e888882ab 0x1a041d483851491 0x14561f683ef0c0a)) (q (w 0x135e432800909ad 0x4f403181250d6d 0xe2a294c2f30282 0x10424f438b8082) (w 0x15360208afe893f 0x29ea2b0c0c914bd 0xbf4459456981ae 0xaee2c682ba8adb))) (q (q (w 0x26ca2b7c5b314a1 0xcf458745758bd6 0x176e1398b00867b 0x25ca2fdc5ed029d) (w 0x10844e346258a1a 0x12e61ea84b88c4f 0x24fa314c8f70de9 0x162c45f464f87aa)) (q (w 0x19e62c488cc8cb7 0x20ca33dc3d515a5 0xf5c4fe46c587a2 0x1be617e8ad48deb) (w 0x242a022c3b50089 0x108407e47d5884e 0x1ede52b87b681fb 0x29da419c58f15ad))))) (q (q (q (q (w 0x296446d489187aa 0x129e1e884a6913f 0xe1a333ca4f0ccd 0x21c301867f0ab6) (w 0xf5c01a84b50966 0x254c12f85d9029a 0x125c20887010d6a 0x108434c83eb0b16)) (q (w 0x16ec37b88c5153e 0x12e21c3c4630b46 0x164c3ea441186c2 0x119e2c484668973) (w 0x11523eac3611121 0x6a42ff4455824e 0x142c55141a9836e 0x6de26287970f6a))) (q (q (w 0x286a448c2310495 0x2412455c48108f2 0x167a459c89b1152 0x97c2e848bd888e) (w 0xa6453748bf8baa 0x150c0da8642919b 0xac414c8a8e919f 0x16c42d9868291a3)) (q (w 0x1b7c2c3823f0af2 0x22742c783eb0c8a 0x1fe426286c30d7a 0x145c21987ff131e) (w 0x69c3f785990b36 0x14ec00a82970fd6 0x9e40f087fd0a1e 0x7743da81d70f2e)))) (q (q (q (w 0x4ac14d88d1119a 0x1ffc50387f88b0f 0x2ac440181b7070e 0x161c2f985ed1002) (w 0x7843fe81dd052e 0xa6c46888cd03ae 0xa441aa41b78256 0x4a403e807502ba)) (q (w 0x62c0a0813b08ea 0xa40eb81b70ff6 0xa5c15788cd03ba 0x6de095829b11a2) (w 0xb8a2c3c55b1431 0xbc55c45b18656 0xa6c06b88d1119a 0x6de09581b70fee))) (q (q (w 0x16ce14082730c9d 0x1fea052c0a51275 0x20a2468c8030bd6 0x171246dc8310bd6) (w 0x179c477c5c3079a 0x240629b84e091f7 0x24163d585090f59 0x2414287850d1109)) (q (w 0x15242a78010920b 0x242e2d189528a93 0xe2a48ac27f0f29 0x24b61d083990a2e) (w 0x27c249bc2c30eb1 0x23144048a330706 0x17e44c5493f9146 0x253616188009287))))))) (q (q (q (q (q (q (w 0x2b143e982c70f9d 0x25b62c587de929f 0x225444e86fd1301 0xdbc48049738ca2) (w 0x1f924bcc50f0376 0x1ca24bec8850372 0x145c4fb45878b0e 0x260e46388789303)) (q (w 0x14ec23685091431 0x26562f38aee931f 0x12d247bc05311ed 0x268e24b89531622) (w 0x269e0e581dd0cd5 0x16624d9c1d10561 0x262c3b249b98a2e 0x1f6a4e7c2d1138f))) (q (q (w 0x27124e7c9cf052a 0x258c2db49e58192 0x1fd416589c692c7 0x14fc55349c7939e) (w 0x273e2ad850d04f2 0x1d944f9c0cd0561 0x1efc16582f7134e 0x19ac282885d139e)) (q (w 0xf7c14c829b0402 0x218410383db00fe 0x271c2f688650be6 0x1fd203fcb490566) (w 0x1fc4118295058e 0x344220837e80ff 0xdfe16688228403 0x6a434343db8be6)))) (q (q (q (w 0x2e7c28b885c8353 0x167428e88590372 0x44a1efc07f0fb6 0x2182282c0c70092) (w 0x1f6c4e383df07b6 0x17b41bf43db80fe 0x1f6c4e383db10ca 0x28ca1bfc44900fe)) (q (w 0xb443b243db8b06 0x1fe03f87db06fe 0x201a1bfc18506a9 0x14fc2dc43df83d6) (w 0x6a629e81a88cd7 0x1a1e21183eb0e55 0x254203fc07f0f45 0x10dc58b47658bda))) (q (q (w 0x1efe0eb89f28f47 0xc623edc3e714c1 0xbac2e143198c6e 0x1aec23647f58be6) (w 0x148c22488f69047 0xc403f485980fe 0x146446a407f90b2 0x21dc59c886c90b3)) (q (w 0x14ec2878a1e90bb 0x219628784da90c3 0x21da430c57d10c1 0x270c43b48d5941e) (w 0x162c1688a070f4e 0x25410e48f78b12 0x231c43b4095811e 0xb443d6858b134f))))) (q (q (q (q (w 0x23de2c488f7138f 0x1eea4fbc9631505 0x1eee47b82d10b16 0x146449582a716c9) (w 0x23dc219858b0f76 0x1e9405888d28f77 0x1e9c3d487af085a 0xb442c5857f0af6)) (q (w 0x27f63dd88f7083e 0x14642c5892f10cd 0x27f647b843313fa 0x15ec43988d310f1) (w 0x23dc20f858b0afe 0x1eec47b84330162 0x271c47b844313fa 0xac0a040b18b12))) (q (q (w 0xf3e032824b079e 0x1eee0dc853709b5 0x4ec0a084530251 0x1fb42c8882c8253) (w 0x20603f80808283 0x22ba196c07f0659 0x1fc0bf445380fe 0x22be03f894682ff)) (q (w 0x4247bc07f13bd 0x1fc38f401180fe 0x24ce03f89328e3f 0x22007c07f001d) (w 0x1fc51b400980fe 0x17ee03f85fa928f 0x289a0a7c07f029d 0x1fc19149c780fe)))) (q (q (q (w 0x277e03f8b328647 0xdf237cc07f0df1 0x1fc40c437d80fe 0x85603f82149033) (w 0x245a2a4c07f0a91 0x3d420b407f80fe 0x284c0ea87c481eb 0x1e4a48bc52d0a7e)) (q (w 0x1fe248cc91913ce 0x164c43b49e78b1e 0x16444f349fd8ffe 0x1eb42c787a693cf) (w 0x209c2c7882c9427 0x279e4f389fc9433 0x1e5a426c47f1099 0x179c43749fd8b22))) (q (q (w 0x2c44c84a2790e2 0x28be16887a48163 0x3ec05885ed15c1 0x179c2f588808163) (w 0x28dc4cb888e946f 0x28de2c7887a932f 0x28e62fb85ed1105 0x2232058c4930161)) (q (w 0x28e446d4a37946e 0x11ec2a58a3c91b7 0x291605889b89473 0x284a524c5230f61) (w 0x271a528c0310866 0x29442cd4a578df2 0x2c407d8a4505a2 0x291628b8b228163)))))) (q (q (q (q (q (w 0x106a082c1051249 0x27da528c03d0082 0xc457049f788c6 0x1eee2be87ba94bf) (w 0xedc007801106cd 0x259e150896694c3 0x832537c47b0b89 0x412106c1ff12ce)) (q (w 0x281c3b441058bd2 0x29de05887730b16 0x29ee3b985890edd 0x28dc2c4858b10ed) (w 0x259a541ca0f146f 0x2812217c42f15e6 0x29de53b8a878892 0x2a3e3d682cd1059))) (q (q (w 0x2a5e41882cd0f61 0x29de53b8a8f0b12 0x1da2547c4490a21 0x10ba557c7730b16) (w 0xb343d64ac181e6 0x2b2622489c2958b 0x29ea566ca37155e 0x2b3421980b11386)) (q (w 0x10dc4874ad38162 0x29dc0588acd15a6 0x16342c587f894ef 0x16343ff49d193a2) (w 0x274e4e98acd8b12 0x16e2569c90715c1 0x13c0404aa5954a 0x2b4e28b8ad2809f)))) (q (q (q (w 0x2b563b4858f0edd 0x286256bc4491575 0x2aea509ca13059a 0x284c5708a19886e) (w 0x3cc21b842e95bb 0x1e9405188d2885f 0xb34214810f0f5e 0x16742cd8993071e)) (q (w 0x10bc21b857f0af6 0x2b745098ae101e6 0x10a416687a88853 0x20ac0dc804a8853) (w 0x20b450c882f141e 0x284c214875d0f36 0x29dc058857b15a6 0x234e53b8a450853))) (q (q (w 0x2c4469898515a9 0x15d453b84290bd6 0xc2214ca770852 0x244456a45759592) (w 0x15d646385750162 0x10a241fc523107d 0x15d656784298aea 0x234e3ba8a390f25)) (q (w 0x1152509c2f50b85 0x164c3b444558de6 0x146405889070eb2 0x13404046f3940e) (w 0x2866086811301e2 0x1bce21486f30ae9 0x279a51cc00f0dd9 0x10a42ba86f3118e))))) (q (q (w 0x15d62248aae8853 0x2c42f68a0f0a22 0x223c2c588788de7 0x1eec29b8b2e93cf) (w 0x291643d87a710ea 0x1eec53bc5371541 0x29142c588890f62 0x15ec2ce89c30a0e)) (w 0x17b42f989e70de6 0x6f3940e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,2150098839976533167854894152990724),(4,128657491853445),(7,128657491853459),(8,128657491853475),(9,1008895386771816544),(11,1523770),(24,1384600),(34,9445881510102939951297),(37,563017030543646756),(39,783713206849839238),(42,756688309946753156),(56,1582216129874555527191914881269764),(63,869292046204256390),(64,95668115996806),(69,309517654397539377514107281445),(72,1004400035360940166),(74,1044950023857815697),(76,37782916796574630708224025),(79,117659959255191),(82,12544200349672429264915),(87,105565196967961),(88,7986389017),(91,534854477731978012912031408226),(92,99516003303448),(111,7822230225905956069522),(116,98964570120217),(122,65289927250954462520598674),(123,963857191877664914),(124,534854781217937638013594124424),(126,7140255034235639892578951104208921),(127,1616852746614145072),(128,38387232159458100209164333),(129,846776247090577541),(130,9408978994413086105734),(148,465521675725584822268471689356),(160,1035933479626268736),(161,12986944727638819987479),(163,14093884496544901898271),(164,25942680003083386629978382538154258800297690316804),(167,77380661164108104548483206),(169,129660762420795607546544150),(170,7969714099905545527432),(179,85837127659277656353087508),(184,292187098716354298092433571910),(185,1387164214124453908),(186,4686036001307274756144),(187,1582186419313723367543556622385158),(191,1013405584475758726),(199,940942028867007175288410570788),(208,1044931881915932808),(212,170159296342070071981092742891292193865734),(214,4686035998007800537113),(219,7121289989249538695222),(222,1135007721210282108),(228,572025879065829424),(239,9445602263833278390425),(246,12752183431),(248,13208337187768711438383),(249,10846928735012546469922),(250,6494042136800291741832),(251,463926290513502228),(252,954868686333313049),(254,1148545463831879849),(256,1031441424804159622),(257,1035923583082487970),(258,1035927981531652258),(261,1616862092127092795),(262,1040457420286271620),(265,309521886043736399437541646361),(266,77380661164111953040482438),(271,8412530538214551486492),(272,107900983327660189825122374),(273,106179065807071620372715647736749119029252),(275,14093884498194169970782),(277,1724948484660699181),(286,1715941283929243707),(292,13577299091390623768621),(306,1076457628526428294),(308,140754602549415),(309,125905424138373),(315,90673421170501635002310673),(347,1044961018638409861),(349,11437553315291882373142),(362,314473646569880363703126909010),(392,1026920782679572580),(396,89162965020890133151481862),(397,118210385723456),(401,869290396399935622),(402,107598382910851808959569961),(406,869299743993495686),(413,100066832850969),(414,1153061704621629599),(416,1144019321196298385),(418,38388006895682650980933681),(419,116560379936822),(435,887298196832829572),(436,109412279795844),(440,982954919004746136508650536964),(441,100067639099417),(445,120960776315013),(446,77378373754336013704208518),(447,7121298999746992775321),(448,1026937276964839556),(450,21878194247),(451,572025878663061589),(453,15436792007),(454,314473646200945482228935876656),(456,100067638968345),(468,15053020595190753755202),(469,923326993851793540),(472,986377388634980484),(473,1058434982672908420),(475,128657491853447),(477,12544182333624384331796),(479,12215287833),(481,129661279064764051601522700),(487,507612242114560930430376452229),(492,123159329734800),(493,1720444883556876371),(494,12913153249393756520478),(495,108203546859985421019308073),(500,13503584176538450182190),(510,9445872482560639344809),(511,20771662180295334282184937491929669652),(517,66498779121444518171295876),(520,4685950429615417294919),(522,103367511405016791560798230),(532,12885876789),(535,118211795673241),(541,108203214755541699262816303),(550,954868685662224433),(551,124826092304153396034289690),(553,1013416030708703366),(554,549711573031194237276901245062),(556,1661896990164615260),(557,972865490711134341),(563,943348697831724533325943808089),(564,309521886117595441023804940336),(566,1603338098971156525),(581,1135030266232471708),(583,37782916756040584928665625),(585,1384473),(591,128107467563177),(592,1008928926708973726),(593,1144037465621479582),(595,4605269957576641661647759859619637851299495942),(599,1044941227764777105),(600,4686036004056255488048),(604,29319919505400515398967321),(619,1144042962843959422),(626,12483289211),(629,534854781217969167059611959432),(632,534854781218009700555769921681),(635,96768365985945),(638,1153060608599883949),(639,8377209640306520406768162532155474),(640,314473646569911887251251060821),(641,139653614125156),(642,972865490979594373),(648,15504023768),(650,267898183850559459647635643346037609508232057520701444),(658,13134581738870691110980),(659,4612172439626294001684),(660,5152276789468475225108085965226110),(666,13134563722822712401961),(676,1067479020399337635),(678,15436816583),(684,8265010639267106627680),(688,815240603533221912),(690,131407344877742),(691,1144042963783704774),(692,815240603533221972),(693,9445872482560639459504),(694,8707732492637753811089),(695,124826276785104381853261853),(698,1144033616725991448),(707,38387379737915390433820708),(720,17181638825),(728,7121289991997915218074),(729,2576128492272046993798200681635846),(740,1139540462862344365),(747,1720444884026638398),(748,103367511432038939215175702),(749,1657381293090267177),(750,1157519670690938924),(765,9408708771837367287942),(766,14499438098204019703812),(767,14647012050793696116740),(768,25942680000359466078481550488527759928556655788036),(769,14610172612439680614406),(770,15089733908562725355524),(771,15089787958356128956422),(772,93394131737694472273362980),(773,127558718095493),(774,3514709),(775,3547421),(776,1860053724232958034),(777,1482810),(778,3219725),(779,141304223498304),(780,3318029),(781,3350797),(782,129661795582611912733114394),(783,14462598659850004201478),(784,128452869835063674763231274),(785,14794640053176776130566),(786,13134644787066249322537),(787,4612235510914080219156),(788,70125962651879894840049796),(789,10883930309550351187974),(790,3350811),(791,139103791751321),(792,1878068122742440018),(793,3285297),(795,3252519),(796,3547433),(797,3219755),(801,37783433354926297895436300),(802,3547437),(803,1582186420220897410657437207363590),(805,1153061708246114526),(807,2576128492272046993798200480104454),(810,3547445),(811,3449143),(813,314473646274691918979631038534),(815,3383611),(816,3416379),(818,3547451),(819,34897455101275552323140190044093742336648392548358),(820,3350847),(821,208915598884909),(824,8449581680388622983302),(825,3023169),(826,3547457),(827,14499618272979467206722),(828,38387896264763852340985897),(829,2150175607069896720337866078683142),(831,3252551),(833,262472608100405034159400132612),(834,66498890031610684440100996),(835,37783433282890147018514452),(836,1711437685778554909),(837,1896082521251922002),(839,12581116359116990382112),(840,3449173),(841,1062279495530088269697377804308),(842,7969961814378463568008),(844,3383639),(846,2393564522011669832017055712936006),(847,3514711),(848,774708206148550700),(849,309521886043776935682948923472),(850,3481959),(853,756693807639068712),(858,3514721),(859,1144003375592931454),(861,3416421),(862,3449189),(863,3121509),(866,262472608100405034160608231430),(868,3449191),(869,3481969),(872,1026909785281298532),(873,729668911339962396),(875,837765198806908986),(880,1035916984536039526),(881,963859390498111574),(882,4612235522459690565714),(883,810737003167514676),(884,864780198695960640),(885,819744202422255670),(886,729666712316706840),(887,1134996176338190460),(888,954852191243370580),(889,9482666904160840900661),(890,314470320990737138909272211462),(892,77378373722802569438535814),(893,1053962173800874068),(898,1724914395571945504),(899,120409073696900),(908,8412471988114417819676),(911,58337570675921678262050950),(916,1603340847884836900),(917,37783433282890696774795284),(920,1026913082406707240),(921,37782178872757490272149529),(923,7121298999746791547040),(944,92369177813047),(946,140200685936793),(961,118755578085440),(975,127005875314844),(977,125908511170713),(987,8032705742153564118512365650313222),(991,846776247090618501),(1002,2576128491667399616552897576304646),(1003,7969817686545936883848),(1005,12986944727638819971089),(1016,138553028739158),(1018,139104060186811),(1027,13208440778806814089254),(1028,1612358492500041798),(1030,1153061707172241598),(1031,314474552895314696800511041572),(1033,855784545655709849),(1036,58337423101966889293914246),(1039,4686036004056255488065),(1041,1878057676240756781),(1049,314467903545020866963161006102),(1051,15973802150),(1053,1135006621698654332),(1055,17181630633),(1057,17181761751),(1059,108203546859985970909691942),(1061,1153060607593291949),(1062,76473192162267170082390080),(1064,7971868418978875625020946746196004),(1068,127007888580761),(1070,8486493147195121516628),(1072,1603346895064113193),(1074,13134568224772870971428),(1096,56826413396900891879309452),(1097,208915598770235),(1098,3449141),(1099,1153060608667033781),(1100,2150158270771006118228631549427716),(1101,3416405),(1102,3481957),(1103,61146678563865986124268795509522808838),(1104,25942680003081725013854013281011702741382419578886),(1105,3383655),(1106,2941285),(1107,17181614233),(1108,3416445),(1109,8634071639123922493494),(1110,208915733127276),(1111,1148524020670529670),(1112,106390084249006641569333277),(1113,126035128867282862048190484),(1114,1711436583582261277),(1115,187470289600532),(1116,3121467),(1117,314473646569911892749279019088),(1118,140753059455129),(1119,14093884496544902397999),(1120,106390158035981836896362528),(1121,3137895),(1122,3383679),(1123,1761449),(1124,11806353092076257017885),(1125,106389051217824416216391709),(1126,100067705913398),(1127,37783433323401100503883788),(1128,1157525168248848438),(1129,626469296887594293143093444636),(1130,126459205959766),(1131,17181761765),(1132,2150158270771006118235229424582662),(1133,141295700672576),(1134,115457101795695840444506167),(1135,106390084249003342833516576),(1136,17181630677),(1137,2576168112700238546999185020272672),(1138,1603350193733672996),(1139,140752858054825),(1140,17181769881),(1141,1157541660923265108),(1142,959366236701114504),(1143,140754468577468),(1144,1013416029299327112),(1145,17181745377),(1146,954858789118541908),(1147,869299743725060230),(1148,139103792013465),(1149,140204712763580),(1150,92919873962120),(1151,1876184),(1152,13134644787616005259300),(1153,1876121),(1154,126459139391593),(1155,1900697),(1156,85838345315523856779345932),(1157,14093884498192760496190),(1158,70126110225840184721735812),(1159,1769641),(1160,1384601),(1161,84122707067016),(1162,810740296265924657),(1163,69823915700429827466960992),(1164,1026915284315185189),(1165,869295345141858454),(1166,869295345141883030),(1167,2190757759251544686370865824809028),(1168,140750373961792),(1169,70125667260751747770007684),(1170,1153061708312879287),(1171,141304223744064),(1172,127558718496932),(1173,16980443329),(1174,972895181216448648),(1175,1900757),(1176,1745065),(1177,869292046472691846),(1178,208915598639163),(1179,819738698622246936),(1180,127008090284182),(1181,12544200349672429223955),(1182,16980312257),(1183,124829560836994051875856485),(1184,959353042561581192),(1185,1144052858851164313),(1186,140204712984792),(1187,77380587377132909221904518),(1188,3137917),(1189,4686036004055584038967),(1190,1135007169977425961),(1191,105565331554345),(1192,17181253785),(1193,14093884496543493054526),(1194,238047824478228),(1195,140204712886460),(1196,16980123817),(1197,1148557009039663285),(1198,13577375654783514107984),(1199,129757943210197),(1200,8560149534498828394632),(1201,1535796200598241372),(1202,37782326356633139330547744),(1203,13356163204),(1204,725165861937872960),(1205,1414200106143932458),(1206,963869284827586612),(1207,13577290084191100600337),(1208,13577290084191100739601),(1209,11400650846886532259876),(1210,14093884486098132590654),(1211,118761551241349),(1212,13134644785965663854597),(1213,1153060607593291957),(1214,8486529193584326156325),(1215,102763306745121806009704468),(1216,15973802199),(1217,138549807513686),(1218,17181712537),(1219,17181630617),(1220,16980385945),(1221,2097305),(1222,2097367),(1223,4058747622506614882349),(1224,1144006672784990233),(1225,972895730301067417),(1226,17114833065),(1227,141295700901984),(1228,1950147153700044848),(1229,16980386008),(1230,7969961814377993765000),(1231,2097377),(1232,17181761752),(1233,520009946601979080627409948002468672241751),(1234,15369732309),(1235,126455179427926),(1236,17181712597),(1237,208915598884965),(1238,15101239489),(1239,4612172464367923232816),(1240,4612235516962534981680),(1241,846776247359185044),(1242,15101255873),(1243,37782178872765186853543961),(1244,2097383),(1245,12544339963460102823956),(1246,102763306790159455309414420),(1247,1900759),(1248,108864805871769),(1249,15503917225),(1250,869294244891959444),(1251,77378373745326065938858118),(1252,1139529467276009620),(1253,1144052858851360960),(1254,1711436584387567645),(1255,572025879065370665),(1256,139652339515511),(1257,139653413257335),(1258,114362364010649),(1259,1044931881915957401),(1260,1044962119425327273),(1261,118761685434463),(1262,1044953874764980293),(1263,9408708775685926494342),(1264,12544200349672563974164),(1265,999917878961709203),(1266,869294244891959449),(1268,1153060607593193629),(1269,1040453574210543766),(1270,208915733127260),(1271,11400650838089365364756),(1272,118761685827679),(1273,846776246755074181),(1274,13208332683067693391913),(1275,309521886043776930734474993684),(1276,114860497212360430954651668),(1277,108203214782563847118823462),(1278,819747499144962088),(1279,30830486412029406969200646),(1280,1134990677303025705),(1281,1720444884832018494),(1282,1892568),(1283,1892567),(1284,4103509997918718048664726944687801635594027014),(1285,100615514914840),(1286,2097381),(1287,1876183),(1288,1720444883556614203),(1289,1153060608666984621),(1290,14093884482798926413883),(1291,12544222866021097381913),(1292,534855083154316699033710788742),(1293,1053962173263822902),(1294,131407546204334),(1295,107598382910851810972770345),(1296,14093884482798926438459),(1297,13134568225872584024105),(1298,841868748213791599531883995161),(1299,1157541660923494484),(1300,314473646569911892749278756912),(1301,14093884494344469569567),(1302,13577375654233758277680),(1303,954855485616857113),(1304,1603340298196131876),(1305,1720444884832018526),(1306,1892577),(1307,139653413519479),(1308,70730204146695338711875608),(1309,1720444883556638779),(1310,1053962173263708200),(1311,846776247359012997),(1312,846776247359086725),(1313,1724945735411843154),(1315,810740296265826329),(1316,139653614125096),(1317,1720444884563222575),(1318,227057339383875),(1319,1720444884832141391),(1320,14497276039),(1321,1720480069539807335),(1322,12986944728738332057677),(1323,77378373745326065938833542),(1324,202317119479856),(1325,1139514621720789020),(1326,106389051217826065685323808),(1327,12886147125),(1328,1053962173263945860),(1329,13134568226422339739683),(1330,65139919988403118505392991128179048454),(1331,105564659392553),(1332,564532698138107373520033136656),(1333,202317388120143),(1334,1531274456747122755),(1335,1153060607526142109),(1336,1585320401323098191),(1337,115457101795695841518247991),(1338,815240603197538328),(1339,196271215165541),(1340,13134568228071808999492),(1341,1144040759390822424),(1342,138554102480921),(1343,8486317514509389709340),(1344,4612235518062315241552),(1345,139653413642359),(1346,128105185067060),(1347,1892505),(1348,17114661057),(1349,12544200349122673451028),(1350,105565330415641),(1351,15504023705),(1352,1035934024013185110),(1353,125906229436460),(1354,1031427680908771372),(1355,1144019869743693877),(1356,1876193),(1357,4612235514761900826665),(1358,107599010100150317097525289),(1359,14093884496544365551703),(1361,37783433336941040000933929),(1362,4612235518062315241520),(1363,4686036005156035559472),(1364,14765695124),(1365,8265105231901643972648),(1366,3991994022093162792976291258330381132134219782),(1368,1135009372893569078),(1369,117111142949012),(1370,1031427680908943508),(1371,125908578640020),(1372,14295793812),(1373,17114833112),(1374,954846687443263509),(1375,2097365),(1376,972895731307700377),(1377,17114833128),(1378,1035920280117583925),(1379,1391679362986426450),(1380,15503532185),(1381,139103322153113),(1382,126456052047991),(1383,105565331456053),(1384,16980304065),(1386,1035945572240908312),(1387,17114833049),(1388,864774695634247721),(1389,16980123801),(1391,16980287681),(1392,105564391800885),(1393,2097257),(1394,17181761749),(1395,1153060607526346940),(1396,13577299091390623776813),(1397,292187098568775839153142677552),(1398,17181761705),(1399,2097321),(1400,14093884494345342271579),(1402,2576170576490284032236265043787782),(1403,519972560238955430832119850388857202802694),(1405,103367511432038939215175750),(1409,17114529985),(1410,38387896264764402700894256),(1411,972894630655205529),(1412,196271215050844),(1413,140202028310681),(1414,208915598639149),(1417,208915598680155),(1419,15369699497),(1420,17114603673),(1422,1711436585126076507),(1426,14130692406402655993924),(1429,13208400242012121243686),(1430,17114603736),(1435,15101075625),(1436,120960709206164),(1437,17114341545),(1438,14056950469402760618022),(1439,1715941283929563174),(1440,38388006895680451890094105),(1445,138550612820022),(1447,864790645130166336),(1449,12147728507),(1451,139650124464182),(1454,4686036001307275001894),(1459,92918933798936),(1461,1612358492500041766),(1467,1008905833206022240),(1468,123157449801782),(1469,1157548257858814016),(1470,954862637677576276),(1472,1715940184417935396),(1473,1157541660788949056),(1474,1144014372990861337),(1475,37782326460230224276914196),(1476,1499194),(1484,4686036005155767099440),(1485,116554944135252),(1487,572025879065829412),(1489,846776247090651269)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2478316,get4 s2478316 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2478316 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x149c29f85370f8d 0x1bcc21447bb9232 0x1bcc50385748de7 0x15d605884290bda) (w 0x1bce44785891115 0x9c015824b0f75 0x20415f896704ce 0xd441a683530146)) (q (w 0x444087818d02fa 0x5c2ce88c7071e 0x3cc20d8041053a 0x274c54186f3086e) (w 0x17cc2ba8a7b146e 0x10a621480b10bda 0x15d6447858d1001 0x2c44dc898d15a9))) (q (q (w 0x202058c4291316 0x872214c18d02fa 0x8fa379c1ff1032 0x28e202dc54100b6) (w 0x1e3a2a0c0090022 0x8323ddc7cb05fa 0x1fa2106c1ff04d6 0x1bc2135c0b112da)) (q (w 0x1e9240cc0bb018e 0x20624b6c7a7070e 0x105439c48198196 0x27fa01ac0350072) (w 0x125c57d441587a6 0x279e06386e69373 0x278623280b513c1 0x27fe094815d0275)))) (q (q (q (w 0x13d2027c03b009d 0x1bc22e6c5810b9a 0x4a51bc1c703ae 0x1f3251cc1c703ae) (w 0x259c4c94a4588da 0x297624a8a5c92cf 0x171e24183090b8d 0x29ee262850b1539)) (q (w 0x2a0e3e88a210fbd 0x213254ec14d0825 0x14743e3484d88ee 0x2abe35288089543) (w 0x28ec28e870d0fc6 0xa744c980170706 0x290a569c7e50b3a 0xa7400b8a830b5e))) (q (q (w 0xfac28e87e3098a 0x1f943ee8ad30fbe 0x167428b859d059a 0x2abc3d54ad38892) (w 0xe0c51d851d0e1a 0x167414e8993002e 0x290c51d4aaf8f5a 0x131414e80170b5e)) (q (w 0x1e9c1f5851d0f56 0x1e942ce87ad155e 0x11242ce8ad30a2e 0x171c46487789477) (w 0x19d4296853b0f66 0x16bc18a87110cf2 0x1f8c14e80171506 0x1f7c48a84970a3a))))) (q (q (q (q (w 0x145c48382cd0fca 0x28ec48384491582 0x8b40e18a308b8f 0x7cc31a863b0bfa) (w 0xfcc5958259033e 0x18c435282db08da 0x1c2438686650d76 0x16bc18a8a150e22)) (q (w 0x1eac262829d002e 0xacc3d6851d0ab6 0x1c6c3ce89070a0e 0x112456087a70f2a) (w 0x241c28b8a3b0b8e 0x67e51d88a70bf2 0x1b2438589db1465 0x3cc4c983831012))) (q (q (w 0x964280882684b3 0x156c28e882b098a 0x145c224859d105a 0x209414e88050b5e) (w 0x966224859d033e 0x140620480a30555 0x195435d84dd06d6 0x16bc51987110e12)) (q (w 0x6e4262829d100a 0x1e6c416851d1056 0x125c2ce85070fa6 0x112412c8ac1104e) (w 0x11242ce8517033e 0x9662fc88a6833f 0x171e13f816f0e09 0x67a31ac3930225)))) (q (q (q (w 0xb343f0419f852a 0xa540cf87a91052 0x7b414e833e833f 0x27220f6c07900f6) (w 0xf6c209433f8196 0x1124487819e87b7 0x65e0cb8110833f 0xa540cf8a970fd1)) (q (w 0x81c524859c9193 0x67e224819f1192 0x1faa464ca49120d 0x1baa18ac317062a) (w 0x73c35547eb83c2 0xdbc26e49c983c2 0x285627185c293b7 0x1faa51dc1dd0d55))) (q (q (w 0x16bc30947eb839e 0x73c0f086e09507 0x276e0dd89da839f 0x2a5e486802f0739) (w 0x1faa4fdc1eb13f5 0x32418382b10536 0x2abe36285768fd7 0x44c13f89990e21)) (q (w 0xc5401185af0baa 0xac414b88cd002e 0x272c4ccc0c9060e 0x2b06224819f129e) (w 0x2c14569ca070ffd 0x7742d787b50a76 0x233413f8017062a 0x1fac15887fd052e)))))) (q (q (q (q (q (w 0x141c4e580c9060e 0x125c3fc894f0b3a 0x11240cf877b1582 0x173450147eb858e) (w 0x196435281eb0a1a 0xda22e6c6570e16 0x44c14c84170046 0x28fa32bc0c90562)) (q (w 0x1c142eb4659819a 0x1c160b7827f0ab6 0x1c163828a050ffd 0x1c1451fc2970629) (w 0x67c2248acf0f9e 0x23145088ad28e0b 0x5c18a83490cda 0x2b3c3e7827f052e))) (q (q (w 0x1c1424b87f902de 0x19b616387eb033e 0x1bd2054c0a91275 0x1c162eb85d50b5a) (w 0x1a7c1fc89dd1371 0x1c14384870f1136 0xfac52a84b307c2 0x1fae0cf8ace8e0b)) (q (w 0x19d413d81650691 0x8c38887930226 0x16bc35585d503ba 0xac414d80170532) (w 0x1e540648297060e 0x1e5c18b84490fd6 0x24ee3368775033e 0x9ec1a486731411)))) (q (q (q (w 0x77412887930a76 0x1eac52886ab0102 0x60c4e482990a0e 0xac42ce816502f2) (w 0x1e5406483070cae 0x125c3d389e3159e 0x24ec24884950936 0x1c6c3ce87a10892)) (q (w 0x1dd40cf8797062e 0x5e622489cb0cda 0x11940b78a8311c5 0x54c08b86128307) (w 0x7c41f382b90c0e 0x202459583850d02 0x1c3435a86a5096e 0x156c26285d70e1e))) (q (q (w 0x283c28387ad0f56 0x2aac210859d140e 0xc5c38d87a10306 0x54e3d2846502de) (w 0x1a944048383082d 0x1eb43d58a110e1a 0xa5c00b8517141e 0x124424b87a70b3a)) (q (w 0x2b3c3ca831702a6 0x67c336879702f2 0x2c1441641538892 0x299c415853b0a2e) (w 0x141c0ee81e10f72 0xa642d7859d0dd2 0xa5c158829b100a 0x1fac3e980c914b6))))) (q (q (q (q (w 0x54c3cd84490efe 0x20b41ef882a82f3 0x1c343528517141e 0xa5c40285af0baa) (w 0x147438241838b3a 0xf7c073816d1056 0x1ad435285d9096a 0x25d4387870d0d3e)) (q (w 0x1194396881d105a 0x60c4138a050842 0x13ea073c19f0fda 0x384352841d0706) (w 0x173450882bb0e1a 0xc6c24881eb0ab6 0x167414b8507100a 0x1f4c0738497104e))) (q (q (w 0x1fb422481790fd6 0x54c412879b033e 0x253c3cd40e19286 0x1fb418e8805052e) (w 0x3860a980e1033e 0xa6c017829906cd 0x2ce420485c10562 0x39e52880d10b36)) (q (w 0x384224819f129e 0x28842e3877a82a7 0x125c00b83151332 0xb1c4a787f9052e) (w 0x5b6224819f02a6 0xc14158829b1475 0xd2413d87930532 0x19d419f877502de)))) (q (q (q (w 0x1e9c00b8a210e22 0x1e5406880e7052e 0x5b43cb8317159e 0x272c0708449033e) (w 0x964070416d8892 0x5b40a9879a82f3 0x25d446183de82a7 0x102441683791056)) (q (w 0xa5c402831d01a2 0x1f4c543819f0fda 0x11240a988270fd6 0x5e4070816d0f36) (w 0x16dc35f832481c3 0x1fea0a9c5370a1e 0x20a43d4819f058e 0x112448780e181c2))) (q (q (w 0x5e62ad898e82db 0x60e1eb83d50bad 0xa6c3788a3713e5 0x14ec58242518532) (w 0x2f406686b684b3 0x3340f082b08573 0x20c416388c88577 0x5b60cf816d1006)) (q (w 0x1d4a0cfc51d09cd 0x11ec2a04307921e 0x5b452f4315890a 0xc961b684008637) (w 0x67a19fc90f0f51 0x97427a419f8a5a 0x12de2198768882f 0x1d4a27ac2c70171))))))) (q (q (q (q (q (q (w 0x171e27a85c18062 0x1d5a25bc4b70b35 0x17360b6831b0b8e 0x195e18d87e101d2) (w 0xd941af84df1081 0x19b606986aa89bf 0xa54339c4930f2d 0x195c382c2c905a6)) (q (w 0xc43c945cd8b9a 0x1c3e16987a88caf 0x1bba28cc5190435 0xc43ca47eb81a6) (w 0x23263ab82d31187 0x173249dc38716cd 0x1e3a2e6c5cb0686 0xc438d47eb8fd6))) (q (q (w 0x266601887a89287 0x1e4c0ee81cb0d55 0x71c0eb86a09373 0x287a0e8c9b903a2) (w 0x2722350c4c50a16 0xbbc3ba49b983b2 0x14ec2c347998f32 0x297c3ab49c9836a)) (q (w 0x27ce47f87e293bb 0x16ea502c447121d 0xa544ee4a0988ba 0x14dc40f49dd8686) (w 0xd841b284f2903f 0x207e284881e86c3 0x167250fc447162d 0x13a510c517088e)))) (q (q (q (w 0x5fc086811301de 0xb343d7404f888a 0x207c3f1417f8fce 0xb3440f87aa888b) (w 0x266c0bf88ff088a 0xa542e689dd088e 0x111456287e4888b 0x2ec4f34445852a)) (q (w 0x173451a844493cf 0xb4130804e888b 0x2a5c48684f70436 0x111c29180531382) (w 0x7b4463838b143e 0x17341fa85cb0686 0x270a027c44513ba 0x17340278261888e))) (q (q (w 0x44a027c44513ba 0x1d843ac404d809a 0x27761638800888b 0xb1c3d64a378f5e) (w 0xb1c3d54a3b8ffe 0x147440f87fd14a3 0x28ec4cd859d146e 0x1e5240fc5cd088e)) (q (w 0x11124cdcacf129e 0xc4027c04f103e 0x207e50285cc888b 0x173451a804f088a) (w 0xe061c08398809f 0x3ec4618705009d 0x13e02782d3059e 0x272218cc31903e5))))) (q (q (q (q (w 0x131455144458a1a 0xac414c866c8b9b 0x1e4c181829b03a2 0xd7c1b284d88cdb) (w 0x1e3c06087ea9187 0xf5c1ea865a8fd7 0x196e42983eb07a6 0xc624e4c5511435)) (q (w 0x174c01b819b062e 0xf4445188c5100e 0x2a0437b828304ea 0x168c4568b9f0392) (w 0x66e284855b0a6e 0xa0e3ab82610fc9 0x156c5cc827f0335 0x280c2628b248633))) (q (q (w 0x233614a88cc900f 0x26ca45ec5f71179 0x3244f349b385ee 0x6de17c81b693cf) (w 0x105221fc43f12ed 0x2a3433944158072 0xf7e2c483de8ce7 0x27ea469c3cd11a5)) (q (w 0x142408049778a16 0x76e0ed82b68203 0x261215bc2a30a51 0xe43ea45298bee) (w 0x161e28485868fab 0x14521ffc0b107fd 0x10844f045158afe 0x25de2c889768aff)))) (q (q (q (w 0x1452222c2790889 0xfb430e451587d6 0x27ee0e882b093c3 0x2742502c507120d) (w 0x286e14a89d3140e 0x286c3f28a0704d5 0x13c2c485cb0162 0x28de14c8a7e9437)) (q (w 0x1dc2523c2d3148d 0x13e252ac87901e6 0x21aa01cc039006e 0x142c2e644f98a3a) (w 0x296e28e876c8b9b 0x31606c80c50dd9 0x1d4a0cdc5890335 0xb1c3fb4a679262))) (q (q (w 0x11342d7825894ff 0xbc418280170f82 0x21b4284819b10de 0x94450f89c310d6) (w 0x5b42238a7f0f4a 0xd0c3fb83170b1a 0x286c2e382950b96 0x9fc0ba87fc84b3)) (q (w 0x19c20bac295058e 0x28fc0ba82c70e4e 0x171c12c8441052a 0xbc651a87fe82eb) (w 0xbc2012c0250225 0x130401242f1858e 0xa540ba82f0804b 0x172c1a185b51396)))))) (q (q (q (q (q (w 0x5d62e382590882 0x15d2178c98913b9 0xbc407089d101ce 0x172c1a1820702ea) (w 0x171c12c8441052a 0x229c01286d081c3 0x101c20482990536 0x9606884410336)) (q (w 0x960128a210f59 0x14c08984c11309 0x110406880e7880e 0x1c743384025804a) (w 0x272c2208025162e 0x11042e583430b6a 0x262407387ae804b 0x1e5a073c44101a2))) (q (q (w 0x5b42c689d310b2 0x964070802501ce 0x171c14a85cb0686 0x30c06a86ec804b) (w 0x13c21e876681c3 0x1d5a073c7570162 0x940738307059a 0x9450d87dc81cf)) (q (w 0x96616687a482eb 0x66a178c0b1009e 0x21bc43682f1040e 0xd0c2e5816d1312) (w 0x962178c0b1009e 0xd0c0b682f104c2 0x966058804f0b96 0x5b412c8a9910d5)))) (q (q (q (w 0x2c402785cb0686 0x2a120bac0e702ea 0x96648389150392 0x964103819b0505) (w 0x9ac21787ce8337 0x5b212cc5cb0b1a 0xd0c2e582591596 0x9640b6819b0fce)) (q (w 0x66e3f185cb0686 0x66c05889050631 0x94073817509de 0x9ae166819a84c3) (w 0x172c1a18a3502d9 0x66c13587ad0162 0x94073817504c2 0x98416687aa84c3))) (q (q (w 0x9407381750336 0x39c058881e84c3 0x39c0ba819b04c2 0x17c40bf4261804a) (w 0x172c1a1816d114e 0x5d40cd82610162 0x5d4498802501ce 0x66e54c816c82ff)) (q (w 0x9662e5834304b2 0x2c42e583430335 0x39c0ba817f04b2 0xbc1b34025804a) (w 0x39e2a1880e805f 0x5d615882990ad1 0xdec342417f8606 0x966058831a8337))))) (q (q (q (q (w 0x9861a182c90ce5 0x1caa135c1bf01cd 0x2322141c45d07da 0xb72164c0fb059e) (w 0x2692178c5af022e 0x201a183c9ed08ae 0x168c4d543178a12 0xc6e28e892e8633)) (q (w 0x23c02a80231251 0x1561bc839d072e 0xdec202837514c1 0x10f428e8054811f) (w 0x291c382802480ab 0x124c012437b804a 0xa8c00b402586f6 0xfb621288c086f7))) (q (q (w 0x130600580050dd9 0x25aa2bac2a30dc1 0x168c42f4225844a 0x169c50445c7949e) (w 0x169c22e89e08ce3 0x1a1601887b088bb 0x201e41c873911b1 0x214a407c02516ad)) (q (w 0x201a40fc3d315f6 0x1c14164480790a6 0x207e1ea881e8593 0x1662460c4650259) (w 0x109c25a48c99492 0xc962308324930b 0x15c2230c0ad12fd 0x1604432497f87c2)))) (q (q (q (w 0x30435b49cb8b6e 0x70c1b849d181a6 0x19ae2d4866a86e3 0x21aa4e9c9310f5d) (w 0x3ac08649e18a6e 0x3e607c810e9413 0x287e01285f30f71 0x17442eb825515e9)) (q (w 0x1876248861c8baf 0x154a510c42d0809 0x1ba251ac3ad076a 0x276015809d0346) (w 0x174a51fc9730555 0xc7e18f82db04b6 0x1dca51fc537147d 0x16c2523c0250592))) (q (q (w 0x16c617983230462 0xc8416e814b0ba9 0x293e2878aa48bab 0x27e644d88a913f1) (w 0x1e6c28a853714c5 0x231c41689051056 0x208440e8a07141e 0x161441386c70e5a)) (q (w 0x285c23083bb0d7a 0x27e435884bb0dfa 0x1c0c307812f0036 0x10040b589bb0b76) (w 0xeee056842708de 0x484000853f00bd 0x16941d4861b0c5a 0x16ec0a58085077a)))))))) (q (q (q (q (q (q (q (w 0x4bc45a86710b7e 0x1a4430786fd1182 0x12ec45883bb0d2e 0x208440e89f90d62) (w 0x5ac213846f015a 0x169429985b68003 0x16a414b880480bf 0x26240b641218b72)) (q (w 0x112455d88310b12 0x2cf20a5ca87105a 0x7242ad83190412 0x2c644188589173e) (w 0x5021ddca87105a 0x20142d486e5052a 0x298c1b682970a2a 0x228c35e897909b2))) (q (q (w 0x14dc09086f70dfa 0x20bc1dd882908c6 0x20b428584c50296 0x20ac4888a870f36) (w 0x240c3968821103a 0xa0413988d88243 0xeee543882c8283 0x110406880b7098a)) (q (w 0x20ac29b89070a0e 0x1cbc09088250402 0x29ea090c14b105e 0x2a343cd414b8d7e) (w 0x55c4ff43bd8926 0x6000877e82af 0x288a1f6c6b307d9 0x2c4262850b0442)))) (q (q (q (w 0x2b430684008443 0x100623785b70e02 0x17c425dc5e704b1 0x1d7402583ba8a67) (w 0x20142d481b905a2 0x186e2d78a728777 0x151c04e884d0819 0x14741bc895f1252)) (q (w 0x15740f484fa813b 0x13ee21b899283d3 0x162c34c88c507b5 0x8fc1e084e087b7) (w 0xd9c20245458a8a 0xedc0088009001e 0x1c244548688801f 0x8ac48540119216))) (q (q (w 0x45c08c82228457 0x88e2d782dd12d6 0xd741ab818d0659 0x151e2358b0c876f) (w 0x162e05885af0c21 0x63a28cc0530a31 0x1720c7c6bb1152 0x18fc2ff8619014e)) (q (w 0xb64042822f0c7a 0xeec54d80190abe 0x293c5188a630a8a 0x2a64415850f147e) (w 0x5b432286bd0472 0x190c57087030dfa 0x6cc13c853f0b72 0x81c058872d103a))))) (q (q (q (q (w 0x29e418882f0b46 0x5b21ddc0310f59 0x17fe2f985f112ae 0x186617985b1027d) (w 0x16e2316c5ed0bc5 0x1b822dcc2dd1172 0xac231ec1dd0396 0x334370463f946e)) (q (w 0x12437046438562 0x1a5e2f38abe8ce3 0x17dc4468a1b1059 0xe1c43b481d8bd6) (w 0xfb634883ec909b 0x21fc512816b08ca 0x26b443648b190ee 0x230616587ac9173))) (q (q (w 0x24a60e782990c85 0x257e5d182990dc1 0x17408f822f0475 0x18ec2fe867708ba) (w 0xf9c532864f0c2a 0x11a42bc836d0abe 0x14d44bc8a631202 0x1b2c4af87ad120a)) (q (w 0x1c0446286450d7a 0x1bdc38186fd0dfe 0x118c2d187c90b6e 0x14dc44681a70c7a) (w 0x17b431f829b10fe 0x21143a2878d103a 0x222c14a87ff10b6 0xd641aa826f0be6)))) (q (q (q (w 0x117202ec4cf10da 0x193c2fe86770236 0x157c1f383e314ca 0x298c2348a2d0af2) (w 0x21143a2850f12f2 0x1bdc462870110b6 0x1bfc36586fd0d7a 0x14dc23785a30b6e)) (q (w 0x1eb41c389a68237 0x17b443f888d0236 0x9bc14a87ff103a 0xd542f9888b00ba) (w 0x235202ec86d06b2 0x17b443f888d070e 0x47e2f9888b103a 0x221431f829b039d))) (q (q (w 0x17408f8884839f 0xac202ec35910da 0xbc55c411f81b2 0x1d1c37080d90562) (w 0x17411dc2990536 0x1176581888c80bb 0x1ffc2f9888b0236 0x11242cd8279052a)) (q (w 0x6143c6819110fe 0x17411d886d0f5a 0x11a4165876e88d3 0x11a63d682950ffe) (w 0x1eb414a82cb0ffd 0xa6431e86428bfb 0x17f43b786158536 0x1b82234c4690f92)))))) (q (q (q (q (q (w 0x33405e810903ea 0xa6c37040bd8562 0x2f4084c1d7038e 0x1743a384290512) (w 0x20740ca40bd88d2 0x11a203bc07d00ee 0x4ac51b41098212 0x8ec436805d00ee)) (q (w 0xd5c08482b1017a 0x223446388b080ef 0xc8c229878d0bda 0x1743a3835700ee) (w 0x1dbc234823b10da 0x20fc4584077817a 0x6043c689df111a 0x1dc1a9807f06fa))) (q (q (w 0x1d1c23480bd0ede 0x17611d886d00ba 0x1de02e8a0d1109 0x17b44468a0f1161) (w 0x73c11d886d00ee 0x1de252805d110a 0x1dc43f881d11e5 0x17411d886d110a)) (q (w 0x2f614d892880ef 0x17444280770ede 0x1de05e888480bb 0x2f614c843f0dc1) (w 0x42614c87bf0dc1 0xa4403a808d09d5 0x26d4223835d04c6 0x1dba03ac1910bee)))) (q (q (q (w 0xa64338408d9316 0x1e3422480c90226 0x2234445886d0236 0x17b42f980bd04f2) (w 0x1d443f808d069a 0x18543e481090f5a 0x17414a87ff0536 0x223202ec76f00ee)) (q (w 0x16a42d18817065e 0x1de0b4812e80eb 0x1ffc460849300b9 0x8fa02ec05d052a) (w 0x9f41f283c3003e 0x19dc311805908e2 0x1aa435682290c0a 0x25ac112831f0d4e))) (q (q (w 0x197c462864507ba 0x1c0408b8119023a 0x252c2dc86f70e06 0xc7429f85a9115a) (w 0x241454d87ac811b 0x4743628a0f118e 0x25ac18f82dd0452 0x1bdc32f88c505e2)) (q (w 0x2b3418e8a910a8e 0xbe43c688450e8a 0x205c2d482950ffe 0x1f2417d888b05ca) (w 0x2f643b805d05ee 0x2f444685ed1319 0x10f458140bd90ee 0x1094109886d0213))))) (q (q (q (q (w 0x205c2d482f90f1a 0xbec445853f05ca 0x2f402e82f70f92 0x107c109886c822f) (w 0x21fc2f78b031352 0x2f417c878d022e 0x16a417b87c90a7e 0xbec44582e5102e)) (q (w 0x84c45c411780ba 0x1f2429f80bd0ede 0xb9440b85a905ee 0xbe43c682fb1116) (w 0x5ac471411b80ba 0x46c43f846b092e 0x164c2d482f90f1a 0xb9440b831d017a))) (q (q (w 0x45c44682950ffe 0x17417d888b0ede 0x108c45c887e822f 0x2f43b78117084a) (w 0x242a08dc529022f 0x46c43f85471292 0x205c14a87ff063a 0x222c17c878d05ca)) (q (w 0x17417b87c905f6 0x45c224845d017a 0x2f62d788dc80bb 0x98451d89110edd) (w 0x17602e882d052a 0x16c411881330499 0x17fc2e241178646 0x2fc2ba411b85ea)))) (q (q (q (w 0xb441dd40cf819e 0x5a63b7805d0fca 0x17a449240cf819e 0x71e2f988a6832b) (w 0xb340e7c9110f59 0x75e02e87e502d2 0x26944be41f5905a 0x195415585230f5a)) (q (w 0x17cc44589cd0e06 0x32c453878d120e 0x20b4051805d0fca 0x5a4067881703ae) (w 0x17cc2f3816c819f 0x8a62d382828427 0x16945c381a90115 0x6a611484630b06))) (q (q (w 0x2e1c11dca0f12f9 0x1d140d4862710ee 0x1743f2885b108a 0x8ec15541a988c6) (w 0x1f9211dc05d0fca 0x1ffa126c05d0586 0x9363d6824d053a 0x1c0c43b86550475)) (q (w 0x205c2d489350c4e 0x118c05187ad049a 0x2c425282131116 0x8ee436805d0fca) (w 0xe740168b171219 0x148c02988c70716 0x33c0b484490476 0xa3419640cf9316))))))) (q (q (q (q (q (q (w 0x16c2126c35d06b2 0x33c0b441318262 0x98621a8694819f 0xa8408580470dc1) (w 0x3cc14f891d0852 0x56c03f42838e8e 0x44a146c13d06aa 0xa460c28053086a)) (q (w 0x2c44a2862f02d9 0x109c212885c82db 0x33c20342f1819e 0xe3c08742f5883e) (w 0xb0c3ff80f31326 0x1f94463859d0f5a 0x107c067887700ba 0x21b421082f10ede))) (q (q (w 0x118c49a410f85ea 0x223421b884c85e3 0xd5414689df021a 0x7d40c280cf0e8e) (w 0xcac21b8a18851b 0x22344d1881710ee 0x17b446286b505ba 0x1bdc38187010cca)) (q (w 0x1d403f85bb03be 0x454146830d02ba 0x118c0878747027a 0x1f9406782c30f5a) (w 0x1d60fa818500ba 0xfe408ac36b1381 0xa441c5887707d6 0x205c17886fd0d22)))) (q (q (q (w 0x118c087807505d2 0x33c0fa82c30f5a 0x21da03ac05d0fca 0x22c44283eb0f46) (w 0xb0c3d6853f02e6 0x1e3405a8b8713de 0x1743f2810f00ea 0xa2c27b413d88c6)) (q (w 0x2e1c0d3813d0f92 0x1eb403a878d016a 0x43c02e87e50586 0x223203ac1f508c6) (w 0xa0c43b83870eca 0x1d43ff80cf03ea 0x3ac14f86e0827b 0x614089810d0092))) (q (q (w 0x22c0cf897c82e7 0x6a41f78b87034e 0x11240b9878d016a 0x1d43ff813d0f5a) (w 0x1f9408780cf08c6 0x262a03ac1f500ba 0x222c05884a50426 0x1d602e87e500ea)) (q (w 0x21b40678441080d 0x168203ac16900ea 0xbfc27e408b887a 0x1c0436089ca819f) (w 0x4f6109859a821f 0x81c0b980cb0475 0x1743f282cd105a 0x5cc280848a82e7))))) (q (q (q (q (w 0x16dc1b587030caa 0x25f42d181530a6e 0x17b428e888d110a 0x1d422b859b0b3a) (w 0x4f444582cd105a 0x1743f280b1094a 0x1d448787ac80eb 0x247421440758892)) (q (w 0x5ce02980f304c2 0x1d43ff82c3039d 0x1760b4805d0fca 0xedc1ac828f0659) (w 0x464001407585d6 0x20b429481688007 0x17602e887f03ae 0x1e4039829d0dad))) (q (q (w 0x23320b4c72700f6 0x10ac20d419f800a 0x4a0d4c041007a 0xcd44da874f01d2) (w 0x1401e800b057e 0x67c393803f001a 0x75e27d8714839f 0x73e3938041039e)) (q (w 0x73c37482c903ad 0x10400680050016 0x69c47e41cf8e4e 0x75e01f803b0096) (w 0x87410d81d50525 0x1740eb87430a3e 0x1c8c166871d1592 0x1cc01f803b052a)))) (q (q (q (w 0xd0c2d4872700f6 0x2ba0ebc74b02d2 0x13041a18727052a 0x1b4a057c00d03ae) (w 0x2c1c380111032 0x1cfa008c00d000a 0xfd431380dd11e2 0xec002803d0016)) (q (w 0x3a426040dd8146 0x23d44d680130022 0x34002800b01ba 0x16a403d807900e6) (w 0xcd43a7830d02d2 0x1c9c01e803f057e 0x115c55440118e5e 0x1c2445485bb01bb))) (q (q (w 0x2c4d6801312a6 0x5a42d4800d000a 0xafc19a874f061a 0x1cbc393803d007e) (w 0x1cfc2fb899e82d3 0x440b486f1070e 0x2c15f83350e9e 0xfc0068005007a)) (q (w 0x67c0e7873b0e4e 0x463a580af0e5e 0x1c9c14a82cd0e45 0xfc291871c807f) (w 0x14006800b0dd2 0x2c35b80111586 0x7b201fc00d000a 0xfe393803f0b96)))))) (q (q (q (q (q (w 0x4601f8adb0021 0x130416880310e39 0x67c391800d0022 0xfe2f4897a8023) (w 0xe7422482cb0981 0x10401d800d06ee 0x112448640af8022 0xb2c391871511da)) (q (w 0x1401e80af0586 0x2be02080110076 0x5a636b87f50e95 0x5a20cfc2cb0021) (w 0x125c38580bd044e 0x10745b5873b0d92 0x128c28e84490e86 0x67c38a88f10026))) (q (q (w 0xf4005855b03d6 0x10401d800d000a 0x163403d807900e6 0x1d1a03dc0110e9e) (w 0xeb4057807b0a2e 0x2be2248b0280f7 0x1ee03d819f0e2a 0x2c03d82c70dd1)) (q (w 0x1ee008800d000a 0xb2435b8b190e29 0x340058005004a 0x5a459b872e82d3) (w 0xc20e7c07b0e3a 0xec29186290892 0x1ec38e80730082 0x65a03dc005039e)))) (q (q (q (w 0xec01e84411282 0xe6203cc07900e6 0xf2c020803b0892 0x65e38a807b078e) (w 0xe6c29182cb0e39 0x44020803b032e 0x1ee03d83c70796 0xe2a0cbc8d700b9)) (q (w 0x13bc10241cf89de 0x77e277856483af 0x1720f6c4ef0405 0x145c02e41f58a26) (w 0x81628d805c8407 0x1720ffc1ff00b9 0xe2402e42138ac6 0x8ee49c805c8437))) (q (q (w 0x1720fec1fd00b9 0x13fc02e42839086 0xa3e288805c851b 0x17216ecaed00b9) (w 0x281c02e42f595ca 0xcae2b3805c863f 0x1121a6c4ef0a99 0x1e7c02e404589de)) (q (w 0xe26277890486fb 0x1721c5c9c300b9 0x27ac02e438f906e 0xe6e42c805c8733) (w 0x1721ddc98100b9 0x2a3c02e43c38de6 0xf764ec805c8797 0x1721f2c4ef15a9))))) (q (q (q (q (w 0x83402e43ef922e 0x10764d0805c841b 0x172211c4ef1439 0x2a1c02e44538a32) (w 0x9459686b680bb 0x14006800b0dd2 0x11a616586ec88bb 0x1401e803b11e2)) (q (w 0x1aac008800d0016 0x1174002800d0016 0x5a4374445d966e 0x34002800b08ba) (w 0x67c35541698886 0x11761728016833f 0x14314851d0701 0x1cc1ec80410076))) (q (q (w 0x11a21c0c07b02d2 0x2c00883810892 0x2c355800d000a 0x1e21c0c005001a) (w 0x1adc1c081691616 0x1e600680050016 0x1bb2238c2cb0d55 0x340058079033e)) (q (w 0x20cc3684079800a 0x1bb402a80e3084a 0x1aac161801081c7 0x67e002800d0016) (w 0x67c37388ed01c5 0x4c020803b007a 0xe040d486e302d2 0x1aac00881eb00f2)))) (q (q (q (w 0x2e002800d0016 0x10f400582030c51 0x10401d80050702 0xc4002c16900e6) (w 0xec224839e8017 0x5a403983d90082 0x14291800b00f6 0x194c44a8692800b)) (q (w 0x2e23780b50556 0x1aaa006c0f50835 0x4607d82d30062 0x12d201dc5950655) (w 0xf3a01ec49b028e 0x48c09a893305c2 0x13a2020c00505e6 0x3cc22d407383ea))) (q (q (w 0x14040407992ce 0x206002832c80f7 0x992048c0050121 0x1445740e3800a) (w 0x4d600288f681eb 0x1c7a0a3c0050755 0x143834169800a 0x6a600283b2833f)) (q (w 0xec2132c0051245 0x141b342e1800a 0xcae002893285e7 0x17ea196c005128d) (w 0x140a74367800a 0xe0600289c6829f 0x1be2191c0050645 0x1410a43ab800a))))))))) (q (q (q (q (q (q (q (q (w 0x1fe002807e842b 0xf0a100c0050401 0x1421443b1800a 0xf0e00284548767) (w 0x102a082c0050209 0x140cd440b800a 0xede00283b68337 0x16c2017c005005d)) (q (w 0x1430c4429800a 0x45e002811688ab 0x932251c00514ad 0x14098424d800a) (w 0x5ce00281728263 0xcaa002c00500e9 0x1d612683b702fa 0x1306219893f063d))) (q (q (w 0x13ae3b582d11331 0x1b1a277c997157d 0x229c3b544fb9046 0x2dec55f44fd85a2) (w 0x1ea2277c4ef004a 0x262c3b58aef05a2 0x1406224841c89ff 0x13fc30b804f132d)) (q (w 0x2c444084ef10d2 0xd2c409807e809f 0xbae17583b68697 0x13ca1dbc2250445) (w 0x28e408f44ef8706 0x166227fc29b0026 0x144e2f985118406 0x1ea428bc2cb16f1)))) (q (q (q (w 0x13c3f0876b12b2 0x22042f9898b1102 0xb244c5876a809f 0x13c4148025132e) (w 0x14660e78054809f 0x15228dc29916ed 0xa3c50781cf121e 0x1672294c43d01f6)) (q (w 0x158e21e854d8406 0x2c0c41480310e1d 0xa6427f456581f6 0x7cc0a8862a89ff) (w 0x2dac501861b1466 0x1bdc0d788a3118a 0x5c3e2827d04e2 0xbdc0e488ad0096))) (q (q (w 0x21543d484ff05ca 0x20a42c485a30e7a 0x156c0278537004a 0x21f42b288830a2e) (w 0x13fe21e85630a52 0x1ea41648b3b1051 0x11bc4b184608a53 0x1184308868c8acb)) (q (w 0x1e24463887307d6 0x21a416488290ab2 0x13c2d184c509fe 0x1ea429488830b12) (w 0x2ad40ed851a8a53 0x14fc2b245678a3e 0x20f442a87fb011a 0x220c2c485a30e7a))))) (q (q (q (q (w 0xa5c00b851f1512 0x1f1402785590f12 0xb24414856705ee 0x21f414a84ff10d2) (w 0x1002046c7a90a52 0x7641f7807306d6 0xe2c20f85590f12 0xb7446d85a31052)) (q (w 0x21a416487a9011a 0x21ca039c04f09fe 0x21f429b831f0aca 0xb7446d85a300e6) (w 0x1ea42ac8789011a 0x21a41648829009e 0x1daa039c51709fe 0x23647f80730892))) (q (q (w 0x28a21f7c9030ed5 0x143429f82790ab6 0xb1c46d44018b46 0x1cc3b587a91316) (w 0x2e7c039876b1222 0x2de4027887d034e 0x1cc3b5805d011a 0xd441638828811b)) (q (w 0x148c2cd81130f52 0x1fec48384490092 0xa6c00980cd052a 0x13fe14c80730ed6) (w 0xac414c802f0811 0x145e14d80d10882 0x146a294c04b00b9 0x13fc04682b1019a)))) (q (q (q (w 0xaaa039c0730ed6 0x73c4e0408d8c12 0x90c091845489ff 0x73a28dc1690656) (w 0x2e7c2a64559881e 0x262a2b2c1bf009e 0x11241a1856511b6 0x20a4166833e8acb)) (q (w 0x1f1427584490aca 0x12c613c84b0867f 0xcfc2b2c90310f9 0x14c1d8433f89d6) (w 0x63402643b1840a 0x159e03987e0809b 0x69c27b433f867e 0x159c48884ea8aeb))) (q (q (w 0x159e0ea84f689d7 0x694009844908b5 0x3bc19982a1057e 0x1dac19f832b02fa) (w 0x1fec166882905a2 0x1ea403987e10586 0xcd41ad401389d6 0xb441f741a58bda)) (q (w 0x13ac3d480730fc2 0x6e45cf82028667 0x1cc3f084eb0f52 0x1dac4838565009e) (w 0x1f8427587a905a2 0x694441833f80e6 0xb0c3fd82cd1052 0x13ac3d480730fc2)))))) (q (q (q (q (q (w 0x143c04640138026 0xccc43e81b90a6e 0x25a43c4846f016a 0xb443b582cd0026) (w 0x1cc3f084eb0f52 0xcfc46d4013809e 0xb34009886909fa 0x13ac3d480730fc2)) (q (w 0x13e12081688027 0x13e027811706a9 0x5ec191832b1121 0x5a4125407385ce) (w 0x6e45cf411785ce 0x6960fa892e82d3 0x1e6a03ac2e700e9 0xf5c27942419262))) (q (q (w 0x17cc25d432387a6 0xcfe26281708667 0x148c22488f902d9 0xd6e495882082db) (w 0xfbe43180251041 0xcfa25dc5eb0bee 0x14dc110433f8a6e 0xf5c1e9851d10ae)) (q (w 0x118c1f5869c8443 0x111c42788530026 0xf4420f8441086e 0x13ae2ce83d507a6) (w 0x1d8c16880310f41 0x4a2b2c90309fb 0xa1452c45939312 0x228c35d86db08da)))) (q (q (q (w 0x142440486330d8e 0xf4c10382d70cba 0x159442b806f00ce 0xacc1a184fd01f6) (w 0x886110885e85af 0x168627e88bd1312 0x229c20f881f109d 0x217c2f9813d130e)) (q (w 0x1a7c38585a1044e 0x142c19186cd0d92 0xf5c05882d70f42 0x159442b84c507aa) (w 0xc341fe413d89fa 0x89c42f81830be6 0x11b43de83d507ae 0x1b1c36486bb0e16))) (q (q (w 0x1fcc16187a11012 0x215c1e980b1027a 0x2aec110413d8aca 0x1d943d0844911d2) (w 0x13f409e88630bda 0x1e840b684fc827b 0x4f609e8821059a 0x217c284853702e1)) (q (w 0x159442b84c5027a 0xf5c1e983d10162 0x81405884ea827b 0x23142e34171827a) (w 0x29c42f686af10c6 0x16d416484631042 0x213a0c1c4bb0026 0x17b44104221925e))))) (q (q (q (q (w 0x814497422790c6 0x60e213818285af 0x12ec00982d7109e 0x110e221801285af) (w 0x5c43b182d705b9 0x9620b8c13d0162 0x2b0c49585990be2 0x8140b8885f04b3)) (q (w 0xb343d04171827a 0x168c45d42d782e2 0xb761ea83d707a2 0x218c275c5ed0a01) (w 0x215c29b850f05ba 0x2c416b88211206 0x5c60b887a1027a 0x5c442f820304b1))) (q (q (w 0x4f41014171827a 0x60c00942d78b32 0x217c11081838976 0x1d8c16b84bb0666) (w 0x4f410180b102e2 0x88613f8a5882e3 0x4a16bc2c90ec5 0x17d400942dd8872)) (q (w 0x10e62f580128667 0x4a25dc5f10025 0x10c4009418b8316 0x13f62fb80128863) (w 0x4a223c4470025 0x61c00944bd897a 0x11f623e8012830f 0x4a0c8c1910025)))) (q (q (q (w 0x11cc00944bf897e 0x11d623a801288e7 0x4a0c0c1810025 0x130c00941938326) (w 0x122e252848a8027 0xf62250c4a50941 0x129424343d9894a 0x12262528488890f)) (q (w 0x17e2246c4a50919 0x163405e44a5894a 0x130e2c6861a817b 0x10020f4c50d03d1) (w 0x16bc2ea44018b12 0xee2f6803a8acb 0x43a2d0c5a90b71 0x241c16b410f8a6e))) (q (q (w 0x169e28988210406 0x12ec2cd844705ad 0x2084199859a85af 0x111c2cd43338886) (w 0xb5e16b83328b63 0x169c28689310f41 0x202c2d7865a8667 0x1f64561829710c6)) (q (w 0x108428385a7027a 0x214c16b8333109e 0xf4c2108afa827b 0x941ad433387aa) (w 0x14741adcac310c6 0xccc56f884e87ab 0x131419186cd0d3e 0xb5c09e83d510ae))))))) (q (q (q (q (q (q (w 0xb5e42985a70b1e 0x1e8416b82211041 0x131419188a30db6 0x214c2c783d510ae) (w 0xd6a09ec5a7027a 0x263409ec13d0a46 0x88601288630bce 0x4f41108ad11041)) (q (w 0x886218859a827b 0xf5c1e983d1067d 0x166a16bc13d10be 0x10e41f742dd85ba) (w 0x162418f432389fa 0x1532199c10910c6 0xb4c410433f8b1e 0x1e8419f88070666))) (q (q (w 0x1bc0368067121e 0x10f41d383a50746 0x215c28582d68667 0x243c3d0831f141e) (w 0xb5a19fc333087a 0xccc21e859d0a0e 0x1462199c43d0a9a 0xccc534828f1262)) (q (w 0x1b403380fb067e 0xe9c1d283a300de 0x15ec5404067887a 0x241c283853705ae) (w 0x1d8c02e820110ae 0x217c1eb83d100ce 0x19e0b887d9027a 0x80c42b858f05ad)))) (q (q (q (w 0x214c2cc85070a3a 0x1164535406d931a 0x215c16b85370af6 0x118c283851d0406) (w 0x4f442f806d0646 0x89a037c067109e 0x107c21982c90cb6 0x15ec483859d0ec6)) (q (w 0x1bc0368067109e 0x60c483876282e3 0x217c036806f02e2 0x19e033884f027a) (w 0x1bb2036c2c90f71 0xb2406980c10532 0xa64374406f8192 0x1be06080d300de))) (q (q (w 0x14ca09ec4971465 0x19c45041718be6 0x89e03386028307 0x181a16bc0670c3d) (w 0x19c1d4432380ce 0xcfe03386768667 0x23621adc06710a1 0x19c55643a380ce)) (q (w 0x5260338148874b 0x2bda038c06700e1 0x19c32343a780ce 0xf4603385148753) (w 0x22620bbc06702ed 0x19c11143d380ce 0xf5603385d68447 0xeda0a0c0670281))))) (q (q (q (q (w 0x152c4e4406780ce 0xf5e0c88078876f 0xfbe3b38031145d 0x7b2218c2fd0945) (w 0x2df20f6c2bf053e 0x80a15fc2f70cb2 0xc142e144598096 0xcf419583568a17)) (q (w 0x11243b3433d866a 0xcac07a83568a2b 0x166a07ac1810326 0x4741e941818886) (w 0x173c22741198232 0x1c4111811908be 0x292c00d85650dea 0x13845538585010a))) (q (q (w 0x218429a8a630a8a 0x143c54d8aa3119e 0x168c29d81b504f2 0x167a038c8c50cbe) (w 0x64e29180858886 0x166c3fb82cb0a29 0x113e57787a5052a 0x1e9222fc05d0ecd)) (q (w 0xaec378451992a2 0x209215dc2990536 0xf141ce4533859a 0x2ec35b43c5873e) (w 0x111c58b457b818e 0x169e27e81928b1f 0x16fa2dcc9110061 0x24c443845c78a86)))) (q (q (q (w 0x175614d800c8b9f 0x262c2ebc2d10ee5 0x17be16588028bd7 0x23242f587e9052a) (w 0x18c15286b68bd7 0x1ada2f8c2a3049e 0x10615181250082 0x135a027c2e7009d)) (q (w 0x1dca020c1270082 0x1adc05d85f5970a 0x18409d89d10056 0xb9c02780810652) (w 0x13e02084290546 0x27443f4857b0bad 0xa2c12187b10276 0x15b404085f105c6))) (q (q (w 0x10a415182e7009e 0x15ec2fa404f8082 0xf0c14e82a313a2 0x13c1e684d708a2) (w 0x1fa2020c0410852 0x1adc0ee81d31322 0x4cc3b9812500e6 0xa8c15b81850852)) (q (w 0x25c03d404f8082 0x841278231078e 0x48c35b802b079e 0xa8c032813f024a) (w 0x1154031819e8043 0x4c401084d7024e 0xb9c020851b009e 0x80c27e85968043)))))) (q (q (q (q (q (w 0x74c16187b08057 0x7743f4829d1006 0x1adc1198063022e 0x861518021054a) (w 0x13644ed836d07a5 0x17c53185b70b02 0x1adc0f089c48083 0x13e14c829b13a2)) (q (w 0x1f3c02fc1b70ef5 0x1b4c0ee811e80cb 0x130437b40738536 0x1ce14c8072812f) (w 0x21e25a80870965 0x38208bc2890765 0x3863ad87510546 0x3961f980e50825))) (q (q (w 0x27e2091c26d0845 0x2844408412588de 0x14c10b412790f6 0x1f5c03f41318696) (w 0x7ec1d9805309ee 0x4c64a884490262 0x3a099c387110d 0x6a41708147091a)) (q (w 0x11240e78a96801f 0x5cc29189311206 0x4c609883b100a6 0x1b8a09fca450fd1) (w 0x21ea023c047053e 0x5ce0988827004a 0x13fc0ff809513a9 0xf740e98292812b)))) (q (q (q (w 0x4c40ff81fd08a6 0xa8414f86e309fe 0x166a04ac173012a 0x27020b9c4470872) (w 0x136204ac095093e 0x131429b85a914ee 0xaf4489419f8a12 0xa8402382f3005a)) (q (w 0xbc47e41fd812a 0x2540fe82a1008e 0x44a023c8c7053e 0x2d445b402d805a) (w 0x8f433540958afe 0x7fe2128b4083fb 0xd5210bcb3f0631 0x8c6186831d08ba))) (q (q (w 0x15e02c805700cd 0x1bf432286bd00e1 0x16618c86f70e06 0x1c63e680250f71) (w 0x1c2119c4430839 0xa32038c43909fa 0x8f61f58421092e 0x1f0a121c9030f8d)) (q (w 0x1f342ad842f153e 0xa3c48c82aa849f 0x195416187b5049e 0x1a2437b8703118a) (w 0x17b427e87cd0b46 0x24443c982cd0f72 0x3443d980a30882 0x1772127c0cb0eee))))) (q (q (q (q (w 0xe92146c7cb143e 0x72454f8a2b0502 0x228c2ad8589098a 0x168c4d586f7118a) (w 0x2da151c05d0527 0x110429b82a5898a 0x80c283828d049e 0x1d5448387551542)) (q (w 0x1d52127c755114e 0xcd431642b79316 0x24441638792857b 0xa543d942e38eaa) (w 0x1ed44888793059a 0x15ca171c75505c6 0x156c5b588e50412 0x228c35e86cb0a9a))) (q (q (w 0x1bdc37e86ff0892 0x1e4c29b850f0b6e 0x93c3e084631222 0x17b43e685a30eaa) (w 0xadc14682e30f72 0xadc03887550486 0x16942ab8aa480e3 0x1b603680708487)) (q (w 0x166a042c4fd0109 0xa36221824f89fa 0xb2c3da42b780da 0x1c416887b3052a) (w 0xe32171caef0f26 0x3a2173c5a3068a 0x1c42f687cd052a 0x1b603682e3056e)))) (q (q (q (w 0x7ac31288a516d5 0x3ec1658656856f 0x1b603687b500e2 0x22fc043803d02ed) (w 0x1c624a85ad14ba 0x9540bbc0890751 0x199c12ac5730ae2 0xca621a899c85c7)) (q (w 0x15c21a2c18b06b9 0xfa20bbc57302ee 0xd2e26c8a79098a 0x15c21d8c637044d) (w 0x45c00243c38952 0x178419c84a0800b 0x5b43cd41178bbe 0x23e21e808e878f))) (q (q (w 0x6a21e6c27d12dd 0x9740f943cf8536 0xfa612f841687bb 0x222220bc49515e1) (w 0x17cc2f5413f827e 0xd7419c807e8847 0xdb41e8442986b2 0xbfc0364435898a)) (q (w 0x3f607e879088a7 0x12a22ac55b02ed 0x11762d487e9037e 0x6bc04483b103e5) (w 0x1c8412e831d0642 0x39c0e482171502 0x11742ad826b03fa 0x142426285370b52)))))))) (q (q (q (q (q (q (q (w 0x39e27e83448113 0x12c00f84350b9d 0x131426c86f71146 0x26ac37e86bd1186) (w 0x7e3a685370a12 0x18420f9c4fd05b9 0x1fa405881b1003e 0x12c26289ab0dee)) (q (w 0xc840bb401f8b52 0x16242e98a4b0072 0x2314365801f0ab6 0x26ac37b86ff1146) (w 0x81c26285090112 0x7e29b85a90686 0xd040af826300f5 0xd5a044c35906ba))) (q (q (w 0x10a41d983370512 0x118c20287dc82bf 0x13642db836b08ae 0x14dc49f86b90dee) (w 0x2daa131c5a3098a 0x1aec35288e50412 0xe3454f87090e1a 0x168c2ad82630fbe)) (q (w 0x141c2f684fd0fd2 0x166c49e87e70a6e 0x148c28e87950fc6 0x5a104c59d150a) (w 0x130c137830d0ad6 0x98e2ad85731406 0x22a40528b1d0081 0x106231889b0d76)))) (q (q (q (w 0x25da052c67f044d 0x279c3bc40ff81fe 0x5960b2816f0226 0x24341ce80930059) (w 0x148c4cd402d873e 0x1b2049c59d0412 0x89e296853b1426 0x28c06381490ef1)) (q (w 0x1f741a4832908c6 0x12421f8165125a 0x1c84150829f0dce 0x1f9c21c890f122a) (w 0x943f4859b0bce 0x183c04982090fa6 0xf841f183e70cea 0xdac2ae87030376))) (q (q (w 0x12c4d885cd0eae 0xb4c0cf8aa51356 0x143448a87d10b52 0x14dc21c890f0f2a) (w 0x1fa42cd85e70fce 0xa7410487d3004a 0x24e2a689f30126 0x1f3a0a4c2c90fa5)) (q (w 0x5242f682cb124a 0x5840f641658f2a 0x3da03ec33500fa 0x77c134891b0142) (w 0xaf403e84a1076a 0x5941b9807d8bda 0x17b4577814901f6 0x522050c4330292))))) (q (q (q (q (w 0x110c0508a851512 0x112404940a18126 0x286050875701ef 0x1fa407b80e90ead) (w 0x24e04984430142 0x1b2050c4630b6d 0x79c42340f7865a 0x21c16b4149899a)) (q (w 0x19a41934087917e 0xfa40a685af0666 0x25d41ed8a33082e 0x2314451855b098a) (w 0x126454e4161892e 0x166c25f838082cb 0x200a0f3c4fd05ee 0x115c07a81ed93da))) (q (q (w 0x3d6095848b09fa 0x1bf407a814f03d9 0xb2c3fc8a8b0d22 0x88417b8457015a) (w 0x4ac24581e709fa 0xe542cf40f587ea 0x4e22381110026 0x1bdc4628a030465)) (q (w 0x3d42d4877313da 0x4c186801708ae 0xd741ac832b02c6 0xbdc126814f0112) (w 0x1dc4165880081eb 0x4ac245801301ea 0x58c126814f0112 0xbdc1ac835d0656)))) (q (q (q (w 0x4c3a98751089e 0xa2c1ac832b02c6 0x9340a7808906ba 0x18c0d440f585ee) (w 0xa6c2b081570a82 0x4c07a847508fa 0x9340a780890532 0xd641ae832b02c6)) (q (w 0x914158406385ee 0xa6414d856102ae 0x18a07ac32b05ee 0xd7412680f50916) (w 0x1a1a031c2f706b2 0x1943fc8ab1015a 0x49c11940f59002 0x1bf446286911516))) (q (q (w 0x5c05688b50dee 0x49c53e8598824f 0x49c1658774824f 0x91409d412788ae) (w 0xb2c33641578562 0x115c11080f5024e 0x9340a782a7046a 0xd741458359061a)) (q (w 0xbdc1c08063089e 0x51c170848680c7 0xa6c0ab80d3024f 0x57414c80630916) (w 0xbdc1ac835d0656 0x53e06b815680c7 0x3e06c8403001d 0x77437682cb1199)))))) (q (q (q (q (q (w 0x8d400782b103a2 0x53c16e829b0532 0xcac0ae80630a2e 0x18e17b835d06b2) (w 0x51c170848d05b9 0xa6c14c82b103ba 0x100c2cd414f85ee 0x774234414f829e)) (q (w 0xeac0db817503a2 0xfd428b829b029e 0x18c17b8299046a 0xac40ee8126829f) (w 0xa640c5829b026e 0x12fc2cd413785ee 0x18c0a781370916 0xa6c520812680c7))) (q (q (w 0x49e17b82990916 0xfd41588175001d 0xb2c455400f8536 0xb84376848d052a) (w 0x7740e881470352 0x49c28b829b001e 0xbdc14c806309fa 0x44374400f846a)) (q (w 0x18e28b829b0dda 0x49e0a382e10919 0x18a09bc1210eb9 0x72c0ee800f055a) (w 0x484546875c828f 0x55e1fa817e829f 0x9040078295029d 0x54001414f801e)))) (q (q (q (w 0x197c2d082db04ea 0x259409384c9098e 0xa6405b86f7061e 0xa5428389ab0f2e) (w 0x241c3d587310536 0x1d4c220820101a2 0x115c3ba816f0e0a 0x16a438d879d046a)) (q (w 0xa5c00b89310f5e 0x24c411a866d029e 0x2de0a381568007 0xd2c093c25b05b5) (w 0xcfc2f286d5061a 0x1494246844b08a2 0x230c2aa836b0792 0x55e5838750828f))) (q (q (w 0x57613f834902de 0x8b438b811d05bd 0x1b6431d833f0646 0x230c292834b0daa) (w 0x4bc00d860082ff 0x102458380a30e26 0xc4c0bf815702de 0x230c0a3815d04be)) (q (w 0x19d430786bd14c6 0x1bf41f183e70cbe 0x26bc55286f70e06 0x115c29b850f1356) (w 0x6e2d4827f004a 0x51e14a82c70ff9 0xa544ee401b8036 0x10f400b801b02af))))) (q (q (q (q (w 0x6c10084f48037 0xc0a78297046a 0x53c00182d3016e 0x6e0d081d68007) (w 0x1b205bc53705cd 0x128c036414f83aa 0x13145218a3282bb 0x686098803082ff)) (q (w 0x1320dbc68f0afd 0xf640c684f1017e 0x27040298375073e 0xf6205fc43d0a46) (w 0x14c016839f078a 0x148c49880310892 0x13c40aa804c805b 0xddc1cf83d9031a))) (q (q (w 0x148c22489c100a6 0x13f40168031009b 0xb620781cf0342 0x1db207fc50f01fd) (w 0xc03641558592 0x6360e6806c8007 0x1d420e6c31d0455 0x240c44441d1862a)) (q (w 0x75e012882a83ab 0x50455741e79112 0x10440f441ed8a62 0x126c1d284cb0c9e) (w 0x156c1f383e3092e 0x95c2b841e98a1a 0x7d430542098af2 0x27a43a8422b83c2)))) (q (q (q (w 0x24f2116c45708ca 0x110c55d42338886 0x8cc3ae80250ee6 0x91609a83568483) (w 0x1d72126c27915d1 0x1dca12bc02512b2 0x1b212bc257132a 0xb34505425b860a)) (q (w 0x9ae12b875304d3 0x1b43a88abd03ed 0xbec17f83010eae 0x5fa135c26b0eba) (w 0x1d6c24b82758b5e 0x904082829d0ee6 0x4163b483eb07ca 0x9ac08282690eb9))) (q (q (w 0x1d4c219843d0ece 0x652082c59b04ae 0x41452d407d80fa 0x943ae41058b32) (w 0x6562f385f30ee6 0x4160ca81050a21 0x95e4bd88ef0911 0x11445183df0ee5)) (q (w 0x15841fd82570d1a 0xbec15882990146 0x1d644bd8241045a 0xfac49e841f020a) (w 0x8b63b3898d0ed2 0x1dcc2aa8045022d 0x1ae445183df12ee 0x263411681a70e52))))))) (q (q (q (q (w 0x170c296897b0482 0x8b6082875905f6 0x1db41168aef0ea5 0x8b62cc82030a3a) (w 0x9062f9893d087a 0x1f72134c2b90561 0x26c089426b889e 0x11c3cd409b8222)) (q (w 0x92c03642898fda 0x1600282ea8497 0x6de2328497036d 0x9441385f30009) (w 0x82c5b5400590f6 0xab627d8b6a8417 0x43215ec447049d 0x61405d843701da))) (q (q (w 0x2fe0e780be81db 0x25ec17d804504ad 0x9b40ef40458bd2 0xb762218b0285af) (w 0x1b216fc2f700d9 0xbf403642e78606 0x7760ee806c85d7 0x1b20e5c1cb00d9)) (q (w 0x74c03641c5838a 0xbb6176806c83a7 0x1b217bc2350615 0x153c03642fd8aa2) (w 0x78e11a81e285ff 0x1b2145c28b00d9 0x8d42a943038612 0xc262a5806c860b)))) (q (q (w 0x1b2123c24700d9 0x1840364287850e 0xc2e2e4806c80c3 0x1b218ac84b00d9) (w 0x1cdc03643278656 0xcb61b3806c8657 0x1b2199c38100d9 0x1524036434187fa)) (w 0xd2e4d9806c868b 0x1b208dc11b00d9 0x8d422640cf819e 0xdd632c806c86cf))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,58034195288656483206037529),(1,77078319154858387286269996),(2,76776124561903385564094550),(4,128657491853445),(5,37782916756040582982565917),(6,7969961822626277163154),(7,1135028615085727917),(8,729663412841750553),(9,9445732852827765784672),(11,1523770),(13,574459190847246546381508247655),(15,628931877269358629105288650811),(16,9371815286988483043454),(18,1040449),(21,118760208646240),(22,1157531218448539735),(23,108312969625746),(24,1384600),(26,12618536781614682906631),(28,13208400238713586335751),(29,9482680415509814976614),(30,7748752016770491319457928920629279),(31,1148557007965921461),(32,4649875533023782958030280638858654600973721606),(34,631425892415923346991058051169),(35,100616656592982),(37,563017030543646756),(38,567041222829833496548611399777),(39,9371977419874140135550),(42,1031441425945133208),(43,6368991072266166685352901621161990),(44,314474552636889119889436254214),(45,11068393247788337758237),(46,1253478),(47,869294795787780124),(48,86321394720812),(49,7859177769894965166212),(50,869294787264938012),(51,52174774864004437486410970080760348676),(54,1409068),(55,105565264257173),(56,34897276695313299038181992643786822059793825595398),(57,7859159751647628066844),(58,1153027620029702297),(59,85837127524166368393043980),(60,972895729294246041),(61,11678236816),(62,5172640911275706977371861755420769),(63,106114751733918),(64,106115691405456),(66,15570837600),(67,4371466068857265312362171464153744434354438150),(68,633902074024950221149574529175),(69,17181614249),(70,309517654655852345187541221396),(71,128657626185941),(72,122607426191521),(73,1474612),(74,3579060210200035491869),(75,1715989664051970149),(76,37782916796574630708224025),(77,972865490711109768),(78,9335083944373252522048),(79,117659959255191),(80,14020088513050138386517),(82,1472702368930988038),(83,76776087569268418592219177),(84,12544200349672429494291),(87,17114341529),(88,974901),(91,314474552710833743065107857495),(92,99516003303448),(94,1720444882952609847),(95,529902719235300197163447672929),(98,7859128216003466666008),(103,1153060608599924780),(110,14295400541),(111,7822230225905956069522),(112,7858997604461138116632),(113,131403519107230),(114,103367511432038939214929939),(115,869298093987962976),(116,98964570120217),(118,968380033294082195),(122,41875022780781108383738734207155208217),(123,9445872482560169476140),(124,65289890285392777876488328),(126,479174404018149347644242090223434335485977),(127,33249445000048514215313449),(128,4685936921014551617581),(129,846776247090577541),(130,139100503080984),(132,17114505409),(135,15790975932580309049380),(138,108862993801285),(139,77380661366790431497003105),(140,2150123604822501335320604474130436),(141,9335043396029660446764),(143,959370086870974597),(144,105565264224320),(145,131407545884775),(146,15385147555811403472916),(147,11585104778471194189871),(148,465521675725584822268471689356),(152,106115154387097),(153,76170738923031384329740373),(154,106115691372688),(155,105565263495192),(158,14093884496543895789655),(159,107603769918611123631800423),(160,262470491963644311155090112518),(161,12986944727638819987479),(163,1026920227554205737),(164,108203546859985970909224995),(165,14056981990751726837801),(167,125905424130092),(169,37783433323425291303297065),(170,125354526933057),(171,1135006620221710377),(174,9445602263833748152364),(175,9445881489759759835289),(176,309054892208577985232526148480619980215078353317134390),(178,846786653761943454492775669791),(179,85837127659277656353087508),(180,4686036001307274682409),(182,139099563565109),(184,17249050677),(185,17114013792),(186,846776246755106900),(187,61146719138589014755664309916912566278),(188,4685936921012739637293),(191,38387896309799849084829778),(192,2097248),(193,3166831053069703132748883200831401373210902534),(195,88521223381088),(197,106113677893728),(198,125905155678252),(199,126035128867289459990429732),(200,106113677860960),(201,17181253728),(202,141304223957016),(203,17181745254),(205,990910679572979874),(207,563006585048694843),(208,12953510057),(210,15369674854),(212,129203489095812),(214,4686035998007800537113),(219,314466089676631061455127707677),(222,1135007721210282108),(226,92919806844972),(227,139102516682905),(228,572025879065829424),(229,99516876611628),(230,314474552637028746871987167277),(231,14362927207),(232,9335106465116073459736),(233,92919806599212),(234,139648245416036),(235,125357211508836),(237,1044961018973954181),(238,99516876365868),(239,131407344418919),(241,8412471993069535789101),(243,139653279121508),(244,59485528969579631764890265624804401158),(246,33615931604928029568897376888549923170926677180422),(248,13208337187768711438383),(249,14295769184),(250,15638241382),(251,463926290513502228),(252,954868686333313049),(254,4686036001304657485869),(255,4686035998007800078361),(256,125908377051289),(257,1908838),(258,15637749862),(260,1657384043480219695),(261,4685936921013343707174),(262,125906363687014),(265,140203772993638),(266,9445881489759759892637),(267,572025879065829414),(269,14430036070),(271,8412530538214551486492),(272,17181630560),(273,427415755685924351888678689426734409891844),(274,11585127269531094720547),(275,1153060605378011237),(276,562999987106652180),(277,125906229174374),(278,77380587462706800236888088),(280,58337349310482044408029239),(281,16980123744),(285,118761685434470),(286,1022608594833284245517178167381),(288,1139516820744765464),(289,4612172466017996169264),(290,9445602263833748308112),(291,130304007512108),(292,13577299091390623768621),(293,6936768498718703976492),(294,13577299091390623752233),(295,14497095776),(296,7822266263499940503636),(298,61146719138589014755740871110577864710),(299,5192923322088985488732232480948321),(300,16980443189),(301,139100905971756),(304,968374535937269896),(305,520012606335923392832252825129225061982263),(306,8560262116790984835204),(308,76773726336542370765676670),(309,140751716122676),(314,38387748668292165016371259),(315,90673421170501635002310673),(321,17181630566),(323,106114751782956),(324,7084238822330750910504),(325,106114751733804),(326,1581152),(327,15369699430),(328,7932969239342459592852),(329,2576175536109455283086461042499590),(337,3103523143911453302095139758743558),(338,534854477731978012912031424613),(342,4685936921012739612710),(347,38388006922709194332610601),(348,9371761230047717007486),(349,8449563652246218154068),(350,12953264224),(351,64080189698034449329102932),(356,532505),(362,314473646569880363703126909010),(363,131407344558183),(366,17114341472),(367,106115557138476),(368,120407396073604),(369,2341928568337607267378499066603240957905664653631351406598),(371,103915996815404),(373,106115556941868),(374,103916399665196),(376,1711436584387780667),(377,108312768168068),(378,17181614182),(379,9298023808194401501229),(382,139104127393836),(383,130307497500716),(385,139100905775148),(386,1067481769849749549),(387,1711493766777397373),(388,139104127639596),(389,1139540462862344236),(392,1026920782679572580),(394,1153060607593291820),(395,38387896264763852810911806),(396,208915733127269),(397,1876181),(399,1761382),(401,1841997538375368710),(402,102762421346443917250895892),(403,106114751643692),(404,968374535467466888),(405,7121298999746523037740),(406,1148524019999572012),(409,9445602263833748176940),(413,100066832850969),(414,77380661164111953510375585),(415,1769972933713297474),(416,9445872482560639311916),(418,1067479020399255596),(419,116560379936822),(421,869294245227429932),(422,14564253799),(429,973128469113632278444939690020),(432,13208400242012188368963),(435,954868679756357677),(436,109412279795844),(440,119989614136321549866778630),(441,100067639099417),(442,846776246016712748),(445,1335354),(446,100616656617574),(447,7121298999746992775321),(450,21878194247),(451,572025878663061589),(452,125355600715879),(453,14496899174),(455,15973269606),(456,100067638968345),(460,999917878961684582),(461,117109331009638),(465,262470491963644309505084358662),(467,63473212919794364041416990683211890694),(468,158471136067117589551607054342),(472,1328587180855132166),(473,106114550341785),(475,9335119974267702583350),(477,15973671014),(478,105565330604057),(479,12215287833),(481,111225234174688041045319773),(483,9334917276542423179304),(485,15369183334),(486,13577290084191100575761),(487,129204764295300),(488,487301631484059934702458344171486427791364),(489,262470491963644302907209203716),(490,519972560543223766163619605086582148825094),(491,7969961819877565210720),(492,114912656490593),(494,10846969271807239315490),(500,108203214755541699262930991),(502,103065612032041606598361113),(503,116558433779765),(511,2535603288355037357266215996137492),(512,4686036001304657371177),(517,8117526748223207784580),(520,4685950429615417294919),(522,459406197741830160),(523,14093884494345342296155),(526,17181638758),(529,1144053406526062617),(535,118211795673241),(536,1153027619761266845),(538,487301631484067362342694024927938430943236),(540,17249067104),(541,108203214755541699262816303),(545,1777760),(546,572013784303247401),(547,14563876960),(551,140751716917332),(553,139101174472748),(554,500916747792812263612322780468037785206790),(556,1049407440842170404),(557,972865490711134341),(559,116555078336536),(560,12544348967910376710169),(563,943348697831724533325943808089),(566,1603338098971156525),(568,6198835672179251011609),(569,139103053766752),(580,8154442781860312612961),(583,37782916756040584928665625),(585,1384473),(594,1157564759123951713),(595,4605269957576641661647759859619637851299495942),(599,1044941227764777105),(600,38388006945228844958064681),(603,140747689607192),(604,29319919505400515398967321),(605,17249050720),(606,122610379333728),(608,1860104852127826021),(609,1720444884026351671),(623,1603406818917769252),(626,12483289211),(629,140200685805670),(631,108206203191135883687157858),(635,96768365985945),(636,128107332534356),(638,17248559200),(640,17181122662),(641,139653614125156),(642,972865490979594373),(645,1153060608666935469),(648,2097254),(649,16980123750),(650,119311239381016),(651,117110606307481),(652,1153038063107735592),(659,4612172439626294001684),(660,689119470652530724),(665,954868679756390441),(666,13134563722822712401961),(672,1053962173263577112),(674,881503981245039526144649830436),(675,1711436584387452957),(678,1769574),(684,13355507799),(688,815240603533221912),(689,1744998),(690,14094726672423999463455),(691,1031421083302305945),(692,815240603533221972),(695,124826276785104381853261853),(698,96768365895717),(703,12544222867120810532893),(707,4685959440113609343012),(709,15237582615918338859061),(711,125905424031840),(713,16979796064),(723,12953395296),(728,17181122656),(729,2576128492272046993798200681635846),(732,169),(736,10200875032),(739,1711436584656273453),(742,4612235514213554298921),(746,7969961822626277400728),(747,1143997876691968041),(748,103367511432038939215175702),(749,1657381293090267177),(757,140754535039001),(759,1144014369366286361),(768,25942680000359466078481550488527759928556655788036),(773,127558718095493),(774,3514709),(775,3547421),(776,1860053724232958034),(777,1482810),(782,129665521951015591628914714),(784,128452869835063674763231274),(786,13134644787066249322537),(787,4612235510914080219156),(792,1878068122742440018),(794,8597155624180797087892),(796,3547433),(797,3219755),(802,3547437),(805,1153061708246114526),(807,2576128492272046993798200480104454),(810,3547445),(815,3383611),(816,3416379),(821,208915598368813),(825,105565330522137),(826,3547457),(828,38387896264763852340985897),(829,2150175607069896720337866078683142),(831,3252551),(833,262472608100405034159400132612),(834,139648178307112),(836,1711437685778554909),(837,1896082521251922002),(840,3449173),(843,17114833109),(844,3383639),(848,13134568225872583958569),(849,309521886043776935682948923472),(850,3481959),(853,756693807639068712),(858,3514721),(859,1144003375592931454),(861,3416421),(862,3449189),(863,3121509),(866,262472608100405034160608231430),(868,3449191),(869,3481969),(872,1026909785281298532),(873,729668911339962396),(881,963859390498111574),(882,4612235522459690565714),(884,864780198695960640),(885,819744202422255670),(886,729666712316706840),(887,1134996176338190460),(888,954852191243370580),(890,314470320990737138909272211462),(893,1053962173800874068),(908,8412471988114417819676),(916,1603340847884836900),(917,37783433282890696774795284),(920,1026913082406707240),(921,37782178872757490272149529),(944,92369177813047),(946,140200685936793),(961,118755578085440),(972,6973684503757633945628),(977,125908511170713),(987,8032705742153564118512365650313222),(989,9298028311789867204636),(1002,314468810017993117254992379920),(1005,12986944727638819971089),(1013,9297974253752610160668),(1016,138553028739158),(1028,1612358492500041798),(1030,1153061707172241598),(1031,139650123964470),(1053,1135006621698654332),(1072,1603346895064113193),(1074,13134568224772870971428),(1097,208915598770235),(1098,3449141),(1099,1153060608667033781),(1101,3416405),(1102,3481957),(1103,61146678563865986124268795509522808838),(1105,3383655),(1107,17181614233),(1108,3416445),(1110,208915733127276),(1113,126035128867282862048190484),(1114,1711436583582261277),(1121,1603340847951945795),(1122,3383679),(1123,1761449),(1124,140754535039016),(1125,106389051217824416216391709),(1126,12147785782),(1128,1157525168248848438),(1129,76473302842704113206362140),(1133,141295700672576),(1135,106390084249003342833516576),(1136,17181630677),(1137,2576168112700238546999185020272672),(1138,1603350193733672996),(1139,140752858054825),(1141,1157541660923265108),(1143,140754468577468),(1149,140204712763580),(1153,1876121),(1155,1900697),(1156,85838345315523856779345932),(1158,70126110225840184721735812),(1159,1769641),(1160,1384601),(1165,869295345141858454),(1167,2190757759251544686370865824809028),(1168,140750373961792),(1171,141304223744064),(1173,16980443329),(1176,1745065),(1178,208915598639163),(1179,819738698622246936),(1181,51082724260942368998072344),(1182,16980312257),(1183,124829560836994051875856485),(1185,10200875015),(1188,3137917),(1189,4686036004055584038967),(1190,1135007169977425961),(1191,105565331554345),(1192,17181253785),(1194,238047824478228),(1195,140204712886460),(1196,16980123817),(1197,1148557009039663285),(1198,13577375654783514107984),(1200,8560149534498828394632),(1203,972895729294188676),(1206,64685353525544478472675368),(1208,13577290084191100739601),(1209,11400650846886532259876),(1211,13208364209366676987945),(1213,1153060607593291957),(1215,1657439569220305000),(1217,138549807513686),(1218,106389051217826615239376921),(1219,17181630617),(1221,2097305),(1222,2097367),(1223,4058747622506614882349),(1229,105565331554472),(1237,208915598884965),(1239,4612172464367923232816),(1240,4612235516962534981680),(1243,37782178872765186853543961),(1244,1031423831544315944),(1246,102763306790159455309414420),(1247,1900759),(1255,572025879065370665),(1257,138552760303656),(1259,1044931881915957401),(1264,1026937271662518356),(1265,999917878961709203),(1266,869294244891959449),(1270,208915733127260),(1272,118761685827679),(1274,13208332683067693391913),(1275,309521886043776930734474993684),(1276,15385147558010628513812),(1277,6936791004621004177448),(1278,819747499144962088),(1280,1134990677303025705),(1281,1720444884832018494),(1282,1253481),(1284,7969817686545534189715),(1286,2097381),(1287,1876183),(1288,1720444883556614203),(1290,9445872504553489268901),(1296,120960709206212),(1297,13134568225872584024105),(1299,1157541660923494484),(1302,13577375654233758277680),(1304,1603340298196131876),(1305,1720444884832018526),(1306,130307430506668),(1310,1053962173263708200),(1311,4612154448317528702996),(1315,17046896705),(1316,139653614125096),(1317,1720444884563222575),(1318,227057339383875),(1320,1026913080728625207),(1321,1720480069539807335),(1322,9297983254902872915992),(1327,12886147125),(1329,13134568226422339739683),(1331,117108189233176),(1334,1531274456747122755),(1335,1153060607526142109),(1338,815240603197538328),(1341,13134644787066249257001),(1342,138554102480921),(1343,954863182198349865),(1344,4612235518062315241552),(1345,12147744891),(1348,17114661057),(1349,12544200349122673451028),(1353,125906229436460),(1354,1031427680908771372),(1357,4612235514761900826665),(1359,14093884496544365551703),(1362,4612235518062315241520),(1363,4686036005156035559472),(1364,14765695124),(1368,1135009372893569078),(1369,117111142949012),(1370,1031427680908943508),(1371,125908578640020),(1372,14295793812),(1373,17114833112),(1374,954846687443263509),(1375,2097365),(1379,1391679362986426450),(1387,17114833049),(1388,864774695634247721),(1389,16980123801),(1391,16980287681),(1393,2097257),(1395,1153060607526346940),(1397,292187098568775839153142677552),(1399,2097321),(1405,103367511432038939215175750),(1409,17114529985),(1410,38387896264764402700894256),(1411,972894630655205529),(1412,196271215050844),(1413,140202028310681),(1414,208915598639149),(1417,208915598680155),(1445,138550612820022),(1447,864790645130166336),(1449,12147728507),(1451,139650124464182),(1454,4686036001307275001894),(1461,1612358492500041766),(1472,1715940184417935396),(1473,1157541660788949056),(1476,1499194),(1485,116554944135252),(1487,572025879065829412)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2478316 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b203ac07500d9 0xafc03643818862 0x1ce039806c857f 0x1b21c6c50b00d9) (w 0xcf40364395876e 0x86010806c867b 0x28d209fc235027d 0x3c0364235846a)) (q (w 0x1b62b3806c801f 0x20340cb81230bbd 0x170c244823508a2 0xba091c95711f6) (w 0xd1427343a58396 0xeae3398758868b 0x1ec21dac3bd026d 0xef616383b78b72))) (q (q (w 0x13f41da802511a2 0x12c2b143c5852a 0xf161e281808793 0x4a1edca7d0ee1) (w 0x20aa009c32702c6 0x10e40c0415582aa 0xc2034163878a 0xf7e21e819a878b)) (q (w 0x102a1f2c0310ec1 0xfee14d81dd055e 0xeaa008c0110dd9 0xf121fec3430ec2) (w 0x34428b844104b6 0xc1ef43c582c6 0x22001c29902c6 0x255c47d84770612)))) (q (q (q (w 0xc12d85e7071a 0xa6414d83c50022 0x2601283bc8007 0xe012800316ae) (w 0xc1c6c2950769 0x238c24b86e2877b 0x16bc235858d063a 0x1bbc466841f085a)) (q (w 0x3140b5819b0d6e 0x145c158807301b2 0xb7c00781750536 0x58c00b8299077a) (w 0xbd2039c29707ea 0x209c06e8425016e 0xabc0f384a511c2 0x58c4188137105e))) (q (q (w 0x3160398a930006 0x72c062800f07f5 0x1ce56f800f80e6 0x18c06c81dd0561) (w 0x1cc007825b0532 0x18e14c83de801f 0x2ae414d83a50561 0x100c581838c80e7)) (q (w 0x3c001806300e6 0x3c16f838c801f 0x441740038006 0x182a007c25b05ce) (w 0x3c15840638a3a 0x58c09b8003104a 0x1cc0ee8b4e80e7 0x2b5c37740738532))))) (q (q (q (q (w 0x31614c829b06ea 0x10d206ec29b13f5 0x13640ce817586de 0x1644398868b09b6) (w 0x1e7438d8507098a 0x133c488890700ba 0xb6c2e0819b8d7a 0x1bdc37e865f1146)) (q (w 0x5c18782f10b52 0x1cc16482c702c6 0x72e48887ae833b 0xbb412d819d0ee2) (w 0x1cc16482c701ba 0x244414a879681bb 0x1cc16480b901ba 0xb2405c419d81ba))) (q (q (w 0x200412d80c485eb 0x9417a82951006 0x1b1430e85e4818b 0x157418683130232) (w 0xd241b684350aaa 0x67c1218aa51362 0x6ac0dd827f0a6e 0x241c02e85290a0e)) (q (w 0x1c0c38088a30cea 0x1dec178816f0dee 0xbb417380171562 0x1fbc39280251006) (w 0x58c23185b5052a 0x1baa062c2f5018a 0x31414c829b06ea 0x3740ce82f5052a)))) (q (q (q (w 0xa5453f40c580e6 0x1d9a08cc00301bb 0x1e940cec4931222 0xc06281190377) (w 0x24443d540c580e6 0x170406281199206 0xff2121c0730592 0xa541218073040e)) (q (w 0x51c121425b9206 0x1ce03980c504b6 0x17437e86bd0e51 0x16a423185370b6e) (w 0xd72062c6f10dde 0x95c2e18185048e 0xc0b180c50be6 0xb840d38297002e))) (q (q (w 0x77454a829b0da2 0x1cc16f82990562 0x23341a58470818b 0x77414c80c50dda) (w 0x1cc16f829b0562 0x1b8c219800c80e7 0x17cc35b86ef035a 0x15a41b4806f0bda)) (q (w 0xc0b180db0532 0x3607d82b300e6 0x1bdc0ff84c110cd 0x278423585a30b6e) (w 0xd0c2f68b8310e2 0xacc0b184cf03f2 0xa6c00680d30f0a 0x21aa062c00300e6)))))) (q (q (q (q (q (w 0x77400180c500c6 0x18a062c29b001a 0xb2c3d540db83ba 0x221c0d68875118e) (w 0x20ac2f685f31112 0x31406d82c902c6 0x29220a3c29b001a 0x1bdc363893f13ea)) (q (w 0x16a429b85b71166 0x17541ed838308c6 0x28c219831f0b3a 0x1bd426141ad8566) (w 0xdb4384849b07ce 0x22cc4a582290132 0x21ec23185370e66 0x21e441c87390f0e))) (q (q (w 0x14dc4fb4099884e 0x125c25c41dd8b52 0xfac0ee87eb111e 0x6b404c41f98146) (w 0x28c2f685f303f2 0x34069800701f6 0x31421380730536 0x2003c14702c6)) (q (w 0x1c1da40018592 0xa5c00b82c90566 0xc74508831e800f 0xf9409b85ed0ee6) (w 0x189c37b8769118a 0x6543b885a9116a 0x34c06687510ece 0x1cc051800302c6)))) (q (q (q (w 0xa6453a400d800e 0x10dc4f880bc8133 0x189c37b86e3118a 0x1bbc1b486d3116a) (w 0xafc15c829b0b5e 0x17cc14c85610132 0x28c00181630bda 0x36006800700e6)) (q (w 0x72a04cc903110d 0x66c37e40bd858e 0x1bdc32f82db1146 0x58c17882c70b52) (w 0x2f41638119061e 0x3409b80090bce 0x29fc3d24009800e 0xc15980091222))) (q (q (w 0xf94003800d026e 0x184c003800d026e 0x1cc06688cc800f 0xa541d54009800e) (w 0x2400385ed001b 0x2400380b8817b 0x1bdc26087fc8173 0x3d446688b501b6)) (q (w 0x168c2318297002e 0xa54401880100ca 0x2f40038163054e 0x1c1a385f30172) (w 0xfb454540658006 0x24032800c8173 0x262c3b64007800e 0x36003898a8013))))) (q (q (q (q (w 0xc4032c29507f9 0x1442006c00d017b 0x20342ef826d03be 0x11442e183091062) (w 0x1cc03788ef0912 0xc227800f0b8a 0x1c0068163026e 0x3c05c8920801f)) (q (w 0x1dfc0b584650146 0x58c09b807300de 0xc003844f001a 0x1cc0378000801f) (w 0x4dc0018007089e 0x58c006800f105e 0xa542f787b08003 0x1b1c0d583d0801b))) (q (q (w 0x12c1b7836d0e72 0x1ccc1b183eb024a 0x141c2278b53136e 0x1e1c3d384c50b32) (w 0x1141ed81dd07d6 0x166410184270146 0x3e22780fb001a 0x3c10a817b064d)) (q (w 0x341968297002e 0xb7c001807302c6 0x3e2dc80070002 0x3e00780071319) (w 0x1eac037c2cb0ff9 0xcb419e80c58a3a 0x1c000859905be 0x3c281800f0b72)))) (q (q (q (w 0xf6a007c0070b32 0x36e22b84630b8a 0x166207ac16b0171 0x7ac3d3411987b6) (w 0x2dc5ae81258ff2 0x148c1ed829508c6 0x109c07d85990406 0x1c007844f131a)) (q (w 0x20a3c1630006 0x294c1ab419b9256 0x161c35c826f118a 0x130c3fc41ab8e52) (w 0x4945b541ad953e 0x1c3444d86a51516 0x5c06d81ad0e12 0x148c2ad8295052e))) (q (q (w 0x1cc051819b0406 0x44c680fb05be 0xc003800f089e 0x3c541814702c6) (w 0x166429180c4801f 0x31600780070566 0xabc46680630ff9 0x1cc00780c5052a)) (q (w 0x16a431384b6801f 0xa5c00b822d0ee2 0x1c22780a302c6 0x1cc000800f0006) (w 0x29b2000c0071316 0x1db2001ca4d0d1a 0x6c10e4007858a 0x1d4c1628796801f))))))) (q (q (q (q (q (q (w 0x16a423186e48037 0x4cc44440638162 0x316000809280e7 0x2e2206dc5eb0ee5) (w 0x1afc43241259126 0x19ea099c5371356 0x26c435182090502 0x104c0a18414828f)) (q (w 0x49a0a1c67b15f6 0x50c1398aa504be 0x118c2d4814707ce 0x1b2c37b86990cbe) (w 0xbc438086b50dfe 0x2a403883d2824f 0x404982d10016 0xdb4093887b00b2))) (q (q (w 0x134426984d5003a 0xd0c395803507f2 0x15f42d485b5094a 0x131c26283650b0a) (w 0x231434c84630992 0x1ad437e86910dee 0x1d4200ec2f10e02 0x1dd201ac4931222)) (q (w 0x1c63bf8035059a 0x1dd4093c2d10ea1 0x51e4818143806a 0x1e1a0b1c34d0b39) (w 0x1c64025419b941e 0x168c0a3878b006a 0x50e0a1805d0f22 0x6b631284631611)))) (q (q (q (w 0xd43ba84eb0b62 0x2c2c3c285ed0a6e 0x50c0a3878b00e2 0x1c601a8775024e) (w 0x1ac42f6860d01f9 0x1043bf810f0d36 0x110c3c382c908c6 0x153418f8785083e)) (q (w 0x14fc3c087170ac6 0x24c00081b50a1e 0x144401a877500e2 0x3f602e87508083) (w 0xa5c3be40418082 0x239435e86fd0cd6 0x24c0008041036a 0x10601a877500e2))) (q (q (w 0x49e02089030f15 0x168c33c84970335 0x14fc01a877504f2 0x1e2c03880930002) (w 0xb243bf41438082 0x1d440a187910bda 0x943bf4127824e 0x10e427e81438f22)) (q (w 0x28343c54127824e 0x66a093c1270082 0x1e1405086f7047a 0x14fc3c885a3034a) (w 0x7d403880930002 0x1e2c093828f0886 0xb2407e40718082 0x65c03885ed0efe))))) (q (q (q (q (w 0x106020878b024e 0x1e3c2f985e70285 0x3f628880718082 0x24c161807d0ef5) (w 0x1d44164877f008a 0x1dd4224843d131a 0x2aec07e8071006a 0x2aec22180410f1e)) (q (w 0x602022c0410f1e 0x2b7c3c7407d80e2 0x1e44012877f0082 0x1c45064041808a) (w 0xa7413a8016824f 0x125c1f582cb0ef6 0x26344c587870ea2 0x1043c281270f16))) (q (q (w 0x1143c8858900fa 0xd43ba807101fa 0xcc41438356806b 0x10622980f70766) (w 0x4f2022c28b00d9 0x13f4110406d8b46 0xc7c53d888880e3 0x1ec4230887b141e)) (q (w 0x17203ec0010b72 0x42dc87b114f6 0x151c37e86bd03aa 0x138c13440f78002) (w 0x170c12b82350532 0xbec493892b0a2e 0x41a180f7111e 0x56c08540f78256)))) (q (q (q (w 0xa4011813b0252 0x279402781a303c6 0xa6c14b81850192 0xaf407b803505f2) (w 0x32027c0010b72 0x158c438400d8b72 0x183435e807d14f6 0x11ac2a3810f0dfa)) (q (w 0x40da85f3111e 0x1dca03ec5b90f62 0xb1c40740c99206 0x343b9804f0242) (w 0xd2006c5b90f62 0x6cc02d404f8316 0x249c4c5405b84f2 0x1fa416882cd0ee6))) (q (q (w 0x262c06d40f7801a 0x1fa416880c881b7 0x2d404640c9801a 0x18942b140fd88de) (w 0x16fc37e86bd021f 0x21c445388db08d6 0x14dc168877301fa 0x222428781b9059a)) (q (w 0x1fa407b888f0192 0x249c06d40c9801a 0x112409f854c81b7 0x3437e86bd1206) (w 0x36c447853f024a 0xfdc18f801c81ef 0x54c0258133011a 0x343f4850f0372)))))) (q (q (q (q (q (w 0x236c43881d50b52 0xdfc0308134803b 0x3ac07783270252 0x6140658441021a) (w 0x7400b406185d6 0x84030887108c6 0x3dc175815d11b6 0xd406d888f1062)) (q (w 0x7429b81d4803b 0x1fa200ec0db111e 0x200c00e800d0bae 0x343f482cd0192) (w 0x742d387b0803b 0x23652388308043 0xe2a010c0fb0042 0x142451f40c9888e))) (q (q (w 0x3be14e880281b7 0x3bc40d8115033d 0x324023840f039e 0x1ec4401858f1112) (w 0x223c0108773003a 0x164c00e86848043 0x5b43f440218042 0x3be00e87b1001a)) (q (w 0x3bc3b98423011a 0x200c0d087b0811b 0x129446440ef803a 0x74077808d0042) (w 0x861758034803b 0x1034046c0cb0069 0xeda077c45708d6 0x343f4801d0586)))) (q (q (q (w 0x12b433f87b6801b 0x105c2b8889f070a 0xf427985d11406 0x231436586b5016e) (w 0x1c0423380371146 0x16dc5ae86f70dfe 0x168c1b5835f01de 0x131429b855b0b12)) (q (w 0xf0c2db401d8a12 0x231437e86df0ba2 0x7426c86b90d7a 0x168c29b84c50a12) (w 0x2fa00ec55b0b12 0x2de463839b0262 0x228c36581e90aed 0x156c2c486f70dfe))) (q (q (w 0x115c20340bf8a1a 0x1a2401a80cb13da 0x14f429885b3017e 0x3ba07bc7391072) (w 0x7a42b840ef86f2 0x1bdc37f88a30d96 0x168c07b80ef0b6e 0x156c2c487391072)) (q (w 0xc1a077c28f0a1a 0x3bc51987091152 0x168c3d38875051e 0xd4065840681df) (w 0x158a065c45708d6 0x3437b88c500da 0x342d180cb0b76 0x129405b800d01de))))) (q (q (q (q (w 0x8c420040cb8b6a 0x145c000834f06a2 0x1eac3fe82c30126 0x26fc1018903085e) (w 0x129405b800d0196 0x742b140b78b6a 0xa8a00ec0b7001a 0x3400e87350a1e)) (q (w 0x2dc481886a816f 0x21aa05bc01d0f4a 0xc7400f81fd008a 0xe2c00681310fee) (w 0x16d425280b7054e 0x25245864045803a 0x156c01a84c308d6 0x4c41c582f90fee))) (q (q (w 0xd205bc00104a2 0x19e417c80bf0a8e 0x164435828f0576 0x14fc05b87a504f2) (w 0x168c02280930002 0x20d439a85b5094a 0x172022c00d003a 0xa5c04940b7973e)) (q (w 0x1b43128b9a8197 0x1bdc37e88c50d7a 0x240c18c886a80db 0x32c3d2854d00da) (w 0x3400e8045002e 0x7c424d817680db 0x14242628a3308da 0x1af4365838b0ab6)))) (q (q (q (w 0x1bf437f88a3118a 0x21ac4f083190dee 0x1fdc10387350b46 0x32e01280cb0262) (w 0x147c3d181630099 0x1b409880cb0796 0x129400e8045002e 0x21aa00ec5b5001a)) (q (w 0x9ac473820508da 0x1e94258854c808b 0x22b437e86bd008a 0x167c28380750a7e) (w 0x13e2022c025104a 0x80c28387350526 0x3402280170b3e 0x7c435404d803a))) (q (q (w 0x1343d288e7040a 0x20942cf8045002e 0x740068025089e 0x9aa00ec01d114e) (w 0x229a022c4fd114e 0x5a4435404d89fa 0x13400682030a3a 0x7402284fd0b3e)) (q (w 0x7427e8518808b 0x7427e88a7008a 0x1160a88176803b 0x28cc501846d07d2) (w 0xe6c2ad84c50a12 0x1f4c058872d0f36 0x1b2c08780250242 0x1bfc45188c50d7a)))))))) (q (q (q (q (q (q (q (w 0x14dc18c86f70dfa 0x1f4c2d189031056 0x209400680250242 0x11240068025003a) (w 0x44c1a88950803b 0x34417d87af00a6 0x3ec04981370a2e 0x260a026c441004a)) (q (w 0x229c1cd801d005a 0x110449e801d0f5e 0xb41e3882e805b 0x740068025009a) (w 0x1e940b6826a805b 0x94016886f1706 0x262a016c01d001a 0x7400680251706))) (q (q (w 0x1d2456d872c809b 0x2cc29c83d280db 0xaac5118a310292 0xfcc32a86bb0d4a) (w 0x1c44384870d07e2 0x16bc01a8a9f02fe 0x125c14e801700c2 0x10bc27e8879088a)) (q (w 0x71c42488010b36 0x134220801d001a 0x81c1c481b90162 0x2aca030c4cf005a) (w 0x13741b582ab0146 0x1c4438486550d76 0x2ce26285af153e 0x12ec059829d1009)))) (q (q (q (w 0x1fb421788a7104e 0xe240dc8061105e 0xb0c03684cf040e 0x9400e802d009a) (w 0x158c006855b001a 0x2740f34061809a 0x1b60068025105e 0x18403681c70131)) (q (w 0x1860268441003a 0x158c2ad80ff1695 0xbec00082790a76 0x3ec01281370a2e) (w 0x1b4100888680db 0x24c09b851705f6 0x74016804d00c2 0x76006802501f6))) (q (q (w 0xb62ed853d03d9 0x106c2ad838909dd 0x28c4de85850476 0x136088810d00a6) (w 0x1862d18a330a99 0x43414880f30621 0xdea036c185054e 0x257204cc463126a)) (q (w 0x156c1c48417005a 0x1eac02684ab0732 0x21043a08053020e 0x2432016c49b0922) (w 0x1eaa026c2030436 0xba41aa807f0586 0x280c261830d002e 0x1ff4078804d0ab6))))) (q (q (q (q (w 0x18401682610222 0x228c46286910d96 0x26437b86fd0dfe 0x61428286d100da) (w 0x168c05883f501da 0xb6481893d110e 0xc44026c07f09ed 0x44c08880df01e2)) (q (w 0x1b615383f504c2 0xaac18881a70099 0x1062026c0b5054e 0x1b40be804d01e6) (w 0x1364f18035003a 0x1eac16189670ff9 0x124402680530092 0x1c0c462865500c2))) (q (q (w 0xb401a86890dee 0x24f4443807310ea 0xb6006801d1206 0x14fc05080bf0cf1) (w 0x221a026c2790b46 0x21043d5804d127a 0x17400089110e82 0x7401680931206)) (q (w 0x79a016c2bd001a 0xb6224802d1206 0x244402e84450f5d 0x126c253404d8002) (w 0xfa420b8573046e 0x28cc501803906c2 0x13142ad872912ba 0x244402e83890b12)))) (q (q (q (w 0x228c46286bd0d96 0x28437b86fd0dfe 0x14ec267804d0b46 0x3ec09b82bd0002) (w 0x93c417404d804a 0x186223800d004a 0xae0df8b9f0055 0x1e6a036c1870069)) (q (w 0x9401580a70192 0x24c0df8b9f088e 0x34030801d009a 0x7241c5402b805a) (w 0x18622384f704de 0x99405a806d0135 0x69c0e281d30556 0x1e6c291805300c2))) (q (q (w 0x111c00e80250586 0x3418c87030caa 0x12741714061805a 0x28cc50183eb0b16) (w 0x11c26285090ab6 0x2c400e80250192 0xb429b800d0b46 0x28243744073918a)) (q (w 0x1e6c312854c80ff 0x1b2c03087ed00e6 0x1bdc37e86ff0d7a 0x24c012872d0632) (w 0xb40158447009a 0x1152030c00d003a 0x3f40dc82030e36 0x1ce2838537004a)))))) (q (q (q (q (q (w 0x39c1ac80890025 0x1cc01a838105d6 0x111c2cf8191003a 0x159452586ff0d96) (w 0x1bdc32f80b1118a 0x3401685371126 0x4e27e8075002e 0x5c009801f0409)) (q (w 0x18427e859f00ea 0x74016804d0126 0x4e0158447001a 0x9400985a7105d) (w 0x2b1c155401f801a 0x1eec43c80b507d6 0xb0c400833307ae 0x16bc0c880b1098a))) (q (q (w 0x7c10187af0372 0x13f42cf8075002e 0x111c0158013105e 0xb40268093004a) (w 0x92a009c00d003a 0x246c13380df004e 0x6141a883530652 0x259c03c80490766)) (q (w 0x3ec43c8a550542 0x7c1f582d4803f 0x16bc10182c31002 0x13404980b107ea) (w 0x16543d78025105e 0x7401680131316 0xa744a6401f801a 0x24c00f80170f5e)))) (q (q (q (w 0x3400e802d009a 0xc74105401f920e 0x7e488801e804f 0x1ebc137852313ad) (w 0xab4222898f03ca 0x17402680930ab6 0x3400e802d003e 0xfa41f383a8803f)) (q (w 0x280c4ae85730936 0x11b431280391466 0x17426285090ab6 0x228c46286bd0d96) (w 0x28437b86fd0dfe 0x4c00f85a30a6e 0x9402680930162 0x4e016801d001a))) (q (q (w 0x162445184350c21 0x95200fc509098a 0x70c0d8801f0db6 0x11b439488c309b2) (w 0x7e2ad8509098a 0x25741c283e70149 0x228c36f880907d2 0x13142c486b90d7a)) (q (w 0x288c00f402b8a12 0x126c2e98a9f0056 0x7e2ad85890ba2 0xa244c383410f4d) (w 0x5043628aea8057 0x162426e835f0822 0x126c2ad8509098a 0x228c2088808809b))))) (q (q (q (q (w 0xac0dc804d0d72 0x14ec00b831d1496 0x7c2978539044e 0x105c54f802502e2) (w 0x16242e9830d0ba2 0x261c39c401f8ab6 0x5c42ad8a9f003e 0x25dc0b687a6803f)) (q (w 0x261c41380410ff2 0xfac345402b82e2 0x1aec352846d0056 0x7c384870d0e16) (w 0x156c2628589004a 0x3341708256803f 0x69c4f282b10532 0x14ec2f9829b0356))) (q (q (w 0x24c000813705f6 0xfd401280fb003e 0xe1421085d8803f 0x1b141d3867d029a) (w 0x20241b087d5067e 0xf8c34c88a3118a 0x1ae401b827104fa 0x11b4156898f0202)) (q (w 0xae2ad85090b12 0x19f425a84210709 0x126c1d3833f028a 0x257436283e707c6) (w 0xe440483610876 0x228c46286b50dbe 0x161c35c86c10d7a 0x142426285890e52)))) (q (q (q (w 0x3940b0404d8ab6 0xf4c054868d0d32 0x125c210891f06da 0xe402681b10386) (w 0x14242ad8361098a 0x143d340618b12 0x6e42c1898700c2 0xac08d8457009a)) (q (w 0x16b40b882270b12 0x5c14b80930b56 0x74009801f0b5e 0x16016800d004a) (w 0xf4c1ea84ab0151 0x1924142806900d6 0x15cc1b683e7067e 0x1c2c46184d912ba))) (q (q (w 0x1b2444d86bb0db6 0x6c400286c71146 0x115c02681b90386 0x5c4113802b0236) (w 0x16b400b82970126 0x9400f85ab0b5e 0x13142c48013003a 0x342ad802d0a12)) (q (w 0x1628080130b26 0x5c42f981210125 0x340128013000a 0x3456b8752800b) (w 0x4e3cd80250592 0x118c2df401d85f6 0x13605780048057 0x2c0c3d5893f00f9))))))) (q (q (q (q (q (q (w 0x10cc507898d063e 0x1343a984610f4e 0xb9401a80170b52 0x1bf434886f705f2) (w 0x429f84630b7e 0xbda030c01d0f5e 0x1a6000812b052e 0x16a414a89fd0d15)) (q (w 0x6bc21a80690f32 0x131447284d90382 0x174283851d0f56 0x1e6c1648753120e) (w 0x1bf445186bd00c2 0x1e7423185bf0dee 0x743d7853f0e36 0x5cc3a940618002))) (q (q (w 0x1a601282c9001a 0x1d4c035c1730009 0x16f437e869108c2 0x5c3d3846f0b52) (w 0xbe41728071006a 0x14fc03080690f36 0x76000801d0f5e 0x7ca030c42b156d)) (q (w 0x1ce29f894b092e 0x97413e83210761 0x6bc03981fd07ba 0x1eac02582170392) (w 0x1c6c20781cf00aa 0x1eaa039c5630b52 0x1c45078547012e 0x42400680730f4e)))) (q (q (q (w 0xd400b85a9009a 0xbec17c82e50f5e 0x1ce000801d0f4a 0x4e41fe8635137d) (w 0x35c14a8409080e 0x1e6c2da82d905ee 0x1e94216800100e6 0x1e6a03ec613003a)) (q (w 0x226039806580ca 0xa5407c8393160d 0x241c06884410536 0x743d2807d0112) (w 0x1f434b87ae80fb 0x1cc3cd8025001a 0x1e6a00ec01d0f4a 0x179c2f9800d004a))) (q (q (w 0x14b429f87af0b86 0x9456f879a80e7 0x47c355407d801a 0x7414d82991372) (w 0x1eac0e485628113 0x3403e87af0112 0x7428b80650212 0x11ac0cc818280cb)) (q (w 0x36401a86ab02d6 0x1c6c3ce80a301ae 0x102421687a680fb 0xa643cb802f039a) (w 0x183c03e82b1052a 0x343d783190e06 0x1d4c2f685f309fa 0xa6c13e82710a2e))))) (q (q (q (q (w 0x1e6c04487ab003a 0x2afc000806504f6 0x1aaa017c297002e 0x25b422140658536) (w 0x1eac5cf831f0a9a 0xbc0d3806503c2 0x88c02b807680cb 0x34c112803508de)) (q (w 0x28c355831d002a 0xa54158829b0f2e 0x1c0c32f860f00ca 0x1c6c3ce866b0dee) (w 0xbc3d28001003a 0x5c2e580050ea6 0x2c141014057852e 0x196283800104fa))) (q (q (w 0x1b2c38482630405 0x19403386630cc2 0x74039871b0f3a 0x141c18e85f30b5e) (w 0xd414b80170002 0x24ac355801501a6 0xa54158829b0f2e 0x5602b87af003a)) (q (w 0x1cc3d581ab0a25 0x5c2d7801d0002 0x540d385f3052e 0x1662032c0570f5e) (w 0x17cc00a8065142a 0xa6400e80570f5e 0x15e16e800c802b 0x11643d54065802a)))) (q (q (q (w 0xac40d3829b1372 0x26343d34067803a 0x19c051862700ef 0x1e9454485ed00ca) (w 0xa5c00b85a9005e 0x28f2032c015001a 0x19e23984bd0c96 0x28f4295898d022d)) (q (w 0xfc033812314de 0x1943d7895b11f6 0x540068b030bda 0x560178001003a) (w 0x27f437240138026 0x7040d7829507a2 0x239426283e30b52 0xa5c3d589af002e))) (q (q (w 0x174483851d140a 0x1bdc37e88a30d7a 0x4c3d784630b7e 0xb24034827b0ea6) (w 0x1c6c3ce80150f36 0x1e9400e800100e6 0x172c0024013805e 0x1ebc47287aa802b)) (q (w 0xbe23c8034803b 0x1db201fc47b0069 0x17b40af40658a1e 0xb200ac015001a) (w 0x15641cf402d8eca 0x148c023837d00a6 0xb343fe87ab0892 0x552033c12b0582)))))) (q (q (q (q (q (w 0x141c44f40699222 0x4483805d0a7e 0x1eac13f834902a2 0xf8403387e300d2) (w 0x1ac436e88df1196 0x21044fc82290cde 0x554435846b0e82 0x2932033c82b02de)) (q (w 0x24a039c0b10b52 0xd0c07d800114be 0x14cc48887a480fb 0x1d9c1a180010126) (w 0x289c2cd407d80fa 0x117a044c449004a 0x14541c5409785a6 0x25e04b87a50926))) (q (q (w 0x1e9204cc34314bd 0x23ac1a185330326 0x64341409b804a 0x22406d8b130a8e) (w 0x2644c785790aae 0x1bf436f823f0136 0x11b436186bd0c8a 0xd0c1b38835037e)) (q (w 0x25c284807d0a76 0x3743ee401990d6 0x1d9a00cc1bb0032 0x1e9400c82d31206) (w 0xbbc01a4019833a 0x342f385c280fb 0x25e2f3800c8113 0x209204cc9030131)))) (q (q (q (w 0x2c2c002409b8032 0x6600c8b82813b 0x26a002c4eb0009 0x6341a240a5862a) (w 0x2be287824c814f 0x7a2059c421036d 0xf404340bf8b12 0x3262f6800c810f)) (q (w 0x32065c5e90019 0xcbc00640cd866a 0x35e109800c81a3 0x3206dc3370019) (w 0x10e400640dd8672 0x3962f0800c81bf 0x32073c5e30019 0x121401a400d8bbe))) (q (q (w 0x3be240803481db 0xd2060c0c10069 0x2ec01a40c38186 0x3c617c80348177) (w 0xd2079c3010069 0x120c01a40f785d2 0x3fe0c2803481f3 0xd2083c1890069)) (q (w 0x35401a40d381a6 0x31e063803481ab 0xd2084c17b0069 0x4ec01a410f8606) (w 0x4460958488806b 0x3600682d701cd 0x1e6a08ac31d03f9 0xe343e985b905a2))))) (q (q (q (q (w 0x1240638112822f 0x45c2d8875c8093 0x28c14f807e818f 0x25cc4cd80490556) (w 0x6e407e806d088e 0x31c0b8882f0a6e 0x1e6c287838d0fa6 0x1b608b875d0b72)) (q (w 0x1d7203fc1710839 0x1f4c0b881171316 0x14dc0d640a3871a 0xe343e980a3105e) (w 0x1b603685b90f36 0x31e08b805d0eb9 0x240c415406d80da 0x16e43cd8ad900da))) (q (q (w 0x26a036c38d0fa6 0x26a089c06d0636 0x253a036c06d1262 0x224c402829d071a) (w 0x1e6c51186bd0dfa 0x20bc29b838d0fa6 0x11450140a38146 0x231436581f11466)) (q (w 0x156c37b86ff1146 0x1b603680a2808b 0xe741cb805107b1 0x1b4089882a80a3) (w 0x334073406d818e 0x37406d807a8147 0x116c05d86ee818f 0xa6c41d40bb821a)))) (q (q (q (w 0x43606680e481b7 0xb24089c9110ed9 0x45e14a87fd14a2 0x46e08b82331055) (w 0x3fc085809f0069 0x1eac165876d130e 0xac408180230052 0xa643fe821f0da2)) (q (w 0x17cc17d82950536 0x442011c1171056 0x225a014c97b11de 0x2b7c41540358be6) (w 0xd411a8029022e 0x20ac2f982fb0002 0x8e011811b022e 0x21d2014c2350221))) (q (q (w 0x109c24783eb118e 0x21d4230876c806b 0x45c415807100d6 0x1db2038c023110e) (w 0x1a440388035009a 0x21ac23785bd0dfa 0x16a407880010a7e 0x45c41582e5102a)) (q (w 0x1c64988023110e 0x45c04fc5a71055 0x34c01a886a8217 0x1db4368810301b2) (w 0x20ac00a82990536 0x8c443853f022e 0x8e038810b0002 0x1ba01ac0c90b35))))))))) (q (q (q (q (q (q (q (q (w 0x1eac026876d052a 0x8e08b882b0046 0x912037c10700f5 0xccc0848107064e) (w 0x1ee074876c80e3 0x1db2035c06b0ed9 0x1f8c3d580d985a2 0x392085c98b0046)) (q (w 0x2bbc085411781a2 0x24604883568217 0x22085c5f30215 0x25c01187e3059e) (w 0x26085882b004a 0x8c3f182cf00d5 0x1f8c15e800680d7 0x13c19987fd0046))) (q (q (w 0x16c43b640078042 0x20ac01187e3059e 0x13f40eb4007800e 0xc9a003c00701be) (w 0x3fc1ae835901ba 0x42e0648021009f 0x1db416280710ff9 0x8c3f180c90216)) (q (w 0xc4208dc82b0042 0x5443a843700f2 0x8401180ff070e 0x24443800710d6) (w 0x46c415802300f6 0x840384015800e 0x46c04e807a80e3 0x1c011882b002a)))) (q (q (q (w 0x1eac1678112800f 0x1c01187e3059a 0x20ac016876c800f 0x1ff41608311058a) (w 0x20aa00ac0230fc6 0x15e02b806b80d6 0x2afa03cc0c906b1 0x273c01a407b8192)) (q (w 0x20ac3b680050892 0x1c3d582cd05a2 0x8c3f18009110e 0x540d08069000f) (w 0xaf406c4007800e 0x1eac03580230fc6 0x15c012809e802b 0xb344154015802a))) (q (q (w 0xd601187e30f56 0x36402bc0c91315 0xd43d580230fc6 0x15dc10782aa80d3) (w 0x156c51980b5017e 0x274002886b0a1a 0x21043a082d10eda 0x228c2d180350f56)) (q (w 0x1c0c32a86f7118a 0x1a434486ff0d96 0x221c01187e3002a 0x1ff201ac0070012) (w 0x19c21080470582 0x1c498886b016a 0xd400a8009110e 0x1f8c41582cf0eda))))) (q (q (q (q (w 0xc401a802d0046 0xb340494007806a 0xb3c00987948013 0x1b416680c4802b) (w 0xb606f81808047 0x200201ac3091479 0x14dc07e404780e2 0x1d4a033c1b90a1e)) (q (w 0x14ac1824069800a 0x392035c5c311de 0x81412c409f81ae 0x171c5c0805c817f) (w 0x6d4163880108c6 0x1b41fe80010026 0x26c01680071336 0x1b414a800881af))) (q (q (w 0x4c4cd40d781ae 0x18c0d8817481b3 0x13141c488e5033e 0x1af402e8b89000e) (w 0xac37b86fd1146 0x1e7401680930e62 0x36400987af0e36 0x18e04d80d70ea6)) (q (w 0x151a04dc00900d9 0x2ac435e807d0dfa 0x150c2b185cd0d42 0x18c16380230a2e) (w 0x26c036802d000e 0x26c14a806d07fa 0x1b40ab80088047 0x7410140098046)))) (q (q (q (w 0x141c1528202803b 0x1ebc3988007120e 0x243a98441011a 0xa743cb402380c6) (w 0x1802031c7950582 0xaa40cf812f0782 0x7410181c30362 0x1e5438d879d000e)) (q (w 0x1af4381860f02de 0x1b2c28389710dfa 0x1cc423585bf0dfe 0x5c00e81bf0f5e) (w 0x1bf435e890700c6 0x1cc4011846b0b7e 0xb43d78753000e 0x4c004879500da))) (q (q (w 0xb4c03640098012 0x543cd401d8012 0xff2004c009003a 0xa42e24015820a) (w 0x5200ec8ef0b86 0x25c03680091316 0xb2403640098012 0x234c2e240098012)) (q (w 0xd200ac10f0b86 0x16e4004402385fa 0xa608287588013 0x2542007c961001d) (w 0x24a01ac0090192 0x3e42e240638586 0x23602b800880fb 0x2bba04dc0ab03ed)))))) (q (q (q (q (q (w 0x56407140d78192 0x45c073835906ae 0x22068c0d101ee 0x43419d40d781ae) (w 0x26c07940d98126 0x2343a980d900d6 0x1c06b80090192 0xa741b9406b8126)) (q (w 0x1ac3d78893002e 0x14ec23686bd0dfa 0x24c04680d70ea6 0xb44014406b800e) (w 0x1ac049808d0586 0x224c06880168053 0x1bf416880c90ee2 0x26e29d846d0d7a))) (q (q (w 0x1bf416885470ee1 0xa404d846d0d7a 0xb4003809300d6 0x6a2014c08d0012) (w 0xf3a035c0c101a6 0xbec14c806b0206 0xbec4778897060a 0x6a4201810280d7)) (q (w 0x74182829b0b36 0xb4009829900d6 0x32c477897b112e 0x1ae004802905f6) (w 0x7204dc2cb00bd 0x904035809b157e 0xbec14a808d005a 0x7600480290196)))) (q (q (q (w 0xd5c1ae8107018d 0x324577801280d7 0x5c37e88928137 0x14ec53d80d10d7a) (w 0xa5402f82cb0ee2 0x234014801d0136 0x151a060c0070012 0x26c06081190296)) (q (w 0x240468029003a 0x240648007005a 0xa60028008803b 0x6fc00580950fe1) (w 0x324288400b883e 0x1fda00ec009003a 0x1ba046c7a50262 0xa2c035406f8212))) (q (q (w 0x30601080150137 0x324010809b0f5d 0x24064801d0182 0x7408580088137) (w 0xe5416585408183 0xbf418485c5007e 0x84060808900e2 0x2802063c01d0012)) (q (w 0x26c06380470216 0x11e00e80090192 0x262a01fc03f0df5 0x3204dc0090196) (w 0x8c2e2800d88a2 0x114c4ac80890612 0x3408840238196 0x6c05f8092801b))))) (q (q (q (q (w 0x27c04840c78126 0x24606683330146 0x1e9204fc4530196 0x27c06340a3817e) (w 0x342e240238046 0x32c04482fd0612 0xb400e800908a6 0xb0c14187f8801b)) (q (w 0x6e4065802d012a 0x244004800d000e 0x2422980cb001a 0xb443b3400d803a) (w 0x11c0498023001a 0x3604d801d0012 0x29f4011c0c90b31 0x3402b87710012))) (q (q (w 0x1ec004400d8012 0x3600e8001001a 0x13c035828b0ea5 0x7400480c90042) (w 0x14dc2ba8526808f 0x1362027c28b016a 0x131428483ff02ea 0x1af4027871b0052)) (q (w 0x1bf40d888a300e6 0x14dc01585270dee 0x1c00e80090b52 0x2d4006802d08d6) (w 0x5c06480748053 0x170400e80090052 0xd404e87a48053 0x22a015c0290012)))) (q (q (q (w 0xac3b387530192 0x11c00480930052 0x1af431280048053 0x11ac29b85bf0dfa) (w 0x34004802d0182 0x24da015c0070126 0x1d9a01ac0c900e2 0x32401a8067157e)) (q (w 0x7400480930056 0xa60148007001a 0x37419380c900d5 0x3241ab402b8042) (w 0xac03c8109064e 0xae00e80090042 0x227c21d80830751 0x228c1a18511098a))) (q (q (w 0x16fc37f86cb0dee 0x474571846b0a6e 0x1bdc058807302ce 0x5ac3078909025a) (w 0x14dc2df87030156 0xefc4a18b8908d6 0xac16880fb0192 0x74004802d000e)) (q (w 0x40498029001a 0x41c0404009803a 0x1dc2006c35d06ae 0x14036401d817e) (w 0x1424014c009004a 0x1c284801d000e 0x126c519402b8126 0x1a0419f83230b56))))))) (q (q (q (q (q (q (w 0x64006402d8cfa 0x59400b842101ee 0x2a7c1ea85830b5e 0xe9c0168385092e) (w 0x202401c8361082e 0x9c434c88a3118a 0xf9c1f186b904de 0x156c262872902f2)) (q (w 0x94036853b0202 0x24c0df80b10012 0x11e0028035800e 0x24012806d0056) (w 0x24c0158035003a 0x143c2848068803b 0x7400380470057 0x11e004802500da))) (q (q (w 0x11c3b88105126d 0x74015803500d2 0x24012806d000e 0x7600480e90126) (w 0x1dc201ac0a310dd 0x40c06d4047832a 0x24ac036404f8fd6 0xa640278009004a)) (q (w 0x9403680f10a46 0x9043b8404f8012 0xb2c14a805e80af 0x13c009805700cf) (w 0x94036801d009a 0x11c006401d8012 0x59400b842501ee 0x2a7c1ea85830b5e)))) (q (q (q (w 0xe9c0168385092e 0xe44048361082e 0x1ae434c88a3118a 0xf9c1f1826f04e2) (w 0x1314284817908da 0x1c2b181010ab6 0x1b404e80930162 0x3600e8009004a)) (q (w 0x184c00981eb004d 0xa5402f804f0ac6 0x1b4003801d001a 0x1b2006c009004a) (w 0x110c0048025049e 0x1b4006828c803b 0xc2006c009004a 0x9e012806d000a))) (q (q (w 0x12c01380e900d1 0x940368093037e 0x9e00485a3000e 0x134023c0310025) (w 0x940368027804e 0x1da2027c009001a 0xfbc2aa83870776 0x111429d8aa705a2)) (q (w 0x1c28782790012 0x1d7c02c861280d3 0x1ae00380090e26 0x24012806700d9) (w 0x14034809300d6 0x1b4003804f088a 0x13e004800d004a 0x17a033c1bf0791))))) (q (q (q (q (w 0xa543098563022a 0x1b402780670126 0x342d18007004a 0x12c20e404f8012) (w 0x19e0098093037e 0x110c03384450839 0x168c02784fd0b4e 0x940368007001a)) (q (w 0x1a940ba400d8012 0x1c2438681ef0c62 0x14ec508820b062e 0x131400485af0b1a) (w 0xe9a027c0070a12 0x228c4628b6b056a 0xf9c1f182710d72 0x1c080817908da))) (q (q (w 0x225415540698012 0xe41b0806880d7 0x156c23686b91146 0x16240038509098a) (w 0xdc02740698012 0x1c004831d0416 0x21bc03480930c26 0x4c291892b1092)) (q (w 0x9403680690126 0x234018404f8012 0xb41c2857f0f4a 0xe44048361082e) (w 0x9c445188c50c1a 0x1ae436083e707c6 0x156c236810102f2 0x16240038509098a)))) (q (q (q (w 0x2b407a402d8012 0x21bc3b8887908ca 0x4c46385231256 0x13c0168093009a) (w 0x24006802500da 0x2fc005854c805b 0x1e9c219807e8017 0x18342bf800b0f5e)) (q (w 0x2af41558653006a 0x1c29d8093037e 0x1b40168005001a 0x140238009004a) (w 0x24012806d005a 0xb605c88788017 0x94036800b0519 0x5ac4c2400b8012))) (q (q (w 0x1d2442487710c9e 0x28b402d855f0a26 0x1b7c3208573079a 0x14ec05a806b0d66) (w 0x142878279036a 0x1b40058007088a 0x342328009004a 0x5ac056802c806b)) (q (w 0x24c4958057063e 0x80c0068465006a 0x2c0038445000a 0xd6004802500da) (w 0x80c01a80190b31 0x2c0048007088a 0x2401287828017 0x169a005c00b0886)))))) (q (q (q (q (q (w 0xee431080130c9e 0x136413e82370126 0x11b454083610492 0x12c0e48a330072) (w 0x1314284858914f6 0x94036853b0ab6 0x1af437b88c51146 0x26ac37f86cb0dfa)) (q (w 0xd600485a3000e 0x9403680270015 0x110c03340278012 0x1c01384fd0b4e) (w 0x2c2d1802500da 0x193c04340278012 0x107c221863b08d6 0x10c02c83a1045e))) (q (q (w 0xe3c0f282110066 0xf842aa855f06d6 0x8e426f854509c2 0x21845318535015e) (w 0x9e42878a9b04ee 0xd41018027036a 0x18e435e86cb0d6a 0x1bfc38088c50c8a)) (q (w 0x26ac37b87030dfa 0x14ec004800b0b46 0x1d4a005c00d000e 0x274018800d81d2) (w 0x24012806d0016 0x9c4878012804f 0x1b4127800b087a 0x2c21e8009004a)))) (q (q (q (w 0x242228006804f 0xcc2b1800a8067 0x148c007400b804e 0x8407f832b00a6) (w 0x1b4098800b0516 0x2dac4aa86ce801f 0x24c00389d703ca 0x1b4005828b0002)) (q (w 0x69c2918009004a 0x24c00780b509ee 0x1b4005828b0002 0x1392007c009004a) (w 0x21ba013c01f00ea 0x3c014403382da 0x2c00080930066 0x17cc0138004801f))) (q (q (w 0x1c00787af0f4a 0x24012806d0016 0x1af42ba88e4801f 0x242d180a10dfa) (w 0x14dc036800b0516 0x1144564027800e 0x14240138735011a 0x1b400585a3098a)) (q (w 0x1c29b8009004a 0x940368005001e 0xdc43db40278012 0x23942b984ad0152) (w 0x156c2338a031466 0x1af436586b512ba 0xac00288c50d22 0x1bdc37e86ff0e02))))) (q (q (q (q (w 0x1e9429b84630142 0x168c013879d0e36 0x3ec0008093001e 0x94036800b000e) (w 0x3b401f400f8012 0x944ac806c804f 0x407440298012 0xa43b880090016)) (q (w 0x2cc03b4029801e 0x24c2f9801502d6 0x4c3d787a50ea6 0x94036800b0052) (w 0x24ea00ac00f0012 0x2c000800901d2 0xa407487668053 0x2c000800f002a))) (q (q (w 0x4c00640298012 0x36004800f0052 0x2007c02500d9 0x3400e40298016) (w 0x2dc004402b87ea 0x2c00080930372 0xe5a019c0070056 0xeec10d855512fe)) (q (w 0x80c11e87690866 0x1bf436e86bd0c4a 0x2840c7836b0dee 0xcc032853702a6) (w 0x7423180090b46 0x2c00080930372 0x24c16880070056 0xae005802b0002)))) (q (q (q (w 0xfd4015894d0029 0x2c0008093003a 0x171403a81d08067 0x17cc0678021002e) (w 0xac1618014806b 0x404983f5003a 0x7c28040398016 0x17cc00e80070eb2)) (q (w 0x1b401980350b5e 0xe4004800b004a 0x2c000809305a2 0x741fa802b002a) (w 0x1dc407581bc803f 0xa7c05d40358056 0x3fc2248049006a 0x1c42f9802b0ee2))) (q (q (w 0x94036800b003e 0x404982d10012 0xfd401580150016 0x1d449b401f803a) (w 0x24c00e802b002a 0xcc2f9800b0002 0x241fa802500da 0xe8c1618724806b)) (q (w 0x119400183250fb6 0x1ad4306856f0b5e 0x292c32f85650ca6 0x24058864d118a) (w 0xaac328889d1462 0x7c05a8035002e 0x404981b90a1e 0xfd401580150016)))))))) (q (q (q (q (q (w 0x1072001c007003a 0x107c33e83851012 0x22740018a4d06b6 0x193432888a30ade) (w 0x5c2d782ab012a 0x1b401985f3006a 0x6e40588009004a 0xac00a80070a1e)) (q (w 0x7c05a801d07ea 0xe00580010126 0x1c224893f0009 0x2414e80170b5e) (w 0xaac04a864d10f2 0x24012806d0ee2 0xfd401580150372 0x7c05a8007003a))) (q (q (w 0xc00580010126 0x17cc0208104802f 0x1b40058003002e 0x24c1688009004a) (w 0xac00a800b0002 0x1d9a001c01d07ea 0x5600180050ac6 0x5e437809d0ee1)) (q (w 0x7e3fb809d0eb1 0xae39a809d0e25 0x6405280cf004d 0x9e2da80030016) (w 0x65403e4033813a 0x2c01080270066 0xd60028766804f 0x404982b70019)))) (q (q (q (w 0x740058009000e 0xe600187f710de 0x2aa201fc015013a 0x16dc449845701c2) (w 0xadc29b8509008a 0x131400580010126 0x242d180070e26 0xe401f87710eb2)) (q (w 0x9e01380150686 0x1c00081690125 0x21bc01cc00b0012 0x54001808d0006) (w 0xfe04e80270566 0xc3b3803914cd 0x5600a803f0ee2 0x9c00a80330209))) (q (q (w 0x24074801c802b 0x3c00580150002 0x14dc02240158012 0x5c01585a30d12) (w 0x54001800b058a 0x74262800f004a 0x9e00385090012 0x2c17e847f0615)) (q (w 0x1502015c009001e 0x2b9c067802b058a 0x2c01385f308a6 0xb0c004800f013a) (w 0x9e2b180290126 0xa401380e9003d 0x240078003003a 0x1fdc0008062803f))))) (q (q (w 0x74005801f001a 0x2b7c007401f8006 0xf40bb40278012 0x119c46286cb0d6a) (w 0x1bfc380803704a6 0x72410b85370dee 0x274c2d1846b0d12 0x158c2ad8509004e)) (q (w 0x9400a801d000e 0x2400080930162 0xb4404940158016 0x9600a800b0002) (w 0xc0038b9f002d 0x6e40128009001e 0x2c0008093002a 0x560138563000e))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1482796),(1,1867861),(2,12953264230),(3,1867876),(4,1867902),(5,1867821),(6,125358553440296),(7,1572991),(8,729666712316706881),(9,12148080680),(10,1867989),(12,141301472264276),(13,819747501359145000),(14,1867872),(15,1867958),(16,106115556016156),(17,15570837630),(22,41875022617354281711918018636162474004),(23,121510733455388),(24,1384600),(26,954869230720417816),(29,9482680415509814976614),(32,9445872482560169418796),(35,12147949608),(40,70125667449931523448709217),(42,1031441425945133208),(46,1253478),(47,869294795787780124),(48,125908511531156),(54,1572928),(55,106114550341660),(66,15570837600),(71,128657626185941),(73,1474612),(75,17249050750),(76,15368462389),(83,1044961022262403116),(94,12147949633),(97,117107988783132),(98,426028),(100,17248559230),(106,117107988668444),(116,98964570120217),(119,121510330736668),(120,106115557138460),(154,106115691372688),(167,125905424130092),(212,129203489095812),(231,14362927207),(237,1044961018973954181),(255,4686035998007800078361),(257,1908838),(262,125906363687014),(277,125906229174374),(325,106114751733804),(326,1581152),(377,108312768168068),(383,130307497500716),(397,1876181),(405,7121298999746523037740),(436,109412279795844),(451,572025878663061589),(456,100067638968345),(469,105565331324982),(498,10201079863),(503,116558433779765),(512,4686036001304657371177),(599,1044941227764777105),(638,17248559200),(648,2097254),(649,16980123750),(689,1744998),(777,1482810),(1153,1876121),(1173,16980443329),(1206,64685353525544478472675368),(1255,572025879065370665),(1280,1134990677303025705),(1287,1876183),(1296,120960709206212),(1370,1031427680908943508),(1487,572025879065829412)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2478316 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (w 0x2400782d10069 0x4049801d001a 0x5e0058003002a 0x340dc8b9f0011) (w 0x540008093003a 0x1e00b80070016 0x21bc00c804107dd 0x540008093000e)) (q (w 0x3c001800b003e 0x1e10680038012 0xa004c51d0005 0xde4001400b8a42) (w 0x561bb8002801b 0xa00bc1d90005 0xbfc001401989da 0x7e2748002803b))) (q (q (w 0xa012cab50005 0x76c0014027941e 0xae02a80028053 0xa019c9030005) (w 0x8ac00140358636 0xe60538002806f 0xa01ec14f0005 0x264001403f80c2)) (q (w 0x10603680038126 0xbca00ac0150031 0x9414c829b0052 0x158c1f7401981e2) (w 0x1d641618752804b 0x1404980310722 0xda401d40298082 0xa642ce829b0352)))) (q (q (q (w 0xee01b82030a22 0xec03683e50755 0x1da2014c05d0052 0x3a43b84043870e) (w 0x1261688768808b 0x94022838712da 0x158c0498005004e 0x166427e80c9000e)) (q (w 0x1602080290406 0x1b414f829b0021 0xa402e80370076 0x1e2898005800a) (w 0x1c00780970b31 0x52002c203000a 0x1e01e800b003a 0x7ec09a806f0655))) (q (q (w 0xa2c01e8219095e 0x7a007c0210016 0x2e00580170032 0x354061803906d1) (w 0x73c510803f005e 0x46002800d0012 0x44015800700a1 0x1e004800d087a)) (q (w 0x6c16182d10eb1 0xb4402140118062 0x44007896d07de 0x1140038093004e) (w 0xebc077808e800f 0x10f40158051075a 0x25b2006c009001a 0x73c00689cf0062))))) (q (q (q (w 0x1140028007004e 0x184a003c0090046 0x4c0028401063a 0x8c000800b00be) (w 0x280400940018012 0xa54005805f0002 0xcc0048085000e 0x164e780048003)) (q (w 0x9c018896d0045 0x1d9a003c0350012 0x12401181ff070e 0x2401a8007004e) (w 0x1402340078002 0x1c04980c50046 0xb401140058012 0x11940b58009004e))) (q (w 0x1dc401a886f015a 0xa340198001000a 0x603680091256 0xcc00080bd0006) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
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
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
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
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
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
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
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
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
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
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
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
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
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
  intro h28 h30 h56 h58 h64 h89 h92 h100 h122 h123 h124
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u25 := (R u89 Z1235 89)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u89 Z2941 89) 121)
  have u113 := (R u121 (R u89 Z2943 89) 121)
  have u105 := (R u121 (R u89 Z2944 89) 121)
  have u60 := (R u124 Z3052 124)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478316 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4048,(R u1 Z5 1),(R u1 Z5 1)⟩,Z964,(R Z2143 u58 58),Z3322⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4151,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u56 Z1201 56),Z2373,Z3651⟩,⟨(R u28 Z552 28),Z1542,(R (R Z2642 u113 113) u123 123),Z3878⟩,⟨Z794,Z1763,(R u57 Z2923 57),Z3966⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4068,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1024,Z2224,Z3385⟩,⟨(R u89 (R u65 Z427 65) 89),(R u121 (R u89 Z1277 89) 121),Z2430,Z3727⟩,⟨(R Z625 u5 5),Z1569,(R u100 Z2689 100),Z3903⟩,⟨(R u65 Z840 65),(R u100 Z1870 100),(R u124 (R (R Z3104 u92 92) u122 122) 124),Z3988⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4091,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1103,(R u124 Z2265 124),Z3530⟩,⟨Z472,(R u28 Z1395 28),Z2477,Z3782⟩,⟨Z704,Z1605,(R u56 Z2769 56),Z3927⟩,⟨Z883,(R u37 Z1912 37),Z3200,Z4008⟩⟩,⟨⟨⟨Z287,Z4129,Z287,Z287⟩,(R u71 Z1161 71),Z2340,Z3591⟩,⟨Z493,(R u89 Z1490 89),(R Z2567 u58 58),Z3829⟩,⟨(R u71 Z749 71),(R u37 (R u1 Z1672 1) 37),Z2832,Z3947⟩,⟨Z910,Z2011,(R (R Z3259 u123 123) u125 125),Z4027⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4052,(R u65 Z23 65),(R u65 Z23 65)⟩,Z971,(R (R Z2167 u105 105) u122 122),Z3333⟩,⟨⟨(R u7 Z344 7),Z4157,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1213,Z2377,Z3670⟩,⟨Z583,Z1546,(R u56 Z2648 56),Z3882⟩,⟨Z798,(R u100 Z1799 100),(R u57 Z3010 57),Z3973⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4072,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1032,(R (R Z2247 u36 36) u60 60),Z3422⟩,⟨Z450,(R u28 Z1302 28),Z2437,Z3754⟩,⟨(R Z651 u69 69),Z1580,Z2722,Z3907⟩,⟨Z866,(R u37 (R Z1888 u5 5) 37),(R u57 Z3112 57),Z3992⟩⟩,⟨⟨⟨(R u100 Z182 100),Z4099,(R u100 Z182 100),(R u100 Z182 100)⟩,Z1116,(R u124 (R u100 Z2269 100) 124),Z3546⟩,⟨Z478,(R u28 Z1400 28),(R u57 Z2497 57),Z3787⟩,⟨(R u7 Z719 7),(R (R Z1630 u30 30) u64 64),Z2786,Z3935⟩,⟨Z894,(R u101 Z1936 101),(R Z3210 u122 122),Z4012⟩⟩,⟨⟨⟨(R u7 Z312 7),Z4133,(R u7 Z312 7),(R u7 Z312 7)⟩,(R u71 Z1172 71),Z2344,Z3612⟩,⟨Z514,Z1529,(R (R Z2591 u113 113) u122 122),Z3837⟩,⟨Z769,(R u101 (R u65 Z1698 65) 101),(R u56 Z2862 56),Z3952⟩,⟨Z924,(R Z2061 u120 120),Z3294,Z4033⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4057,(R u65 Z33 65),(R u65 Z33 65)⟩,Z993,Z2191,Z3351⟩,⟨(R u71 Z368 71),(R Z1231 u120 120),Z2382,Z3710⟩,⟨(R Z597 u92 92),Z1555,(R u124 Z2675 124),Z3886⟩,⟨Z803,(R u100 Z1859 100),(R u57 Z3014 57),Z3979⟩⟩,⟨⟨⟨Z87,Z4078,Z87,Z87⟩,Z1051,(R u124 Z2255 124),Z3465⟩,⟨Z456,(R (R Z1340 u92 92) u122 122),Z2450,Z3759⟩,⟨Z679,Z1584,(R u56 Z2755 56),Z3914⟩,⟨Z873,(R u101 Z1898 101),(R u57 Z3123 57),Z3998⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4115,(R u100 Z186 100),(R u100 Z186 100)⟩,Z1129,(R u101 Z2304 101),Z3568⟩,⟨Z482,(R u28 Z1408 28),Z2544,Z3801⟩,⟨(R u7 Z725 7),Z1648,Z2799,Z3939⟩,⟨Z901,(R u37 (R u7 Z1962 7) 37),(R Z3232 u64 64),Z4018⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4139,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u56 Z1186 56),Z2349,Z3616⟩,⟨Z526,Z1533,Z2597,Z3861⟩,⟨Z776,(R Z1734 u36 36),(R (R u56 Z2880 56) u64 64),Z3958⟩,⟨Z935,(R u57 Z2076 57),(R u124 Z3302 124),Z4037⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4063,(R u1 Z40 1),(R u1 Z40 1)⟩,(R Z1018 u92 92),(R (R Z2219 u105 105) u123 123),Z3378⟩,⟨Z387,(R u121 (R u89 Z1270 89) 121),Z2389,Z3716⟩,⟨Z605,Z1562,(R u124 Z2682 124),Z3898⟩,⟨Z811,(R u100 Z1866 100),(R u124 (R (R (R Z3100 u92 92) u122 122) u123 123) 124),Z3983⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4087,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1098 u30 30),(R u100 Z2260 100),Z3515⟩,⟨Z461,(R u28 Z1349 28),(R Z2460 u64 64),Z3775⟩,⟨Z694,Z1589,(R u56 Z2765 56),Z3923⟩,⟨Z879,(R u37 Z1906 37),(R (R (R Z3180 u30 30) u58 58) u64 64),Z4002⟩⟩,⟨⟨⟨Z264,Z4121,Z264,Z264⟩,(R u7 Z1141 7),Z2330,Z3577⟩,⟨Z486,Z1447,(R Z2562 u58 58),Z3825⟩,⟨(R u71 Z740 71),(R Z1655 u92 92),(R u56 Z2808 56),Z3943⟩,⟨Z905,(R u101 (R u71 Z1988 71) 101),(R Z3236 u64 64),Z4023⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4145,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u56 Z1195 56),Z2362,Z3632⟩,⟨Z545,Z1538,Z2618,Z3874⟩,⟨Z785,(R u100 Z1752 100),(R (R u56 Z2885 56) u64 64),Z3962⟩,⟨Z947,(R Z2138 u58 58),(R Z3314 u120 120),Z4042⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4049,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z966,Z2156,Z3325⟩,⟨⟨(R u7 Z337 7),Z4152,(R u7 Z337 7),(R u7 Z337 7)⟩,(R u56 Z1202 56),Z2374,Z3661⟩,⟨(R u28 Z558 28),Z1543,(R (R Z2644 u113 113) u123 123),Z3879⟩,⟨Z795,Z1765,(R u57 Z2924 57),Z3967⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4069,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1025,Z2227,Z3386⟩,⟨Z440,(R u121 (R u89 Z1279 89) 121),Z2432,Z3733⟩,⟨Z628,Z1571,(R u124 (R u100 Z2693 100) 124),Z3904⟩,⟨(R u89 (R u65 Z845 65) 89),(R u37 Z1873 37),(R u57 Z3106 57),Z3989⟩⟩,⟨⟨⟨Z141,Z4092,Z141,Z141⟩,Z1105,(R u124 (R u100 Z2266 100) 124),Z3531⟩,⟨Z473,(R u28 Z1396 28),Z2486,Z3783⟩,⟨(R u7 Z710 7),Z1606,Z2771,Z3928⟩,⟨Z884,Z1931,(R (R Z3206 u122 122) u125 125),Z4009⟩⟩,⟨⟨⟨Z290,Z4130,Z290,Z290⟩,(R u71 Z1163 71),Z2341,Z3594⟩,⟨Z503,(R Z1497 u125 125),Z2580,Z3830⟩,⟨(R u71 Z751 71),(R u37 (R u1 Z1677 1) 37),Z2850,Z3949⟩,⟨Z913,(R u56 Z2025 56),(R (R Z3260 u123 123) u125 125),Z4028⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4054,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u28 Z972 28),(R (R Z2168 u105 105) u122 122),Z3335⟩,⟨⟨(R u71 Z363 71),Z4160,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1219,Z2378,Z3677⟩,⟨(R Z593 u92 92),Z1550,Z2651,Z3883⟩,⟨Z800,Z1817,(R u57 Z3011 57),Z3974⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4073,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1041,(R u100 Z2251 100),Z3433⟩,⟨Z452,(R (R (R Z1313 u25 25) u30 30) u58 58),Z2440,Z3756⟩,⟨Z652,Z1581,(R u101 Z2729 101),Z3908⟩,⟨Z868,(R u101 Z1890 101),(R u57 Z3116 57),Z3993⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4100,(R u100 Z183 100),(R u100 Z183 100)⟩,Z1123,Z2276,Z3548⟩,⟨Z479,(R u28 Z1402 28),(R u57 Z2499 57),Z3789⟩,⟨(R u7 Z720 7),Z1641,Z2788,Z3936⟩,⟨Z895,(R u101 Z1937 101),Z3211,Z4015⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4134,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u71 Z1174 71),Z2345,Z3613⟩,⟨Z522,Z1530,(R (R Z2592 u113 113) u122 122),Z3839⟩,⟨Z771,Z1712,(R u56 Z2863 56),Z3953⟩,⟨Z926,(R u57 Z2067 57),(R u124 Z3296 124),Z4034⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4058,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1002,Z2193,Z3372⟩,⟨(R u71 Z369 71),(R Z1232 u120 120),Z2383,Z3712⟩,⟨(R Z598 u92 92),Z1556,(R u100 Z2676 100),Z3895⟩,⟨Z804,(R u100 Z1860 100),(R u57 Z3015 57),Z3980⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4084,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1058,(R u124 (R u100 Z2257 100) 124),Z3469⟩,⟨Z457,Z1341,(R Z2456 u64 64),Z3760⟩,⟨Z680,Z1585,Z2758,Z3920⟩,⟨Z875,(R u101 Z1899 101),(R u57 Z3124 57),Z3999⟩⟩,⟨⟨⟨(R u100 Z187 100),Z4116,(R u100 Z187 100),(R u100 Z187 100)⟩,(R u7 Z1135 7),(R u101 Z2311 101),Z3569⟩,⟨Z483,(R u28 Z1411 28),Z2547,Z3806⟩,⟨Z728,Z1652,(R Z2802 u120 120),Z3940⟩,⟨Z902,(R u37 (R u7 Z1971 7) 37),(R Z3233 u64 64),Z4019⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4140,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u56 Z1189 56),Z2358,Z3617⟩,⟨Z529,Z1534,Z2615,Z3866⟩,⟨Z777,(R Z1735 u36 36),(R (R u56 Z2881 56) u64 64),Z3959⟩,⟨Z938,(R u57 Z2080 57),(R u124 Z3303 124),Z4039⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4064,(R u1 Z42 1),(R u1 Z42 1)⟩,(R Z1020 u92 92),(R (R Z2220 u105 105) u123 123),Z3380⟩,⟨(R u65 Z415 65),(R u121 (R u89 Z1271 89) 121),Z2392,Z3718⟩,⟨Z606,Z1563,(R u100 Z2683 100),Z3899⟩,⟨(R u1 Z814 1),(R u100 Z1867 100),(R u124 (R (R (R Z3101 u92 92) u122 122) u123 123) 124),Z3984⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4088,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1099,(R u124 Z2261 124),Z3519⟩,⟨Z467,(R Z1367 u25 25),(R Z2461 u64 64),Z3776⟩,⟨Z699,Z1592,(R u56 Z2766 56),Z3924⟩,⟨Z880,(R u37 Z1907 37),(R (R (R Z3181 u30 30) u58 58) u64 64),Z4004⟩⟩,⟨⟨⟨Z267,Z4122,Z267,Z267⟩,(R u7 Z1145 7),Z2332,Z3583⟩,⟨Z488,(R (R Z1469 u25 25) u30 30),(R Z2563 u58 58),Z3826⟩,⟨(R u71 Z742 71),(R Z1657 u92 92),(R u56 Z2811 56),Z3944⟩,⟨Z906,(R u101 (R u71 Z1997 71) 101),Z3246,Z4024⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4146,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u56 Z1197 56),Z2365,Z3635⟩,⟨Z546,Z1539,Z2619,Z3875⟩,⟨Z787,(R u100 Z1753 100),(R u57 Z2919 57),Z3963⟩,⟨Z948,(R Z2140 u58 58),Z3318,Z4043⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4050,(R u65 Z19 65),(R u65 Z19 65)⟩,Z969,(R (R Z2164 u105 105) u122 122),Z3327⟩,⟨⟨(R u7 Z338 7),Z4153,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1203,Z2375,Z3663⟩,⟨Z568,Z1544,(R (R Z2646 u113 113) u123 123),Z3880⟩,⟨Z796,(R Z1787 u36 36),(R u57 Z2926 57),Z3971⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4070,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1028,Z2230,Z3390⟩,⟨Z444,(R u121 (R u89 Z1280 89) 121),Z2435,Z3739⟩,⟨Z631,Z1572,(R u37 Z2703 37),Z3905⟩,⟨(R u89 (R u65 Z851 65) 89),(R u37 Z1879 37),(R u57 Z3110 57),Z3990⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4093,(R Z164 u36 36),(R Z164 u36 36)⟩,Z1114,(R u100 Z2267 100),Z3534⟩,⟨Z476,(R u28 Z1397 28),(R u57 Z2490 57),Z3784⟩,⟨(R u7 Z713 7),(R u28 Z1611 28),Z2772,Z3929⟩,⟨Z891,(R u101 Z1932 101),(R (R Z3207 u122 122) u125 125),Z4010⟩⟩,⟨⟨⟨Z293,Z4131,Z293,Z293⟩,(R u71 Z1165 71),Z2342,Z3596⟩,⟨Z509,Z1527,(R (R Z2588 u113 113) u122 122),Z3833⟩,⟨Z758,(R u37 (R u1 Z1678 1) 37),(R Z2855 u120 120),Z3950⟩,⟨Z917,(R u56 Z2027 56),(R (R Z3263 u123 123) u125 125),Z4029⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4055,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u28 Z975 28),(R Z2169 u122 122),Z3337⟩,⟨⟨(R u71 Z366 71),Z4161,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1222,Z2379,Z3707⟩,⟨(R Z595 u92 92),Z1553,(R u56 Z2654 56),Z3884⟩,⟨Z801,(R u100 Z1853 100),(R u57 Z3012 57),Z3975⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4074,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1046 u5 5),(R u124 Z2252 124),Z3449⟩,⟨Z453,(R u89 Z1319 89),Z2444,Z3757⟩,⟨(R Z675 u30 30),Z1582,Z2753,Z3909⟩,⟨Z869,(R u101 Z1891 101),(R u57 Z3117 57),Z3994⟩⟩,⟨⟨⟨Z184,Z4102,Z184,Z184⟩,Z1126,(R u37 Z2284 37),Z3563⟩,⟨Z480,(R u28 Z1405 28),(R u57 Z2503 57),Z3791⟩,⟨(R u7 Z722 7),Z1642,Z2797,Z3937⟩,⟨Z897,(R u101 Z1939 101),Z3225,Z4016⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4135,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u71 Z1175 71),Z2346,Z3614⟩,⟨Z523,Z1531,(R Z2593 u122 122),Z3841⟩,⟨Z773,Z1729,(R u56 Z2869 56),Z3954⟩,⟨Z930,(R u57 Z2070 57),(R u124 Z3297 124),Z4035⟩⟩⟩,⟨⟨⟨⟨Z35,Z4059,Z35,Z35⟩,Z1008,Z2194,Z3373⟩,⟨(R u71 Z370 71),(R u121 (R u89 Z1265 89) 121),Z2385,Z3713⟩,⟨Z599,Z1557,Z2677,Z3896⟩,⟨Z806,(R u100 Z1863 100),(R u124 Z3095 124),Z3981⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4085,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1076,(R u100 Z2258 100),Z3500⟩,⟨Z459,(R u28 Z1346 28),(R Z2458 u64 64),Z3762⟩,⟨Z682,Z1586,Z2760,Z3921⟩,⟨Z877,(R u101 Z1901 101),Z3158,Z4000⟩⟩,⟨⟨⟨Z188,Z4118,Z188,Z188⟩,(R u7 Z1137 7),(R (R Z2325 u105 105) u125 125),Z3570⟩,⟨Z484,(R (R u28 Z1416 28) u60 60),Z2551,Z3820⟩,⟨(R u71 Z736 71),(R Z1653 u92 92),Z2806,Z3941⟩,⟨Z903,(R u37 (R u7 Z1973 7) 37),(R Z3234 u64 64),Z4020⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4141,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u56 Z1191 56),Z2359,Z3619⟩,⟨Z540,Z1535,Z2616,Z3868⟩,⟨Z778,(R u100 Z1749 100),(R (R u56 Z2883 56) u64 64),Z3960⟩,⟨Z944,Z2117,Z3306,Z4040⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4065,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z1021 u92 92),(R Z2221 u123 123),Z3382⟩,⟨(R u89 (R u65 Z421 65) 89),(R u121 (R u89 Z1274 89) 121),Z2401,Z3719⟩,⟨Z609,Z1566,(R u124 (R u100 Z2687 100) 124),Z3900⟩,⟨(R u1 Z817 1),(R u100 Z1868 100),(R u124 (R (R (R Z3102 u92 92) u122 122) u123 123) 124),Z3985⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4089,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1100 u30 30),(R u124 (R u100 Z2263 100) 124),Z3521⟩,⟨Z469,(R u89 Z1381 89),Z2462,Z3778⟩,⟨Z701,Z1598,(R u56 Z2767 56),Z3925⟩,⟨Z881,(R u37 Z1909 37),(R (R Z3183 u30 30) u58 58),Z4006⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4123,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u7 Z1146 7),Z2335,Z3585⟩,⟨Z490,(R (R Z1470 u25 25) u30 30),(R Z2565 u58 58),Z3827⟩,⟨(R u71 Z745 71),(R Z1658 u92 92),(R u56 Z2813 56),Z3945⟩,⟨Z907,(R u101 (R u71 Z1999 71) 101),Z3247,Z4025⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4147,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u56 Z1198 56),Z2370,Z3644⟩,⟨Z547,Z1540,Z2620,Z3876⟩,⟨Z790,(R u100 Z1754 100),(R u57 Z2920 57),Z3964⟩,⟨Z950,(R Z2141 u58 58),Z3319,Z4044⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4051,(R u65 Z22 65),(R u65 Z22 65)⟩,Z970,(R (R Z2166 u105 105) u122 122),Z3328⟩,⟨⟨(R u7 Z343 7),Z4156,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1210,Z2376,Z3665⟩,⟨Z574,Z1545,Z2647,Z3881⟩,⟨Z797,(R Z1788 u36 36),(R (R u57 (R Z2929 u25 25) 57) u58 58),Z3972⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4071,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1030,Z2236,Z3413⟩,⟨Z446,Z1288,Z2436,Z3752⟩,⟨Z635,Z1574,(R u37 Z2712 37),Z3906⟩,⟨Z864,(R u37 Z1880 37),(R u57 Z3111 57),Z3991⟩⟩,⟨⟨⟨Z181,Z4094,Z181,Z181⟩,Z1115,(R u124 Z2268 124),Z3545⟩,⟨Z477,(R u28 Z1399 28),(R u57 Z2493 57),Z3786⟩,⟨(R u7 Z714 7),(R u28 Z1623 28),Z2784,Z3930⟩,⟨Z892,(R u101 Z1934 101),(R (R Z3209 u122 122) u125 125),Z4011⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4132,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u71 Z1167 71),Z2343,Z3610⟩,⟨Z512,Z1528,(R (R Z2589 u113 113) u122 122),Z3835⟩,⟨Z759,(R u101 (R u65 Z1692 65) 101),(R Z2856 u120 120),Z3951⟩,⟨Z921,(R u56 Z2031 56),(R u124 Z3291 124),Z4032⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4056,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u28 Z981 28),Z2170,Z3339⟩,⟨⟨(R u71 Z367 71),Z4167,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1225,Z2381,Z3708⟩,⟨(R Z596 u92 92),Z1554,(R u56 Z2660 56),Z3885⟩,⟨Z802,(R u100 Z1854 100),(R u57 Z3013 57),Z3978⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4077,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1049 u5 5),Z2253,Z3458⟩,⟨Z455,(R u89 Z1322 89),Z2446,Z3758⟩,⟨(R Z678 u30 30),Z1583,(R u56 Z2754 56),Z3910⟩,⟨Z871,(R u101 Z1892 101),(R u57 Z3118 57),Z3997⟩⟩,⟨⟨⟨(R u100 Z185 100),Z4114,(R u100 Z185 100),(R u100 Z185 100)⟩,Z1128,Z2299,Z3566⟩,⟨Z481,(R u28 Z1406 28),Z2541,Z3792⟩,⟨(R u7 Z723 7),Z1647,Z2798,Z3938⟩,⟨Z899,(R u101 Z1940 101),Z3231,Z4017⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4138,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1182,Z2348,Z3615⟩,⟨Z525,Z1532,Z2594,Z3854⟩,⟨Z774,Z1732,(R u56 Z2875 56),Z3955⟩,⟨Z932,(R u57 Z2074 57),Z3300,Z4036⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4060,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1017 u92 92),(R (R Z2217 u105 105) u123 123),Z3375⟩,⟨Z386,(R u121 (R u89 Z1268 89) 121),Z2388,Z3715⟩,⟨Z602,Z1560,(R u124 (R u100 Z2681 100) 124),Z3897⟩,⟨Z808,(R u100 Z1865 100),(R u124 (R (R Z3099 u122 122) u123 123) 124),Z3982⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4086,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1077,(R u124 Z2259 124),Z3501⟩,⟨Z460,(R u28 Z1347 28),(R Z2459 u64 64),Z3763⟩,⟨Z691,Z1588,(R u56 Z2764 56),Z3922⟩,⟨Z878,(R u101 (R Z1904 u69 69) 101),(R (R Z3179 u58 58) u64 64),Z4001⟩⟩,⟨⟨⟨Z261,Z4120,Z261,Z261⟩,(R u7 Z1139 7),Z2329,Z3575⟩,⟨Z485,(R (R u28 Z1419 28) u60 60),Z2560,Z3823⟩,⟨(R u71 Z739 71),(R Z1654 u92 92),(R u56 Z2807 56),Z3942⟩,⟨Z904,(R u37 (R u7 Z1974 7) 37),(R Z3235 u64 64),Z4021⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4142,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1194,Z2361,Z3620⟩,⟨Z541,Z1537,Z2617,Z3873⟩,⟨Z779,(R u100 Z1750 100),(R (R u56 Z2884 56) u64 64),Z3961⟩,⟨Z945,Z2132,(R u124 Z3309 124),Z4041⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4066,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1022 u92 92),Z2223,Z3384⟩,⟨(R u65 Z424 65),(R u121 (R u89 Z1276 89) 121),Z2404,Z3722⟩,⟨Z618,Z1568,(R u124 Z2688 124),Z3902⟩,⟨(R u1 Z823 1),(R u100 Z1869 100),(R u124 (R (R Z3103 u92 92) u123 123) 124),Z3986⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4090,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1102 u30 30),(R u100 Z2264 100),Z3524⟩,⟨Z470,(R (R Z1392 u92 92) u123 123),Z2474,Z3780⟩,⟨Z702,Z1603,(R u56 Z2768 56),Z3926⟩,⟨Z882,(R u37 Z1910 37),(R (R (R Z3184 u30 30) u58 58) u64 64),Z4007⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4128,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u7 Z1149 7),Z2339,Z3589⟩,⟨Z491,(R (R Z1472 u25 25) u30 30),(R Z2566 u58 58),Z3828⟩,⟨(R u71 Z748 71),(R u37 (R u1 Z1666 1) 37),(R u56 Z2815 56),Z3946⟩,⟨Z908,(R u101 (R u71 Z2000 71) 101),(R (R Z3258 u123 123) u125 125),Z4026⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4148,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u56 Z1200 56),Z2372,Z3645⟩,⟨(R u28 Z549 28),Z1541,(R (R Z2641 u113 113) u123 123),Z3877⟩,⟨Z791,Z1758,(R u57 Z2921 57),Z3965⟩,⟨Z952,(R Z2142 u58 58),Z3321,Z4045⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
