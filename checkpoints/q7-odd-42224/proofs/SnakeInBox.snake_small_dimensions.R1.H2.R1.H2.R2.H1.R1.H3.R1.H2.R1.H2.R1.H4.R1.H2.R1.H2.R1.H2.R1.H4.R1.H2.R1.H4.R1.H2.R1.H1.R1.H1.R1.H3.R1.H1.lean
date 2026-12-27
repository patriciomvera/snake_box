import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s2226918 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3506557) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11879702695) (lf 102157552558725185994768402) (lf 2023651)) (node (node (lf 14161191059) (lf 116558702215196) (lf 14161191059) (lf 14161191059)) (lf 35737953558553) (lf 123709890978005) (lf 1711436585126035516)) (node (node (lf 87421711769747) (lf 131954281152576) (lf 87421711769747) (lf 87421711769747)) (lf 140200551866551) (lf 15772475619) (lf 3490053)) (node (node (lf 123705863938201) (lf 126458199326806) (lf 123705863938201) (lf 123705863938201)) (lf 936859236700815496) (lf 68726792429613) (lf 3260743))) (node (node (node (lf 1122313) (lf 12886007872) (lf 1122313) (lf 1122313)) (lf 62125695672337) (lf 990909030104334484) (lf 2023543)) (node (node (lf 10537312403) (lf 14362001452) (lf 10537312403) (lf 10537312403)) (lf 35738222026797) (lf 9298167940976811344076) (lf 14093884494345342271550)) (node (node (lf 121506572230805) (lf 15435874371) (lf 121506572230805) (lf 121506572230805)) (lf 35737953509409) (lf 9076870068535266394310) (lf 3424537)) (node (node (lf 1368103) (lf 131956831289446) (lf 1368103) (lf 1368103)) (lf 1925339) (lf 110621361578709332299202606) (lf 3424597))) (node (node (node (lf 13691486349) (lf 16107233392) (lf 13691486349) (lf 13691486349)) (lf 1499315) (lf 6510272585) (lf 16577650871)) (node (node (lf 118207768879251) (lf 117659958689846) (lf 118207768879251) (lf 118207768879251)) (lf 16980123837) (lf 140202833862815) (lf 141304359002337)) (node (node (lf 10805829787) (lf 131954818023496) (lf 10805829787) (lf 10805829787)) (lf 581699) (lf 16712016103) (lf 3309867)) (node (lf 1908873) (lf 778319) (lf 13577312605488510992464) (lf 3539301))) (node (node (node (lf 82209907429036952849055752) (lf 116558433779736) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 30239992635415) (lf 14967070875) (lf 8255266875)) (node (node (lf 2214797321) (lf 123157785346106) (lf 2214797321) (lf 2214797321)) (lf 69823216705583) (lf 123709890896033) (lf 141303956119745)) (node (node (lf 35736342732825) (lf 2031695) (lf 35736342732825) (lf 35736342732825)) (lf 97926681079912863791333380) (lf 16040943787) (lf 3391803)) (node (lf 11068532865974057410602) (lf 123709085556937) (lf 1007735) (lf 3457393)))) (node (node (node (node (lf 872488965) (lf 3408255) (lf 872488965) (lf 872488965)) (lf 12819226795) (lf 14698602707) (lf 2056403)) (node (node (lf 14161240211) (lf 126454307012636) (lf 14161240211) (lf 14161240211)) (lf 94905178124558541550665770) (lf 121510733455517) (lf 139104127525053)) (node (node (lf 120407194820755) (lf 13422362691) (lf 120407194820755) (lf 120407194820755)) (lf 140200551833759) (lf 1603338648727339076) (lf 3326217)) (node (node (lf 106113677861009) (lf 139652339056726) (lf 106113677861009) (lf 106113677861009)) (lf 1044949476249731208) (lf 139104396091597) (lf 3244363))) (node (node (node (lf 10268844169) (lf 1105999) (lf 10268844169) (lf 10268844169)) (lf 16174686383) (lf 1098999269653250196) (lf 7986798679)) (node (node (lf 117108525703317) (lf 16107044908) (lf 117108525703317) (lf 117108525703317)) (lf 68723570860077) (lf 1826911) (lf 141304358887647)) (node (node (lf 6936696433977169445004) (lf 2031683) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 11806208975238779502624) (lf 9076870068535266164902) (lf 3326235)) (node (node (lf 10847144907794593103878) (lf 16644964464) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 5167947789) (lf 140203907735783) (lf 3211615))) (node (node (node (lf 1302673) (lf 17046683655) (lf 1302673) (lf 1302673)) (lf 12282388627) (lf 6510256153) (lf 140754200477940)) (node (node (lf 100615985488019) (lf 131953610063926) (lf 100615985488019) (lf 100615985488019)) (lf 1564735) (lf 9371954918371161129118) (lf 141304358969537)) (node (node (lf 10671579287) (lf 14227767375) (lf 10671579287) (lf 10671579287)) (lf 1630403) (lf 16175145161) (lf 3522861)) (node (lf 32438613270563) (lf 1827023) (lf 13577312605488242360368) (lf 3457383))) (node (node (node (lf 14026940553) (lf 126454038577176) (lf 14026940553) (lf 14026940553)) (lf 93696104730989123407855638) (lf 68725987057755) (lf 16980599003)) (node (node (lf 88520954912905) (lf 16644522042) (lf 88520954912905) (lf 88520954912905)) (lf 96114251522628260181950494) (lf 1013431976714698912) (lf 9482770504547611443392)) (node (node (lf 35736342700049) (lf 17046683727) (lf 35736342700049) (lf 35736342700049)) (lf 1630279) (lf 62129722712165) (lf 3350935)) (node (lf 1433647) (lf 132506252353737) (lf 1007715) (lf 3391859)))) (node (node (node (node (lf 73735) (lf 10200743943) (lf 73735) (lf 73735)) (lf 16040583343) (lf 1744981) (lf 1728691)) (node (node (lf 46730922074131) (lf 139648446742556) (lf 46730922074131) (lf 46730922074131)) (lf 105016045559963) (lf 123709890928797) (lf 9445872513899808129212)) (node (node (lf 981871590655615122) (lf 14227767363) (lf 981871590655615122) (lf 981871590655615122)) (lf 9371810785588751483038) (lf 61029942616103) (lf 3244303)) (node (node (lf 7084274890716363292816) (lf 16644833376) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 1695949) (lf 62129856929895) (lf 3440973))) (node (node (node (lf 1155085) (lf 14362001415) (lf 1155085) (lf 1155085)) (lf 16174686353) (lf 999917328870719638) (lf 16712130791)) (node (node (lf 1237015) (lf 102266795671606) (lf 1237015) (lf 1237015)) (lf 68723839311901) (lf 69825364451415) (lf 9445881521099734106334)) (node (node (lf 1302559) (lf 17047249022) (lf 1302559) (lf 1302559)) (lf 141300197728417) (lf 57731273498697) (lf 3178785)) (node (node (lf 127005875364007) (lf 17047683198) (lf 127005875364007) (lf 127005875364007)) (lf 15906513101) (lf 140203773485231) (lf 3318163))) (node (node (node (lf 1433759) (lf 100065759117336) (lf 1433759) (lf 1433759)) (lf 2007229) (lf 6241869851) (lf 2056315)) (node (node (lf 7895918115861830975622) (lf 105565599039546) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 35738356211759) (lf 6510338129) (lf 141304224751857)) (node (node (lf 14966579351) (lf 15033172047) (lf 14966579351) (lf 14966579351)) (lf 55530505183301) (lf 7449960547) (lf 3408183)) (node (lf 10994736881380318601250) (lf 62128917192781) (lf 132507057856721) (lf 3211631))) (node (node (node (lf 7674638256168252833928) (lf 139648178307096) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 105015642742935) (lf 68725987057749) (lf 17114816699)) (node (node (lf 87971199107208) (lf 109964048269376) (lf 87971199107208) (lf 87971199107208)) (lf 140200686117051) (lf 1153045214430625952) (lf 3227907)) (node (node (lf 88521357631641) (lf 14227898452) (lf 88521357631641) (lf 88521357631641)) (lf 7896134315035445444742) (lf 68726792478765) (lf 3473729)) (node (lf 3154468903) (lf 8855446076609906966728) (lf 811059) (lf 3449251)))) (node (node (node (node (lf 1122439) (lf 12214255623) (lf 1122439) (lf 1122439)) (lf 62125695688749) (lf 12544200348022960848916) (lf 2040053)) (node (node (lf 46731190509573) (lf 1597484) (lf 46731190509573) (lf 46731190509573)) (lf 9224227824150619963546) (lf 139103053717709) (lf 14093884496544902529118)) (node (node (lf 85837127663781805736280084) (lf 15033172035) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 35738356260913) (lf 128108608413863) (lf 3440913)) (node (node (lf 2886000675) (lf 16107044964) (lf 2886000675) (lf 2886000675)) (lf 1794255) (lf 69826572574767) (lf 3342673))) (node (node (node (lf 42334217674757) (lf 1106020) (lf 42334217674757) (lf 42334217674757)) (lf 3691405347) (lf 9076798001593970114710) (lf 17114783959)) (node (node (lf 47832446984211) (lf 109963377180726) (lf 47832446984211) (lf 47832446984211)) (lf 12685107357) (lf 123710025195735) (lf 9445881518900173848766)) (node (node (lf 6375612447) (lf 117661166649416) (lf 6375612447) (lf 6375612447)) (lf 9445602264933595480224) (lf 136905372803303) (lf 3227943)) (node (lf 1908903) (lf 15906611405) (lf 9372022478413690945710) (lf 3375461))) (node (node (node (lf 1187857) (lf 13087473688) (lf 1187857) (lf 1187857)) (lf 31339772796967) (lf 14967087323) (lf 8389615675)) (node (node (lf 1677910037) (lf 12482895930) (lf 1677910037) (lf 1677910037)) (lf 69823350956063) (lf 141302345490653) (lf 141304224686273)) (node (node (lf 35736342749213) (lf 15435874383) (lf 35736342749213) (lf 35736342749213)) (lf 46734412128261) (lf 15906726115) (lf 3211577)) (node (lf 15704998059) (lf 62128917192721) (lf 8892402629997261095088) (lf 3342703))) (node (node (node (lf 5570224147) (lf 105563585773596) (lf 5570224147) (lf 5570224147)) (lf 1107989974220161174) (lf 51132995575837) (lf 1711436586065690716)) (node (node (lf 32437539397651) (lf 117660629778496) (lf 32437539397651) (lf 32437539397651)) (lf 140200686117039) (lf 6778806307) (lf 3326211)) (node (node (lf 123705863954585) (lf 138552693194836) (lf 123705863954585) (lf 123705863954585)) (lf 114912455614601) (lf 68727060930637) (lf 3178821)) (node (lf 7449468967) (lf 1728595) (lf 2007267) (lf 3391869))))) (node (node (node (node (node (lf 1204359) (lf 3539325) (lf 1204359) (lf 1204359)) (lf 12819243183) (lf 14430150867) (lf 2023635)) (node (node (lf 10403111059) (lf 117658213859356) (lf 10403111059) (lf 10403111059)) (lf 171527639580696) (lf 139103322218715) (lf 141304224768221)) (node (node (lf 102815008792731) (lf 16644571200) (lf 102815008792731) (lf 102815008792731)) (lf 140200551866543) (lf 128658297348290) (lf 3547567)) (node (node (lf 106113677893777) (lf 131955757547606) (lf 106113677893777) (lf 106113677893777)) (lf 8560226109437932765320) (lf 59930162339885) (lf 3342663))) (node (node (node (lf 13745036271621) (lf 1597575) (lf 13745036271621) (lf 13745036271621)) (lf 62126769446929) (lf 1098999269653364884) (lf 8523800679)) (node (node (lf 117108525670547) (lf 15033172012) (lf 117108525670547) (lf 117108525670547)) (lf 35738222026781) (lf 8265136760400524181660) (lf 115457101795695841518534718)) (node (node (lf 121508719730843) (lf 15436636262) (lf 121508719730843) (lf 121508719730843)) (lf 96716463925156082222497824) (lf 9076870068535266394278) (lf 3522841)) (node (node (lf 56628003266595) (lf 16644882534) (lf 56628003266595) (lf 56628003266595)) (lf 1053962173398220994) (lf 110621361574202983892762670) (lf 3359063))) (node (node (node (lf 385041) (lf 2031623) (lf 385041) (lf 385041)) (lf 1532083) (lf 6510272537) (lf 141303956283625)) (node (node (lf 100615985504407) (lf 123157516910646) (lf 100615985504407) (lf 100615985504407)) (lf 139101174472861) (lf 140202699612375) (lf 141304359002305)) (node (node (lf 10805829783) (lf 16644636744) (lf 10805829783) (lf 10805829783)) (lf 680003) (lf 15638257865) (lf 3326251)) (node (lf 127555161342088) (lf 909391) (lf 13577312605488510992432) (lf 3359079))) (node (node (node (lf 10805715085) (lf 117657945423896) (lf 10805715085) (lf 10805715085)) (lf 34638307581975) (lf 14698569883) (lf 8255135803)) (node (node (lf 3825475609) (lf 12483067962) (lf 3825475609) (lf 3825475609)) (lf 69823216705567) (lf 141302345474209) (lf 141303419248833)) (node (node (lf 53328528777241) (lf 2031823) (lf 53328528777241) (lf 53328528777241)) (lf 117111747322053) (lf 15772442795) (lf 3440955)) (node (lf 90673421238059478307651596) (lf 132505178579145) (lf 974947) (lf 3482023)))) (node (node (node (node (lf 4630585349) (lf 3441023) (lf 4630585349) (lf 4630585349)) (lf 16040452267) (lf 14430134419) (lf 2056371)) (node (node (lf 7748434236364146507923) (lf 131951865233436) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 94905178124558541550665754) (lf 139103053766813) (lf 9445872513900345131228)) (node (node (lf 120409073901723) (lf 13423370312) (lf 120409073901723) (lf 120409073901723)) (lf 7084410014100092207262) (lf 1603340847750594628) (lf 3178765)) (node (node (lf 123705863905425) (lf 15033204832) (lf 123705863905425) (lf 123705863905425)) (lf 876621) (lf 131957302051020) (lf 3260747))) (node (node (node (lf 13490069641) (lf 1695879) (lf 13490069641) (lf 13490069641)) (lf 132504104607919) (lf 1761367) (lf 7986798647)) (node (node (lf 14295441557) (lf 2031660) (lf 14295441557) (lf 14295441557)) (lf 68723570860061) (lf 69825498701915) (lf 141304358887615)) (node (node (lf 8117288054694580748428) (lf 2031811) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 11806208975238511067168) (lf 9076870067985174806694) (lf 3391773)) (node (node (lf 12282355879) (lf 138554572243056) (lf 12282355879) (lf 12282355879)) (lf 100344827939109294114897932) (lf 132507192058031) (lf 3244383))) (node (node (node (lf 1433745) (lf 17046757502) (lf 1433745) (lf 1433745)) (lf 12550824083) (lf 5704851481) (lf 136905708437736)) (node (node (lf 118209782145171) (lf 16644489270) (lf 118209782145171) (lf 118209782145171)) (lf 35738356244535) (lf 9371950412022486253726) (lf 141304358904033)) (node (node (lf 12819095707) (lf 14228774996) (lf 12819095707) (lf 12819095707)) (lf 1728707) (lf 16712016073) (lf 3457327)) (node (lf 58826892337187) (lf 1958095) (lf 13577312604388730732592) (lf 3539303))) (node (node (node (lf 11879587985) (lf 131951596797976) (lf 11879587985) (lf 11879587985)) (lf 93696104703966975552176150) (lf 53332555816989) (lf 16980598971)) (node (node (lf 720660063086346376) (lf 138550948364346) (lf 720660063086346376) (lf 720660063086346376)) (lf 106115691405495) (lf 1153045214564941984) (lf 9482761497348356702400)) (node (node (lf 53330676293657) (lf 17047347326) (lf 53330676293657) (lf 53330676293657)) (lf 56630687899719) (lf 68727060930667) (lf 3375425)) (node (lf 3288719399) (lf 123709085524113) (lf 1007699) (lf 3424627)))) (node (node (node (node (lf 188423) (lf 10201653272) (lf 188423) (lf 188423)) (lf 8781505959783715651750) (lf 6241820755) (lf 9224480056518695862450)) (node (node (lf 15944596496389) (lf 12214255660) (lf 15944596496389) (lf 15944596496389)) (lf 7010609527555859234970) (lf 139103322218701) (lf 9335178535360133824700)) (node (node (lf 981886983952629915) (lf 14228676692) (lf 981886983952629915) (lf 981886983952629915)) (lf 9371806279240076607646) (lf 108203214782563847118798918) (lf 3260687)) (node (node (lf 8264866511433774596240) (lf 138553498501216) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 1679555) (lf 69826572574827) (lf 3490125))) (node (node (node (lf 15944059559941) (lf 14362402902) (lf 15944059559941) (lf 15944059559941)) (lf 132504104607889) (lf 1108007568553951382) (lf 16712130775)) (node (node (lf 30238247673875) (lf 105565330604086) (lf 30238247673875) (lf 30238247673875)) (lf 68723570745373) (lf 69825364418591) (lf 9445881521099734106302)) (node (node (lf 2214846491) (lf 13422420040) (lf 2214846491) (lf 2214846491)) (lf 869299194305052832) (lf 62129454243913) (lf 3359011)) (node (node (lf 1035927981531652230) (lf 139654889193596) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 14832738501) (lf 140203773452463) (lf 3342687))) (node (node (node (lf 1695903) (lf 102264782405656) (lf 1695903) (lf 1695903)) (lf 2007189) (lf 6376087579) (lf 8523849851)) (node (node (lf 7896026205551489900678) (lf 12482797626) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 35738356211743) (lf 6510321745) (lf 141304224751841)) (node (node (lf 14966841503) (lf 15034081376) (lf 14966841503) (lf 14966841503)) (lf 55531042054213) (lf 7449960491) (lf 3424567)) (node (lf 129205167055019) (lf 62127843418129) (lf 132507057660081) (lf 3260783))) (node (node (node (lf 1204243) (lf 10469343260) (lf 1204243) (lf 1204243)) (lf 135802505322647) (lf 68725987057741) (lf 16846250171)) (node (node (lf 87971199090824) (lf 12885549120) (lf 87971199090824) (lf 87971199090824)) (lf 106115691372719) (lf 1859683) (lf 3252619)) (node (node (lf 106113677910173) (lf 126458065109076) (lf 106113677910173) (lf 106113677910173)) (lf 8486430125394151096454) (lf 68727060930661) (lf 3506497)) (node (lf 4228243499) (lf 8265082710607389065360) (lf 13651140118577370775602) (lf 3187075)))) (node (node (node (node (lf 1237127) (lf 12214919222) (lf 1237127) (lf 1237127)) (lf 62126769446959) (lf 117112149942421) (lf 16980549845)) (node (node (lf 86321931657363) (lf 13422362668) (lf 86321931657363) (lf 86321931657363)) (lf 9224218816401005428890) (lf 121510330736797) (lf 14093884496544902529086)) (node (node (lf 85837127663781805736280076) (lf 15033983072) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 35738356228145) (lf 127008828350631) (lf 3490065)) (node (node (lf 6644097059) (lf 2031716) (lf 6644097059) (lf 6644097059)) (lf 1925327) (lf 69826438324327) (lf 3227987))) (node (node (node (lf 42334217805837) (lf 15435874311) (lf 42334217805837) (lf 42334217805837)) (lf 3691405331) (lf 6510272597) (lf 17114783927)) (node (node (lf 84023517438318590189256710) (lf 12214460470) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 16980091067) (lf 140202833862875) (lf 9408965512754617893054)) (node (node (lf 4228112411) (lf 123158724870216) (lf 4228112411) (lf 4228112411)) (lf 1153027620231053472) (lf 132506789404873) (lf 3309863)) (node (lf 15637733513) (lf 15906480269) (lf 1974385) (lf 3391845))) (node (node (node (lf 1140957193) (lf 109961363914776) (lf 1140957193) (lf 1140957193)) (lf 34638441930791) (lf 16846135515) (lf 8523833451)) (node (node (lf 2214797335) (lf 13893058618) (lf 2214797335) (lf 2214797335)) (lf 34638576148527) (lf 123710025212065) (lf 141304224555201)) (node (node (lf 35736342749209) (lf 15436734566) (lf 35736342749209) (lf 35736342749209)) (lf 55530505150469) (lf 16846266603) (lf 3227961)) (node (lf 26941055131661) (lf 101553310987325458780586000) (lf 9445818464107209818288) (lf 3375473))) (node (node (node (lf 82814444134824463330082835) (lf 13087506460) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1107986125593821334) (lf 68725718556701) (lf 1711436586065690684)) (node (node (lf 50031738724379) (lf 123158187999296) (lf 50031738724379) (lf 50031738724379)) (lf 140200686117023) (lf 7181492323) (lf 3350935)) (node (node (lf 123708011454623) (lf 139652204838996) (lf 123708011454623) (lf 123708011454623)) (lf 128106595147913) (lf 68727060930605) (lf 3227973)) (node (lf 7449600047) (lf 5839167571) (lf 2007251) (lf 3416479))))) (node (node (node (node (node (lf 1597587) (lf 3359103) (lf 1597587) (lf 1597587)) (lf 16040468655) (lf 14698586323) (lf 2023603)) (node (node (lf 12013723795) (lf 123155772080156) (lf 12013723795) (lf 12013723795)) (lf 171528109367320) (lf 123709890977949) (lf 139105067049149)) (node (node (lf 102814874558611) (lf 138551351017536) (lf 102814874558611) (lf 102814874558611)) (lf 140200551866527) (lf 13134568226422340206660) (lf 3178761)) (node (node (lf 123705863938193) (lf 16644751446) (lf 123705863938193) (lf 123705863938193)) (lf 1044945627757707400) (lf 68726792233005) (lf 3162443))) (node (node (node (lf 40133852274697) (lf 13422362631) (lf 40133852274697) (lf 40133852274697)) (lf 11216124826914795126800) (lf 1098995421161226388) (lf 8523800663)) (node (node (lf 14295408787) (lf 819244) (lf 14295408787) (lf 14295408787)) (lf 68723839311931) (lf 9298167940976811278492) (lf 141304358985951)) (node (node (lf 121508719763613) (lf 16107044931) (lf 121508719763613) (lf 121508719763613)) (lf 11806208975238779568176) (lf 8781695141208057757862) (lf 3195163)) (node (node (lf 56628540137507) (lf 138553901154406) (lf 56628540137507) (lf 56628540137507)) (lf 1679437) (lf 132507192090855) (lf 3490139))) (node (node (node (lf 9961593105864873607174) (lf 2031751) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1466515) (lf 5839069209) (lf 1153058410315284712)) (node (node (lf 118208171548823) (lf 12214632502) (lf 118208171548823) (lf 118208171548823)) (lf 16980091037) (lf 140202699579551) (lf 141304358969585)) (node (node (lf 12819112095) (lf 138551887888456) (lf 12819112095) (lf 12819112095)) (lf 811075) (lf 136905372803273) (lf 3391789)) (node (lf 1400875) (lf 1712335) (lf 111225344864161882050265136) (lf 3408231))) (node (node (node (lf 10805715081) (lf 123155503644696) (lf 10805715081) (lf 10805715081)) (lf 93694038668630720082395158) (lf 9224371956933029675162) (lf 17114833147)) (node (node (lf 84626873552489231146975240) (lf 126456320278586) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 69823216672799) (lf 141302345375905) (lf 9482770506747171700960)) (node (node (lf 35736342732817) (lf 16912449615) (lf 35736342732817) (lf 35736342732817)) (lf 112163609419970) (lf 9224444023324234498218) (lf 3522875)) (node (lf 11068532865973856059404) (lf 132506252353741) (lf 974931) (lf 3539313)))) (node (node (node (node (lf 4630618117) (lf 3473791) (lf 4630618117) (lf 4630618117)) (lf 12819226791) (lf 14698569875) (lf 1859795)) (node (node (lf 1220629) (lf 16644276252) (lf 1220629) (lf 1220629)) (lf 94905178124557991190806554) (lf 123709890928845) (lf 9445872513900345131196)) (node (node (lf 120409073868947) (lf 1597519) (lf 120409073868947) (lf 120409073868947)) (lf 9371810785588751548590) (lf 1603340847951945796) (lf 3162383)) (node (node (lf 123708011454617) (lf 126458870415456) (lf 123708011454617) (lf 123708011454617)) (lf 876635) (lf 138554371817676) (lf 3293515))) (node (node (node (lf 13490135177) (lf 14227767303) (lf 13490135177) (lf 13490135177)) (lf 12953460881) (lf 103367511432038389123694614) (lf 7986667575)) (node (node (lf 14295474325) (lf 16912449580) (lf 14295474325) (lf 14295474325)) (lf 35738221912093) (lf 69825498701911) (lf 141304358756543)) (node (node (lf 8117414157133615939732) (lf 16913031292) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 11806208974138999439392) (lf 1908841) (lf 3440925)) (node (node (lf 15503581351) (lf 139654083887216) (lf 15503581351) (lf 15503581351)) (lf 14027432133) (lf 140203907735727) (lf 3277151))) (node (node (node (lf 1302663) (lf 85772107743256) (lf 1302663) (lf 1302663)) (lf 1548467) (lf 6510157849) (lf 140754200477928)) (node (node (lf 118209782210711) (lf 138550679928886) (lf 118209782210711) (lf 118209782210711)) (lf 35738356244511) (lf 1843297) (lf 141304358904001)) (node (node (lf 14966579355) (lf 14362001487) (lf 14966579355) (lf 14966579355)) (lf 1859779) (lf 1925227) (lf 3178801)) (node (lf 58827831877675) (lf 1712209) (lf 132507192107217) (lf 3342697))) (node (node (node (lf 14027071633) (lf 16644243480) (lf 14027071633) (lf 14027071633)) (lf 93696104730989123407757334) (lf 68725718605909) (lf 17114816747)) (node (node (lf 87971199107220) (lf 139650460008506) (lf 87971199107220) (lf 87971199107220)) (lf 106115691405487) (lf 9445746397716005126304) (lf 3187075)) (node (node (lf 53330676293649) (lf 117661971955796) (lf 53330676293649) (lf 53330676293649)) (lf 98530627489893313900199942) (lf 62129722712109) (lf 3408193)) (node (lf 4228259887) (lf 132505178546321) (lf 1007667) (lf 3473779)))) (node (node (node (node (lf 319495) (lf 10470088732) (lf 319495) (lf 319495)) (lf 1450033) (lf 5704933445) (lf 16980582645)) (node (node (lf 46731190542357) (lf 12482723884) (lf 46731190542357) (lf 46731190542357)) (lf 9224227824150620029098) (lf 123709890863261) (lf 9445872510601273245884)) (node (node (lf 1286173) (lf 14362001475) (lf 1286173) (lf 1286173)) (lf 1581121) (lf 108203214782563847118798886) (lf 3293455)) (node (node (lf 8265006124671624773776) (lf 139653010145376) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 1794253) (lf 69826572574823) (lf 3178833))) (node (node (node (lf 24740957921293) (lf 15033171975) (lf 24740957921293) (lf 24740957921293)) (lf 1080969475564880016) (lf 1108003719927611542) (lf 16712130743)) (node (node (lf 30238650343447) (lf 12214362166) (lf 30238650343447) (lf 30238650343447)) (lf 12953559227) (lf 105784551419033653416149022) (lf 9445881521099733975230)) (node (node (lf 2214846487) (lf 13893173320) (lf 2214846487) (lf 2214846487)) (lf 1153027620231151792) (lf 62129454227529) (lf 3457315)) (node (lf 1450151) (lf 15906480325) (lf 8855513644349823500462) (lf 3490145))) (node (node (node (lf 1695919) (lf 105563317338136) (lf 1695919) (lf 1695919)) (lf 134153036513428) (lf 6107586587) (lf 8389615723)) (node (node (lf 7896026205551422750854) (lf 13087752250) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 69823350956087) (lf 12986944728738600452128) (lf 141304224751809)) (node (node (lf 1318945) (lf 819279) (lf 1318945) (lf 1318945)) (lf 55530236715013) (lf 109412288176133265261609002) (lf 3473719)) (node (lf 12483674283) (lf 62128917192777) (lf 9445818464107210014928) (lf 3285391))) (node (node (node (lf 5570207763) (lf 100066027552796) (lf 5570207763) (lf 5570207763)) (lf 855784546461073558) (lf 68725987057693) (lf 16846119099)) (node (node (lf 1269787) (lf 13893107776) (lf 1269787) (lf 1269787)) (lf 106115691372703) (lf 6913040483) (lf 3260675)) (node (node (lf 123705863954589) (lf 131955623329876) (lf 123705863954589) (lf 123705863954589)) (lf 8486466157489704943750) (lf 62129722662989) (lf 3522881)) (node (lf 7449468971) (lf 8855378520966094717072) (lf 2023669) (lf 3219847)))) (node (node (node (node (lf 1368199) (lf 12482723847) (lf 1368199) (lf 1368199)) (lf 35737416605713) (lf 121510330671253) (lf 2072821)) (node (node (lf 10268876947) (lf 1695788) (lf 10268876947) (lf 10268876947)) (lf 9224227823600260169882) (lf 139103053717661) (lf 14093884496544902398014)) (node (node (lf 85837127663780156267462668) (lf 819267) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 35738356162593) (lf 131407143297191) (lf 3358995)) (node (node (lf 3422904355) (lf 16912449636) (lf 3422904355) (lf 3422904355)) (lf 1794243) (lf 69826438291503) (lf 3277139))) (node (node (node (lf 9887797112474236461060) (lf 15436144742) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 3959840803) (lf 5839167561) (lf 16577781975)) (node (node (lf 87421443301523) (lf 13893025846) (lf 87421443301523) (lf 87421443301523)) (lf 139100906021021) (lf 140202833862871) (lf 141304359002361)) (node (node (lf 6375596059) (lf 13422592072) (lf 6375596059) (lf 6375596059)) (lf 1153027620096835744) (lf 16175145191) (lf 3326247)) (node (lf 1450121) (lf 663631) (lf 62129856946257) (lf 3424613))) (node (node (node (lf 5435957261) (lf 10201194520) (lf 5435957261) (lf 5435957261)) (lf 34638441930775) (lf 14832853147) (lf 8523833435)) (node (node (lf 1677910025) (lf 116560715481146) (lf 1677910025) (lf 1677910025)) (lf 34638576148511) (lf 123710025113761) (lf 141303956250849)) (node (node (lf 53330676293663) (lf 16107044943) (lf 53330676293663) (lf 53330676293663)) (lf 55531042021381) (lf 15906726059) (lf 3277113)) (node (lf 59926672416811) (lf 101553901283135817486237712) (lf 9445818464106941382832) (lf 3408241))) (node (node (node (lf 10134659219) (lf 109961632350236) (lf 10134659219) (lf 10134659219)) (lf 1107989974220062870) (lf 68725718491165) (lf 1711436586065559612)) (node (node (lf 10404368998033204142098) (lf 12885721152) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 105015911309487) (lf 6913024035) (lf 3416479)) (node (node (lf 88521223381137) (lf 123159664394326) (lf 88521223381137) (lf 88521223381137)) (lf 128106595131529) (lf 62129722466349) (lf 3342661)) (node (lf 91277957943850287122169894) (lf 6107603027) (lf 2007219) (lf 3441021))))) (node (node (node (node (node (lf 13020315782) (lf 3383707) (lf 13020315782) (lf 13020315782)) (lf 11745452199) (lf 14295916691) (lf 2056419)) (node (node (lf 14161207443) (lf 10469802012) (lf 14161207443) (lf 14161207443)) (lf 1531963) (lf 139103053766869) (lf 141304224522429)) (node (node (lf 120409073885339) (lf 139650862661696) (lf 120409073885339) (lf 120409073885339)) (lf 140200551833775) (lf 1603340847951945826) (lf 3211529)) (node (node (lf 123708011454621) (lf 138552827412566) (lf 123708011454621) (lf 123708011454621)) (lf 1044949476249747592) (lf 139104396091627) (lf 3195211))) (node (node (node (lf 9740205138888510980100) (lf 13422878792) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 12953460911) (lf 9003002017000365523092) (lf 8523800631)) (node (node (lf 10537345173) (lf 15435874348) (lf 10537345173) (lf 10537345173)) (lf 33539064438813) (lf 9298154428528259072156) (lf 141304358985919)) (node (node (lf 121508719730829) (lf 16107724912) (lf 121508719730829) (lf 121508719730829)) (lf 11806208975238779568160) (lf 9076843046387410583718) (lf 3277083)) (node (node (lf 56628540203047) (lf 139653412798566) (lf 56628540203047) (lf 56628540203047)) (lf 5436448781) (lf 140203907735787) (lf 3277149))) (node (node (node (lf 1187975) (lf 16912539772) (lf 1187975) (lf 1187975)) (lf 12550856883) (lf 6510256201) (lf 1153058410315284712)) (node (node (lf 118209782161559) (lf 126456051843126) (lf 118209782161559) (lf 118209782161559)) (lf 1135012671898730652) (lf 8265145767599913156766) (lf 141304358969569)) (node (node (lf 14966595743) (lf 139651399532616) (lf 14966595743) (lf 14966595743)) (lf 1614019) (lf 16712081641) (lf 3457325)) (node (lf 32438747504683) (lf 1695943) (lf 13577312605488510795824) (lf 3424615))) (node (node (node (lf 11879456905) (lf 10201366552) (lf 11879456905) (lf 11879456905)) (lf 93696104730989123407855654) (lf 1810525) (lf 16980599019)) (node (node (lf 88520954929301) (lf 131953878499386) (lf 88520954929301) (lf 88520954929301)) (lf 96111964126363120197550110) (lf 1153045214564942032) (lf 9482770506746634698944)) (node (node (lf 53330676293661) (lf 16913129596) (lf 53330676293661) (lf 53330676293661)) (lf 116561924366530) (lf 1941613) (lf 3277119)) (node (lf 11068532865974057410572) (lf 132505178579089) (lf 974899) (lf 3359091)))) (node (node (node (node (lf 9592613174099549683717) (lf 3539327) (lf 9592613174099549683717) (lf 9592613174099549683717)) (lf 16040452263) (lf 8043744303020015894674) (lf 1859763)) (node (node (lf 15944596496403) (lf 138548935098396) (lf 15944596496403) (lf 15944596496403)) (lf 105016045559979) (lf 139103322218709) (lf 9445872513900345000124)) (node (node (lf 837756402579759250) (lf 1695939) (lf 837756402579759250) (lf 837756402579759250)) (lf 9371810785588751548574) (lf 1892455) (lf 3211535)) (node (node (lf 123708011454609) (lf 131956428636256) (lf 123708011454609) (lf 123708011454609)) (lf 12175328519692063703106) (lf 1957999) (lf 3342667))) (node (node (node (lf 900803498022609030) (lf 14228185172) (lf 900803498022609030) (lf 900803498022609030)) (lf 16174817457) (lf 1108007568553951430) (lf 17114800375)) (node (node (lf 954848893111279762) (lf 17046683692) (lf 954848893111279762) (lf 954848893111279762)) (lf 68723839311917) (lf 69825498701855) (lf 140204578824383)) (node (node (lf 8117414155484147122316) (lf 17046683715) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 141300197744829) (lf 62129454243941) (lf 3522845)) (node (node (lf 15503646887) (lf 16913465468) (lf 15503646887) (lf 15503646887)) (lf 14832771277) (lf 140203773485287) (lf 3293535))) (node (node (node (lf 1433735) (lf 10200907800) (lf 1433735) (lf 1433735)) (lf 1548437) (lf 6241869907) (lf 140754200461544)) (node (node (lf 6715326495144419672198) (lf 139650191573046) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 69823350956091) (lf 53332690051153) (lf 141304358772929)) (node (node (lf 12819095703) (lf 14362992726) (lf 12819095703) (lf 12819095703)) (lf 1613893) (lf 7315742763) (lf 3359031)) (node (lf 10994736874783114616866) (lf 62127843418185) (lf 141303419347177) (lf 3457387))) (node (node (node (lf 14027202705) (lf 138548666662936) (lf 14027202705) (lf 14027202705)) (lf 93696104730988573316399126) (lf 68725718605853) (lf 17114816731)) (node (node (lf 84122707067016) (lf 13087801408) (lf 84122707067016) (lf 84122707067016)) (lf 106115691405471) (lf 1153045214564843680) (lf 3195139)) (node (node (lf 87046200935750735069642768) (lf 123159530176596) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 127008023060679) (lf 68726792478821) (lf 3440961)) (node (lf 7449485359) (lf 132506252353681) (lf 811091) (lf 3252619)))) (node (node (node (node (lf 581639) (lf 1105964) (lf 581639) (lf 581639)) (lf 35737416622125) (lf 51132995624981) (lf 16712114389)) (node (node (lf 46730922074117) (lf 12885426220) (lf 46730922074117) (lf 46730922074117)) (lf 9224227824150620029082) (lf 139103322218653) (lf 2089087)) (node (node (lf 18143888236557) (lf 14362894422) (lf 18143888236557) (lf 18143888236557)) (lf 35738356260921) (lf 108203214755541699262988326) (lf 3326223)) (node (node (lf 8265006124671624741008) (lf 15435874404) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 1925325) (lf 62129856897071) (lf 3211601))) (node (node (node (lf 24740957888517) (lf 15033491552) (lf 24740957888517) (lf 24740957888517)) (lf 3959873587) (lf 1108007568553853078) (lf 17114783975)) (node (node (lf 47832447000599) (lf 13087719478) (lf 47832447000599) (lf 47832447000599)) (lf 139101174472891) (lf 105785658228184424395685918) (lf 9445881521099197104318)) (node (node (lf 4228128799) (lf 116561655005256) (lf 4228128799) (lf 4228128799)) (lf 1153027620231151776) (lf 1621357445551784008) (lf 3211559)) (node (lf 1368201) (lf 13758931085) (lf 9372026984762365821102) (lf 3514795))) (node (node (node (lf 927837191354318982) (lf 10201096216) (lf 927837191354318982) (lf 927837191354318982)) (lf 1499191) (lf 104576584825608357357961242) (lf 8389615707)) (node (node (lf 1253401) (lf 109963645616186) (lf 1253401) (lf 1253401)) (lf 69823350956079) (lf 123710025212113) (lf 141304224686305)) (node (node (lf 18144022470681) (lf 1695844) (lf 18144022470681) (lf 18144022470681)) (lf 55531042086981) (lf 16040960235) (lf 3522871)) (node (lf 15704899755) (lf 62127843385361) (lf 9445818464107210014896) (lf 3309935))) (node (node (node (lf 1812127763) (lf 102265050841116) (lf 1812127763) (lf 1812127763)) (lf 1107989974220161190) (lf 68725718556749) (lf 2072701)) (node (node (lf 32437673631771) (lf 116561118134336) (lf 32437673631771) (lf 32437673631771)) (lf 140200686117047) (lf 7181475939) (lf 3285391)) (node (node (lf 106113677910169) (lf 16644735060) (lf 106113677910169) (lf 106113677910169)) (lf 1646665) (lf 62129722662957) (lf 3547567)) (node (lf 4228243495) (lf 8855446076609906966672) (lf 2056437) (lf 3375485)))) (node (node (node (node (lf 1630343) (lf 12483354682) (lf 1630343) (lf 1630343)) (lf 62126769446957) (lf 1098999269653364932) (lf 2007253)) (node (node (lf 117108257235091) (lf 14227767340) (lf 117108257235091) (lf 117108257235091)) (lf 1548349) (lf 139103053652125) (lf 14093884496544365527102)) (node (node (lf 85837127663781805736230924) (lf 1597540) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 35738222010417) (lf 135805189808295) (lf 3227927)) (node (node (lf 10699552943005631823907) (lf 17046683748) (lf 10699552943005631823907) (lf 10699552943005631823907)) (lf 1925315) (lf 110620845065368920025317422) (lf 3391829))) (node (node (node (lf 13691388045) (lf 16107044871) (lf 13691388045) (lf 13691388045)) (lf 3959840787) (lf 5839167513) (lf 16577781943)) (node (node (lf 100615582834835) (lf 116560447045686) (lf 100615582834835) (lf 100615582834835)) (lf 12953559197) (lf 123710025162911) (lf 141304359002353)) (node (node (lf 4228112407) (lf 126457259802696) (lf 4228112407) (lf 4228112407)) (lf 565315) (lf 136904835915977) (lf 3195179)) (node (lf 1908913) (lf 647239) (lf 62129856913489) (lf 3457381))) (node (node (node (lf 5436219409) (lf 13892780056) (lf 5436219409) (lf 5436219409)) (lf 34638307680279) (lf 16846151899) (lf 8523833403)) (node (node (lf 2214797333) (lf 117660227125306) (lf 2214797333) (lf 2214797333)) (lf 69823216705591) (lf 141302345490593) (lf 141303956250817)) (node (node (lf 18143888220177) (lf 16107823216) (lf 18143888220177) (lf 18143888220177)) (lf 97926090784102505085681668) (lf 16040943843) (lf 3359035)) (node (lf 59926672416781) (lf 101553901350691461298454544) (lf 9445818463007429755056) (lf 3441009))) (node (node (node (lf 10403094675) (lf 13892812828) (lf 10403094675) (lf 10403094675)) (lf 9076653868811560468630) (lf 105180088500219139439820828) (lf 14020088513050138345532)) (node (node (lf 10404369013426501148690) (lf 126456722931776) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 105015911309471) (lf 7181459491) (lf 3424517)) (node (node (lf 106113677893785) (lf 14362116182) (lf 106113677893785) (lf 106113677893785)) (lf 1044949476249747652) (lf 68726792429645) (lf 3227975)) (node (lf 11879702699) (lf 5704933395) (lf 2056439) (lf 3473789))))))
set_option maxRecDepth 524288 in
private def p2226918 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd4c5954931909624c40034b5b87aa2d625a9c54716a626b25acc67b16af28542e54b55816e18b41344b538ae6267a5a8c581133d2a1633c87bf950a1efa5a7c6e10c912d362b9867a941f212c4988b31141e25ea390c7f10e411c8e4258931141d1c0e3818722965f199459789b08e1f1c3c0224b4b86d62d2627a8512968f0b2419d4b45815a09525a1c53f0c892d0602287950fe61c32598c6651662251c2ff85f7164e26c259fc1af04ed2cf62ff85f70daa191a59dc6d113d92ce63698994966f032c13d4b3585462cca598c665166226c23c4c789071d2cce0b083269663199459786d3088e2652597c5ff165b17dc3244b2b89ea1412594c0c708692c9e2a5864a964b0d4c29a850c8f4f031c13c478b845e177a37bc7a7071e1bdc3c549f782f227da591c0c704f52c8610f857b16392c7e32c82df0c4e2aae555867a963b19641658b1b8cf62c664f18324962f189432984ad08e22c5634e87f9955219f23ddc7bb0ff2141c2f4867a962727541924b1182d6286433d4b09890e2c223d1c8070f452c3e03f845d02212c360c4822d06750ba602282e90ecf1c4c3ea87669617051c0358056961310142134b078806027c060842309b210ca582c4b909cd2c0e2d285010a412c0625c8409085d2bfe061805695fb02ac30f842290f70b54192481590f6205400349fd93fa1d7a57dc22900ad2be60d7852695ef181c3594af58a92177a579c2c10d1d08ae119822b00ad2bc6035820500ad1e161b087850fe61de2376c6ed0f0a0e3a577c0c706de10d2576c595095a1a7a05cc26904ce02e40d381a50de52bae1118ae987b2172a573c3750a860dc2572c6530cf51a860a5810e829b053423084c88d3f1a842f0869e95c7197c1444ae18bce17b434e4adf8b5a08a42ee4add841e08140e14adb8cb20b2c33e8ad993c60ca23d0c7f10f4113960a184e48d2b189c16f82688d231a442fb869485ff040c17f829695af119c2134ad5841a070a569c3fd08da1062568c5950b812b3e3208278959b0abc4274acb8b022a1a564c787071d2b1e11b82cb05152b1615088ea916f22dc0034ac386060c1402b4ac18d822afe25e86390d692af630484329577127430d8ab98806108a37dc6fb0f1d29f61768a7c956f12b434e4a9f82820a5c14d8145153d2ad630e89ae956717d43474ab1860209e2557c1ab05fa09d2556c54b0c9921664098859000d2aae34e8aa994221fda553c2f905f6015a516c4f50a111f0e51687c2954b06ac02b4aa38c2a18bc35e8644954302a4077464f8452070a326c64d0bea193a54fc20900ad2a5600f8a948e571fec3954a9d89ce13c40a38190953718ec184827895330ed41d9868a952f19943454a958c2a2a2432547818faa1e02549c67105392a461b7863d08692a3e3298a8d8b0219ea4f3c9e70a192a2e4ec8516951318c4319837495032a0453044e589ca0652543c1e70e8e19ea542c7e30ffd2a0e19e814506692a061c3838506c60fda524c615149129fe533800694fb0bbc02b4a478c2a291a53ac1ab14ea0bcc53dc60504f929e61018a77828a015a53ac2f304e929ce1e283c7070d29c612780ee8e5f1c0c39747478ffe1f8c3a34a6f844e015a536c7dd14d71fec3dd4a69838a0a6a533c34706920e12532c2b3054e23aa531c405084529861c38385075a0d9a52fc4bd14bb18e421947258fea1c923a2c7fb0e89296e0528a4494b321a452bc6310c95295630e8a5385820952528c245013a09524f3c9e70f751cfe3fa873e949f279c39546fd8f761bf43ee85ca949b13d428549139226001a525c3e9070d2926369864e948f1b543274a45880e022a3dec7f10f79235646a881f000d290e47e818d131529060c680f0947f08bc0e14a3d8c3a187c4bc4a3b815603ba51cc96f12f61b1c4bb4a37845e177251ac0ab084528ce31a8648946320141944a2f8c661922516c8070fb528ae16f869c9453165c2c88a27808a0e3c3878a258fea1e1a511c27704f6053c068490b904e242c0034a21869e109250fc32713aa09a250ec4910845286e24784229433278c19647b58f6e1ed250bc403086928564f087dc942728443ed4a01848a029412a4805940220123e3c7f10f8d1d5e38187569423201c4024a0f814a001a506c7c70fe2202a505c24104f128263358612940f052404180ce940b100c2194a0390161d4e3f887529403201c3b549ff880610ba4f7c9ef12851f9e2f9867d0fce27f640387f693f7027c203842293f311ec33e49f78316015a4fac7e70be527ce02280270e1a1fcc3824717808a1bec38b49f1851219ec0ee832493df18bc4f6c61913a527ae30c864893cb05ac4f249e993c60c9a4f3c7fb0ed92796193867d13c71db44f0c7fb0ff1277e30b864893bb0fbc27649db881a184a4ecc7b913af201c3e149d58ed61d3e403874e93a7151c32349d1823e046401b80f901ee1bce00080450dde1fd438746f180021bcc37849cf8fc61efa4e6c62f0c8d1dd63818774939702c4134479f8ff61e7a4e4c04900960c2a4e3c4f50a0d2716000838f0de21fbc3c449c3891e1a2a4e0c2c10d1926fe32c867a830b0fbc11885dc82eb06140ba8056937b14f40d781c293771864325439f873e001a4dcc1a70b2e14524dac8cb050226d443649b791d222ac4d482a10596087c19249b58c0a17d412a809d000d) (ReplayFast.packedGroup 6 0x1484544c60d085d2a06508869a936b001446a492d800a2052495c0050f61249e36a86d311f51bce0e386f29247087c2e5491f922e21cc1508876923718c43198980922f0a8c1568894922714e4322490f8c4e099a486c6370b5e1482477c1490106035245bc5f70c12108a44cc91912a220d4379482f87de1b2c278482b843615ac51348298bee0a5a411c67508c9205e21884330c7a0dca403c24706022a4a3fdc3b9076a109a3f6c6750fda0a5a3fac67105291fce27b87868fe313e43c347ef84962912292c5250c0214a23f6c10d07391fae00287d28fd3013454f47e3908a26d23f0c3c71529001e42080068f9320dc3e447b7908e1eda3d8c8450f611f5640d88b68f5f20843d747d3905e244a3d2c8330f491e7641e879c8f3720e43cd4793902e1e4a34ac3c70d290e8e41583a28ed320a43b44349803e0d223e7c3c7151106ce00e81b286eb0f1c1ba4371878e0dc21b9c3c706e51e464158790802f0efc1a080168747208c1d14005800a0e8a003c927000d1f2648d80068f6f24b400347b19256001a3d7c8ef000d1e9648b80068f3b248c003479b923e001a3c9c899000d1e4648780068ed32434003439d873a001a1a4c349000d0d2e1a5800687270e4c0034347868e001a1a6c34d000d1be63b486f88e7b1da439e47298ed21ca2384c7690e110e3e3d8838e808b1ec4022478d8f621eba000c7d500011dfe3ea87d286871fbc1a1475b8fde1d6a39cc7ef0e711c7e3f7871e8eef1fbc3bf47618fea2b22377c7f50ddd1c063f987008e931ddc3a4471d8fe21c72007c7f1001d1c6e3fd871a8e971fec3b044578f6e115a38ac7b70e291c363db870c8deb1edc37a45558fc615520fec7e303f91c463f187108e6b1f8c3f047338fc61f220cfc807033d01ee403807a8be71fb42f9471d8fd617ca38dc7e90be515563e7855488af1e9422b43438f360d0a38cc79d06850eae3c883aa8e2b1e4c1d5438f8f1a0e3a0fec74b03f9067e399819e8e231cd40cf407b8e3a01ea030c71900c11c3638d8060808b1c5402247018e1a011237fc7110089003e37f800e8deb1c0400740018dea000237cc6f9000102e631480b893a30a9c4e84a6794ce2a025aecb9517352c860098b5c95b70a9456d474387861d0a573c2af16412a7e0298a9e94c3299c53049b5925626d24f9c01113e52a561a48a94937318ac4dc417182e22eaa557c54917151a561a48ae68b47091c55744e580da13922d0c2370d2910061e185a0835300540d44343868610021eec3bd07b90d8619f83608b3f0f0c2cf44b58786168a1b6c3c109690d7e19f835e804f00440134017802e0db21edc3bd07b50f7e1de83de896f0f0425b40bb802602ea5eac6190c8d2f4e30b864a9437186c50d4b8d8a7a2e32389c3010e252f4636e8b5e95e30f2c5784b0b87922c2a584c61b16112a261a48a88971f185c5174a018c3e28021fac3c507e90fce1e283f287ef0f141fb43f1878a0fc2068c01b01a1035600d80d4819f006c06740d38036034a0d9c207036516d61e585b4961f00740d944c987921322207c34b081d0d961a383648b6f0f2c2db4503869a140a265c3c90995131e1e484c686eb0d241ba437186920dc22dcc3cb0b710dce1a483728417082c5c74a0f8cca283a017c019005d04860908b0e829b0f240a64a078036281a5e7c595179b13d428a4bcb897a13aa5e4c63d06de148222ec45d00891c4e31d86710d750b9e38982e6978f0e0c49a4bc5835a084a512c4b5071e28943d446ef8dde00023b2c7770ec91d7e403875e94f301ac53c4bc38c0e148a5e0c0cb04f12efe25e89f587d2139a3c3c80713e90c3e3398294861b0c3c028830c8e870e3c2cf87870fea1f4237dc1cf071e1bec3a14bbd8d322eee254842e97731904066827884ff006c00e884b0c7609fa5dbc4bd0d752ed60638430976700b40794bb1896612c45134731808a1c343f98730975f012c0248312886f0f241e284ee886310c4301843695ef194c33e47858c7a0dbc21b47678f0a0e3a389c767008911763ea8712853316a457b8b8085270a64305829288b7116c22e8296974b238447684ad11bd2e6e5cd8ba486cf0d1c1b344a7822a129a55ec639097a2af435a4bad86de10ba5d5c09b017a03b25d4c0c108652e9e0e68288954b09e413b80c315492e962ee85df0772155c1d14ba38b1e1a6a5d0c02d01e12e7e1d983af06fd2e7617a82f300ad2e6e1a3834906fd29be1168a6e86130c1c18480569733031c07846b9805201c235bc6b90bfe1ada5cbc5f50d612e561e583c50bb92e4e2c0857b13312e461ea85ca971f15840eb4b8d8bea17e40d685ab0a452e2e1188b898056070a57cc5f50bf22be25c3c6530d391dee3f7877a970b00b40e14b838a9600b41c44b818c6e16a42904b7f886a10dc20484c896fb269c31588ce96f7262431688ce805f0194074802e96f3275c3fb4b778c9a1b9c30a864a96eb151c368864c96e7224415688ae8f1f1e3c1c74a0b8c6a282a4eacb5513aa0c9a5b8c54b13752dbe2ab85dc96db192c32485450dcd1eee3fd87ba96d702b42114b69893a108a53bc27b04f2083453b4b67836e09d2214c2a5137d108621085fb08512d962ff827696c71efc28343858a9600b41c24b6185020b2c11b832313aa2d525afc5450c992d7605a80b30de52c761528b1c9657)) (q (ReplayFast.packedGroup 6 0x239c3638bbd11d9028e31a8cf511ce172447580a30d8e23b430c8c4f15ca1fdc5088bbc99eb1b744708449089a237446b8cf38c2e15143254bbd8b9223ac329881f0a96150446b837311ca112c22286230b2a23745de88de99af12a44ff40a388ce172447588e10886112423a88df11ba21dc20186170846028c46a4cc791c218d42e488db103e031c13c870b0bfa192c66388e506e6151466b86e699e318646274cef89ea33b6120861904aa0a7c2838ceb8f7e1a02674cae505aa27a2673c38119cb0d3c2824cd78a96143c67288df11ae207c46d8ce714661b8466b4ce78c6a17f413c827b173a06240ddc1bb01e1339631a88db103e33942fe85fb04f210d45ce837306f606240784ce58c6a236c40f8a33169e1b24666870a99c70abc1924ce1886a10bc0a8807d019d337e1d983668e1710c421a8b7f0c22054c5dc403d8e021c2c01e4cdd8a82192a66dc0f119b303cc03e80d499af11044704ccf8806107a659c59517be1a7c32d8bda99630d442824ca3814e095251ac809145b29ac28445c9994632c446885c90da21af451688e116ee32cc66b8ccf0a96235c226844710a623742e486bd194618542018a171906031426484871469335e2e486bd194632c4368854116ed3356280861299a709241a44cd1890e108a667c81f199b152c1b94ccb8cba1a62632c44d088e214c63288dc9993239429683690a2613d44714cc78a7e235c226844710a623740638c650a3209f2662c24911a932ce4708aed9966237a516c8ed11ce238440f86350c6218cc3e788b111ca237c16a8aed101229ac22188530882235c1c2834f11c614bc5164cb58c6632d2102c5df0baa08142dc45c98b922dd44734cc38a962f522e4ccb111a21724660c21f1129172665188e11962234430a8aad11ae0f5465e88e50a6632fc31786350c6623b445888df0b2a0b542e48a1315d932fe30a8648997b18c42a08646997715dc2e14cb982d6059c4298c6b98d621da65bc669090e1a3a3e1c7c30a2532d646f844311c132c665888df148e328c4708cb38a96110446b4cb18daa18545174caf91c6151c4738577112932b6470854b089a235a655c22d067932a6333868c994729243698615145e237c6518ca111b9329e2a088e49947328c3698615091e1924301841f076a152c1b24ca38da6185465188dd091e1a2c652c5ff0c91328e30a86d3145e237c5248ca18a9610f446b4c9f8a96235a62ac6d318a92ef62018bbc993b123c369868e9937101c46a4c99964e152c302864d0d0e095264bc6bd0c91325621183b306c9324e54c8364992322c432c88cc991f1c743fe415d85a605741934c5b854a316a646c3291917172c644c7350ee1321e10f857b0652278c33d4c8591a20aa444b4c838c6627fa107c20d041e1aca63cc6c718f132062fd842e98ff081c0eb4c7d8496041414b4afb84622bea63dc63318f312f421785fb145d31de5f7850498eb0ab44564c73848209da638c0170eee1e22637c143019d31b61f4838898d702a42114c6986ca107a042c08501a92bfe2f6869a83632e7413b827903622bfa633c24104f5319632080c7142d318e11c823b0ddd286650c868098c30afc43b4c5f8d32284c2e04c5d95ca28542e14c5b855e2252610c8d51842091412a49cf939e1ffc33d4c598c4a12b434c4c578cf628542e04c558c6619125fdc61917f5153e144828b0a9e03f4394c7290f1d2d3e31a8b4e98a72d3c4c64c5190e62d0c3c94c4f8c6a192a626c0cb08162a42514c2450f61055e07b815702310f662e585c307b20f445144c4b86de14842938bed041e0e842db4be985be08dc5f48a0316a9273636489cc93cb1ef428642dd88e2279216dc2dd05b61bfa624c88901421e72099c2cd02660c9a3e8c7d10b3d311e05087d2826704cc145474383de1d0a616c237016a30b2622c5a70cda1ac2621c1a104ed31061228858987f0b7c34d4c3d909224bc5134c3b907e249451346f78b261a6a23fc6f708fd30e615f8872986f221405087c8986b0ef41e185c0986710243094af38c3a2bca2c8c5910a2530c60b486fe985f056c1934c2d85ba09a2615c63b04820bdc13b4c2992ce00143db4c278b1e2f22612c16b064d1fae4a587ea98470f942764c218142235260fc2a302ce0c9a60ec0a110b1306e16082c510f1306612082548fe30ef41e185c88ef30d2c1a686128ddb1e3c37686f90ef208f43f88360982f0b245ef4137826e04e434e42e38cbe12bc1714c158cbe0b842cc869a98271c744054c11859e2f9a607c255181b02843db4c0b8a7e192a604c5950c461a62171c2e30d39301e4b186910d1e161c2c48669125530162798506980718944c24c019426170a59ac2cf16692ffe162868e97fb11244c64bfb8c6a191a5d5c8f517552fe63178635119d2fb65f6843497ef0b5c16c86fe97eb197c1678ab697e7155c2da4bf182d605844424bef94da170a5f6c0cd099210ba5f5c0a10f5d2fa632f8ab697cf197c5ef4be5840a16d25f1c65f059e0c945f0c80517bd2ade3128ab697bf188c2ca869a97bb13d428b4bdb895612bc51344fd839213f40cf4bd98bde067a03dc3ff016601ea5ebc6d50d7a241a5d5c0050f5d2e6e05087b0964b15dc5924b958aa601143eb859e97171f245a1c24501420952564c53f12712a7e3188b42952b00143c94a9386de) (ReplayFast.packedGroup 6 0x15cc63b4ba58122025c3774b15897a10c24e3cbdf0b2a3002356c853138e235c2e488eb0a962ab45d288e10d5a26ec310862f0c6218cc47688e511be194c58a8d1f0dbe19e447387f70b2a284462c4b1591be23b447080a31162172447588d10dce316c16a8b15162e2372625c633164d1ab65d288e1138e235c2a588530b9223ac23888dd0c2e1ab4301864a974b271c46b8aad0d8e23b405188b10dc2234416a85c911d6316c3298bd111ce152c62549c790a61724475881f06ee271c5d288e1198e14b42a08547195e23944738d0706e6237c3198c7911da194c68e86190c923484370867b18ba23443fb831b1a1b28445ef4d07974a238466388e30a8e239c2a088e50a5a17244758ca711da34845a54cc7814622c42e488eb0c9a1b1c37086dd11da2344473865318b60b54625c6190c9618c46254ba5974a2394662c5410c6226ea660c6330c952ef631786c50c8d2e964718bbd198a330258ac4cd014622c42e488eb0c2e192c32686030c5e1b7c35688ed174a234432982d518b62c52662c63313752ef62a38caf11ce2ef4660c44111bd2ef61ea85c911d614c43198bbd18b6234430c86491a1a1b2468788ec977b0f542e488eb0a620ddc40f850f06e6111c46e861719063434254868116ae343c40088ed0f6a342c26a832111a1271e4298d19177a18bc30c8ca711c232e447389c71a0e234265cc62f0d8a27b2653c619193718bc577c6c70c91271e2e488eb138e316c5de80a31162207446988d902ba329c64d832d04462bbc657867b0d02195c2398cfe9937028c45883d50b9223ac62d881d11a6236418e8aef0a5a32bc0b64aef8c3218bc64d8646938f18645de862f0ffa1ef432486c511ce2bbc325852d0a8223944e388e2994f33041924bbd814622c42e488eb11da194c31386191a422ef457287f7194e284466288d0977b23b469086190b9223ac32980a31162347c46882d5064e331c657864b0c0618cc46f8bbd11ce1b744708ab70ff21724475846708e232e446e4cc78b92331c4754d218b9223ac62d88d1194e347c6904d238a8e1b7c3264d218b9223ac3298d210cf1329e3fb87ff13ae1cd46534d218b9223ac62d88d1014622c4313865308ce348447086e1031a13c432684eb079a14b42a38d1d0952317c4734d2188ce1724475861918b6234414f80a308e211d468688dd10ee02ac68a817f11de04b268fc5c911d6347c663c64d0a8e331a68fc5c911d61b7c6634d1990a61dac3b6877113ae28444f087350c3234644688d0911da329e30c8d210c92192c68f8ca69a4318c431988e511be0dac68f864d0a8e238c5a488e69a3f1b7c37088e711c20f542998aef15a1346e2e488eb11da194c5c3869b1a3a193432586e10c662e9268cc6191a32028c45885c911d6346c4768653198b0b545c3869b1a3a193432586310c6623945d28595198934762a0854711ca16544734d1b8b9223ac30c8c5b0c5e192464dc6190b9223ac36386c511c2239c577868108e2237464d86ac9a33028c45886210c56239468bc541137534560bf80a901d9344e30184249a23195c33e416d8b962d5c5ac87e508d211cc32a877502d9244e31889129a1f194c33c8a1515a105b6192832d02ba0b440b68a269a1b11c446e84030d59342e31786c913bd34263178d078d9219222f4c5e90a09341623a8b568147028c681c63513d5274e31a89d296af2d5c3404cc99422275c47286230b9223ac32985950d3233245dd4b798a5a1724475854116f1340631a8b2699fb15ac67e4cff843620ac5138cfd8caa19ea67dc6c911da2e9432985950d3133e62cc8593144d33de5088b8699eb0f542998ad0998f2e4c44a4cc58dba239a294c5410a511aae35582110621327e3b689e10d0131ae5de8ae498cb15cc29a8b58989723944718bdf0ae62aa45724bcf95ca1efc5954b7991ca238c5a5c57315da2de45724aef8b922ef447546ad88ce11d463540a38c6a207c05188530d5a239c36e88e115de2d2c325854511ae0dcc2208c6511bd2d2e35688e70dba23843628c4b062a028c42986350bfa17ec30b88dd0876237c0638cc7086609ec106815306212bbe31a85390c9617ec30b88dd0876111c46f8aef11ad1ab630c86ac969314bc311859516912c1e2978bce8d5b1ab447086c718960c5405188530c6a192c2a588d7160e237421e88df018e2d2c21a84310c2212fc13c827b041a0c425a5c81f0a820dca583c6ad11c218d405188531696237c58388d49697312c35688e10c6a192c2a588d70b9223ac36388ed177a238c2e488eb18b62b943fb89d70a5a329c576c6250b2a2d2a356c5bb0b92312c18a80a310a618d426686e719ea192c64f88dd15da031c2018a5d0d5a331413c4c9f888e327a67ac0a310a618d42fe85fb0c2e237421d88df018e09e43568a5c9897172447588d10dbe239c67a8bbd189533d637088e10d92028c429863511ae111c22088dd11be185c20180c7198e10cc17a8c6989920e5422c8c689897172447588d10d9223b432986e111c21b7c47380a310a618d42a5864b0bf217ec30b88dd08e210ec33c88df0fee331c6258a1105922f7c47240a38c6a172447580a318b6234437088e10892113446e88d7195b185c59340a38c6a33d447385c911d6028c5dec57311c5028e31a89bb195a172447580a30d021fdc508863519ea))) (q (q (ReplayFast.packedGroup 6 0xc7c1408d1b17a21b4458b88cc9acb1b444664d63924e264a68dc2811a3535864838281119d357610481d69aab09141598255014221e258bc62f06360a0468888bf11862c5c4674beb8c320ae41218bea9aa7006400e81c297d72fac12a4d51930e10fc4bc4d1d9aa221c468e8cb910d534766a888710c5e152c68e88550d922f526a8c54b155a354c43786531aaa218465686310c6621a44318d5d101235844328d210dba35426b0cab718b20c6c2ca88550dbe21aa6aecd5510c232b43188869155a354c4378a6b13c2357442a86df10d6219c6afc5731aad357618f8d5b90ce2a3c4274d55955a354c4378d5510d62f4436f886510aa0c6c18f8b170c3235666888b269aab213c5568d4f10a2354c4378d1d10aa1b8443284710ca615ec33c87f7142235526abc4f50a5e141a6aac6270d2e152c30c8b270c6218cc4348d3904b62f7a6a9c6d50da2354642a8d1d10d5353e31a8b70960f188c5834d4d8d921b7c4d64d4b91f61b7c4c74d4991ee1b7c4ba4d4787960f243584d4593c22a3a6a1cd4311f2240422186dd11f5350e69086df131e110c4c14d419312241c2218d21132934fe318891b0886263269ec23705be09ba69dc64d148e249c22188f89a73193442a887110c621a44338d210dbe291c432886b10de16543298c59141a34de27a852f0a2934d668f8d2111ee215421f88f89a3f347c696cd2b12de110c4b64d2b889234a621f897c9a3f2184432843b10c5347610f884e9a37224c10f88c89a2318d431988c10502218a07ec45d0e4e289c07e8661051533ee15d82c111d20b3c4814b3782920342268c7ff0e6a1fdc508852f0b2a2b4426886989503194c311859515ca31743fb831b150124b61248b3690ff21fc4964a7b8c62150457c864a84eb29ec13a4bff8c3a2ffa666c28110f533264b185890b0e24aa619c66f0c7230ca65ac2a7051532be1d1800506960d245e687a4881b103403f84648adf19542b7867a84fb17bc2824227845a089c5ce8057018609f25b1cb63151d32862378d1098d717b433d41b18c7e06c2610c0c301e12f3e079814301dd270e30d89c2979b12f431c842e96f316942808bc896d7169428085228bd317a433d48e7897a1b2c358474d8b5218dc35881530d651ab62a485dc8b9315245ae416d80560e0a051c0a311621ab40b6828111a21d342e48d0911d91d365b588948b93028c458816d0e9a096c31385c90f8a239c29685411a3a23945e688e291cf172440480a311621ab40b686190502234432686df11ce192c318863319f623923a6c0a31162189c34b86ad02da186414088d10b92202468d45c98b9223ac32989e10e9a19ea5b5c29f0b9223ac15988770c323082415c21503851d362e48d2711d511ce318854117a911a630b8ab8844b0b4416987170e021d34415846908e633fc3c7822511a719542b8867a90571c043a6867d0d02195432b882b144e1614112481f82d60cb20b6c5c911d62de44688c5b02da234c46f881f179e237240fc8d311be05b440f861711b234ac47648d98d8e31ec40e85411999234e0b685c911d62de44688c5b16d61ab405188b1087e111446e88d70c2e152c40e88ed05aa2f4419288e70eda2784635481d8c5e1b1c322416d8b9223ac5bc88d111c21ab40b58c5b16d6028c458881d11a62364650852d0a8e32bc4738a1909a605b2650c6ad11c2112446e8617196a192a5bcc81f16f223b431786c91a6a34842a0854b06e631ec46f8ca113be23725bccd1f0b9223ac3298d2d053e19ec3fb8d2911c234dc4738b7911be18cc68c85fb1a4215046644b799a5223843708d2d053e2de43264d378dc234ce2a3864c9a5f18cc4f64d2d9a5a1b8469a4d2d9a6e34b440f88db1a6623b45b58337059234bc3264d379a5a207c46d822d044e015c0bd8d359a522382699c22d044e08bc31786c9154e0cdc58586b50d6e17dc3368cbd0b6934c629789c69a5f028c45886270b9223ac329852d0a8e32bc68e8c0111cd34b635688db103e34a447086e11a420cd419e854b031e235c553844b088a23b446e8d2b11bd34a635680d70146207c26684490886237469488de9a4f22542c088e2979f18cc30c8b2711ae17244758a2f0c961b1c2968541195e238c4768bcf11c9326e3df8ae496d71ab45b58c9b11be18cc30c8b270896235a64dcb6b087e1ab25b5c8dd0c2e349c4708c9b11ba185c4708215014622c42e488eb11da189c69588df16d60a7c62d88d10dc2348465e83350a5a151c2a588e50592239c47188d71a3628345764b6b91ba238469588df0c2e2de4690864b11a2180c5b54b798a8e152c4738b7911ad2dae05188b111ba238431385c911d6194c16a8b6b14221a6c68e864d0dba225410f88e696d7185c35685c911d61dac3fb83270cfa05842338b6b10ed34ae30b85c911d618cc2018b8f1a32192c36e88d10a8232bc4738c5b19921fdc5724d298c2e18cc5c78b270c961b242a08373198d349e26686170d5a32d459388d7089a1ab25dec547177934964028c24905715e44154d218dc21932067c151019d302e3188c0a9a331b845174d098c32342267dc0a3116218ac2e488eb0dc233ea683c4bd085e10c4304840b019e053c35a4cc78806185c3198c83142e33840a8842308b21322501c69b140609b250ec0ad14393006600869a98f32024535850498ef) (ReplayFast.packedGroup 6 0x372e065879c9b9306bc31a85231b8f17e43254a59998e29626adc80913c2356a663c54719e129662a3861914b2219c409825b0a1e0dcc3538d2310aa34cc368886f159a1b74432885b0a6211044318cc710c235f42c0884e9aff0a7c1568d7e86a30d441aa89c49b8b23d442f82811179370e13d814f04ed370647e8281118936fe32986989b7b175c2ee83b100da0fca632c29f057231926ddc8ff0502231a6dcc6591b1936de32c8db5855236326d9c8f9050223026d8c8c3050223ea6d7c8bf050223da6d6c1b904ed36ae05287b6991b05ac1ea8c8c9b5328043db46a78c321a9a6d3c48508c91a9e3538da48f871f0c2e04da58c5e19226cec7bd1abd35f62388ceb16551a9e31786bd0d921b1436386a710de2154435886510ce096c42d8535159a1864409864b0a8221a41b984f50ae60f54409844710c234ec056884d08ea059c34084411002218c3da89ff0952135269dcbeb192b101c1a54c659a7619ea5f5c42508460d3c2338ceb0a092d6e64a84248d4f210412d86a717d52d6600d801d04f51a9e35382410a82190c36386c90d7a18bc34b81b904f609dc00d82c906023194051807d04aa0a7c5ad865916b11a9e12085410a5a1b1c362862f0d2e35f44c78999134213d40dc827b000e22a403e80cb0b021a9c676847112e92fae42085410d8e1b1436486bd0d2e2fac6a6828111912fae6cd825b191618646ce88fb0f5e23fc47e889717d6355614f8d549b3b0a0468d88c3118a231c1ea85730a6a1bf46af4d9b919a0a044824beb9abe1ef43fe85731b1a1a0432c847501462fac43c4c8b91e20a0445c4b5b9aee24144a28993134a26746ba816b06520f54299857719152d665ac893d1b1a24fa5accb5b131622944cb8d6b07aa15ec2998b5896b715cc6c68535131a35b45ad4c658f5e1de448587c90f6e1e6c3c9865107aa087c1578c649b2b06ac183827695af029400348418c5e26ea353c6c51282268429884f50d2e35f412088410c3218bc5118277014a101c35386130a0622a41cb858106ca2b5c6764d8d8ae6273c6af4d598abe184a6a1c6c70c9934e60d7827a9a6b15ec5724b3781062cda355c14f0d5534c631185950ae614bc69885c305921f6c13b89d7034234da50aca150cf12c5e31182d70b3a1a6a54dc0c91535096e30c8c4b1a6a218c58b854b1b2a21c412d886f1492219469c8d4110b2029468f4d39858221541628d8d02ce213212dcd351b2a21c46a18619162e152c12d88651a42313c593885510a218c416a886910ce34c632985731a61096e69a8d9510e2194c33b86191896218c3128d430b762c5c2a584cd08762184656864d189e18c4373885110d20c5443385950a5e34e42b9825b1801350630c8c419882095269dc65901451d1e3a381e09a6b34ec6ac86191896152c69a86191896152c656862f1a8134fe50089309a7734ec6ac8d431b3634fc6ce4d678a96348269fc6191896152c69f8cad1a6934fe30c86050c6234fc12a8d671b4a2804056881505661e4a6d2c89f188e368e15988809acf359c05289731b43326c4b84d678f36326c3ce4d3f8c32312c2a5829f0c9a34846b38d3f1936367e221897e9b3b18642a588f70c9618c447f87af11fa280414f8c9a9ac72d0c3d24d3b9ab2358c2a58619189634ea6cbcd970b15358e30c8c4b0a96261c482864d1a42358a6a8c4111aa1366e2a58d590c32312c2088d349b2f0e842514d599a860a046ac8b710c0618d43188bf9117e365c4634d998ae631726cbc81b0c3235a43ea88c5014a280464c829f193623326acc619087e35626cac6190c5e2c9a6c9c5771339364615c82549b1f355c4c54be1931a2f841944d8d853e0aec0518bf5059e28c26c5c79b0142221a6c4c66b04860aec14b4d8790ea0b146bfc8751acb2d0c3ea4d438a96350c3264c13846e304a6a1c6191896152c6b28d7f0dbe350c42a4d818ffa1ef42854d7f9aca21ac2a586191896350a6b2c619189635946bf89ad0c5e1b1c6568d1e9aff35946bf8bd1197221c422189949acb36046b2886b0da221ba6b2cd810c32152c1408c4f1aca2322607c2b9181d36164c986d1131d36066bf86190a9636046c28d870502362462788c29b13186436e8c4f1191361e4358bd110c9361622186530c32152c627885105aa2adc40489e1109e360e1578a8e9b03219c30c854b0502313c4624d7f8c32312c6ac8d10962f152c6788b169afb35f43688cb9136535f64d586bd135935ee1da83669af323e410f88a09aef35d410f8bd7120935d645686bd115d35ce47b821f113d35c615f8c189adb23fc10f88a69ad723f410f88a4993715cc64d8d5e9a9b353448386c51201347636e86e11201344647c86df13052c5e68e8b171ad60a0468d88bf17a232b446184431a2135ae58b8aad0a9608546a98d1d1ad635bc6b687af0daa1eda6b7c8f70daa25e26b6c54b0c32192c31986031ad2029464c8987120a1b846b1c4431ac535ae30c8d6b0dba1b843d788fd112e192c47b8901080e28042c086311ad20a7c47f84670d021efe3df8d5e9ad7186432586030c4218bc3198d67088625b448d897f114223e44c48d690b021b7c32984671306134433c4d698846107c05283469acf18c4317896f11461f244c58d4b132a26345008d5f053e1ef43fe8a8e962f18645568d1d0a96104432586331a6a)) (q (ReplayFast.packedGroup 6 0xae443f847502ce2b64340471392ae257c3898cdd12c5317610f857b18b91bb637689569c7b111c49a47139b1a256a376c95f0e2615cc33d87fd0f7a38f44ad863f0dd938f64af87131b191bb61e383cb035e1bb471dc52b0a5a301271cc5790d0126d62bc847d0d011fc61cd8399072226d41e483cb0fe20bc435d4e378af619ea6ddc2771b7609d2518c61d014e30622f4ca3117cd179e4af857307320e6c1c88e1b12d63884363832512a61db453589e10d0217a4233847508e20d3c43f85e71295328e1628ca2833f13e40cf4e1f92d61c8c6a34c81878e0f243198c811a31257e4af896307960f1470f8e3711ea1b7c2a385d49a8f015402983c907961adc6a38671061538de4b1895f0a8e258c4af83cb078a387c2ea86c512d61b744a986d112ce255c30c889d1b061fdc5088e371982253a71bc65308762adc4a582d517a618d445e4b458c3e2d12710c3c907220f2c7104e35817e09ea3d3c6410f4d38ce15d825495132a242954e318b02360c717c7fd0f7a1fb2716c2af1139243e11b890e9ae302b430f8d709c5717d43464e2993c219ea683c6391a0d389e24784e6886f063421b4e2594d62caa545c4f506d62a2c5954a8588e22a145954bc7869e2f1a389c39907360f241c883cb0cb2194c4da871312d529ce0168a729c4708745134e1f87360e4470f858c9c430b2416587f10d75387e4af8b7512c538760b08b609c3721ec4f18ae48f2302743c846fd8a6a0f5437e4e199bc6262a70bc72307960f244b586bd0d6138566e182fd00ad384e157847114312fbe1578ce313c62a3a2f3c0ad084109b65f78d5684cb09b42f382649777275c5088b4918120da45dd4e118c6a2c8a707c99b135215cc4d744e9892213a2706c653156d382e47d844111e138264c1857312fd381e2b9850c9c0b1a341dc868e9c0722ac36388ae9c03178433d4dff90921b1c41a4dfd920e1b1c47d4dfb919e1b1c4614df99362264436589a89bef267c3628998921f0b7c4874df5848609526b2cd650c32232a3fac2f10fe92fbe2ca8bee9be7125c598868e9be317741d885d69bdf08bc1994de98b0e1a42176c67303a70bb40e98294861f15741874ddd9bba0a5a6f3c5870d192ea62058ba89b93267c16a88c499ef309467b876a969f029c6c847318c2e2d3a0b7c73102dd36562018ce116b5191639186449afb186c243868a9a2f00a407544d18c461342643c2af190d31c61a08c70998f17e466340918a82372203dc09100f50436001810c99ff18fc68b47f18ce219b433789b48ddb0f1c1e58524867f0cfc3764319844633fa112c31904490f663f883d886a30cfc1a84d698a6235f267cc3c319f12ec61e08bb097b70f045ed4a6794e6299a638c3c118e1331e3068cc69aab187c6b44c53855e355248dc91b18a530f64b48c3c9877257461d4bed8c822fb253bcb5914ed0a3611e828c95db14bc57642998c6e0a6263dc6c718f513f611e84fc80f708ec03d410d8cea0432595c531165534f63138d3c9a9718ec6ca492781ae249a473c63911cd2ca63208b288a5318c42944a538c2a294a3f4c0490fd124b6320892c9a7f34746a54b798a762de2623c0ad188d30760538c1c921b14044864a95913a2a524dac8db136924ae4b1892a8d2b007c34a47cf803e1f3a1bac01f06e90dce00f837291d3028c474428d8cb2072414642098bfe180410482110ac916461fe83ff0df21e0c3c780170b211c8e69f862f0e4625ec3198de1887e262269fc62f0e4625ec31989891bc2152c69f4de19bc218bc438872310961f3c64c4de18c5e18cc4c4872312f634fe21e894699d7152c64cc02d14c12fe63dc850881ab2f3c06a4b51829e034a391c723015a18bc4cf87230c0617d4211849d1366119c6f0829f115e160467544e5805a03cc1c384e501dd1c8e69f862f1122379c6f489950c6626245fc872313660b0415d88af120e23b40b38b75135a087c5b088710156180c2fa842319322d6a391c62f115e2d4431788911bd226546f3872308ea267c675c62f0c62269c30185f5144213d4675850a9bdb151c36e864c9bd7012401480d501e137a66f3862f0c62269c4cf84f51262212c30185f51ad202942478b5b13662f4445789ad0aee14bc69d4de7853e34fe3178d3e9bcb25ac00289309bc724f4220897e9bc318646efcb43126135764bb840313091fb627a85310a0d0436086824b07421fb46ae829a9bbb0a6c17681d69bb709243d84dc185d6091c13b4dbb8c822cda638c4ad095631c26d9c57b13391f1e3e3880b17cd288e5ac8a2286e3007c1b84d1b973a2ee402b42fd848e06ac17e8276998f108c03e834c991709dc308842e946b13d451a492784b6322c30c8927145e11146d9492794b21a9c12d8d1b124e331a6b0c80914d6357a663cdc10d4e35846cd8a59198e1ebc30c88970ca635546c68a571b7535fe5548be6924f096c3538a591a36096c645844d124d346e6458281198e18646b087d51b82346c44985350aee35fc6ed8db10da6366c64d88c714af150452b4ddb998e35842668c8d0dce0b3c0518447057628046d74cc791920a044804a5984b6348c69986dd14b2331c645844d1b6103f60e380fc9a8b35144044dd98c662f4a5eec53117b933be2988cee9baf140c3094dd5926e374e226896e9ba311344a24dcf889226526e6c14b0621) (ReplayFast.packedGroup 6 0x3bc00d834b068e109274bce911d2e190474c4e979d223a5c74cc7c91d0a3a4a74bc3491d193a560ca80f09d271e94748c09d017e03ba5c6c6351d122e3210dc21b144d2da60548b68878b1524748431180360074026804f16fe0f141884e678c92399c3254e9187da0e1a747c6351d1b031c3854e8b9142110444d4e89848218fc06389630e163a1e04e83489d0b10ec4bb4463848239cc4b1440f88c6103a4b1c641018e03bc076806512c53a0e38e876299a718446698b289d03151c4c58aed131d17ce57687330be538fe0a28e3f062139fe1cf8c7e9cfb1a6c58b859b17b539ee1a682110d2939e604e87789cef05640b286fe9ceb02fc3d84e338c3a38ca739c09d0f6139c6335868c9cdf0abc4554805983e20145fa4e6d820a04a2735c61f16b539a630c8cf10c92399e29c86e6829b092420580cb029a022a732c66719a92aee0568aba9cc725ec312896c9cc3251c31289389cbf02943bc4c03980626c272ec1050115089e0d782269cb708cc2ef4e59831205dc02b4e57935a18944c14e559366188c4d24e53936618944c34e518cde130c358449f893e2232727c0c101dd393607680f3018a00a402b4e4b85a2086c1924e498d8a1b1c4c74e47800a1e6a722ca6d1379390e246892a9773015c1848bb89c832d6418489669c7f012c0ca4c978c2a325a71ece3d0876111c49c4e3d92da110449b4e2d898e1aea5becb7d1c4f188c31388c69c23241c31388b296f72dec3138625118110c60d5837312b62e820ddce21018e312c627864906e62ca4218861109be06ec7084e21835e21fc2fe8e109c3f15042a58372971b06bc2a0887f14f62ddc2fe8b8d003e0dc46e18aaf00ad385e2338475084602a44464e1593c22bda28cce110a322ca26fec9070c4a23e2553caa70c4618944c04ddb90e2188c4344bc19bb62f043d84dc78cca1b043584bc38b5214f45e146958a561a542914dc58a7a16a42924bc39786239a6a3c5af1255127e245849f125524d630781af19a6149a1e4c2c90d750f1e20883c7079124362178ce1121a130c49a84229a5f04b4097814300c6065a15ec2bd052d346e20586129a1f00143d24cdd800a1f22657c3a3000a0d1a649c61b0d1e3814243892a990316a44734ab1848e2ac262ac671048e184a614c58907c617525e3c01b003e10d25cec3090d6a1acc2628b838b5a015a5bfc01b003a09d259cc54b128d2bee4c58b2b13192b0e5618dfc95b3267c363898a954f2a9c4d34ac38dc21b244ca4aa78c522622552caa5167226ca552c6bd0d8e264a542c97b0d7a25e240fc21f103d29f649f8445130129e64c68a0f8c5225f2067c0cf085d1a0e5988a0f0d0622dc4bd405380a63852537c05314dd089e029822694ef014c6574a7380a6346a385c0530e1506c602981b094db014c57d400580a60012518c053173927de0298a788613014c18449d980a62b0a4b5c053154d259e0298aa492c7014c53b495f80a62dfa115c0530455256e02989f692af014c53e405780a6015a0bac05302e905360a684328aff014c22d800507461de223fc57f08fd254e2a1836f15f1253e62687b09297121c49ac499125523d6649841e91b7185462a44378c2a10da45ec449089624ea44ec06900de070a43fc541189d217e5bc853b06de27fc5cf845912551fc636e8d2e8f23112c4a1471392ee223424e89ae879325e4447849b091230a21e3c49d090e126443f43c5848e09ea1cdc9a30a8e2682029c96300a6259c1e283c90e26254c369839b1c4e252a1cdc39b0e26254c1e380531492259a1e3c3c710be152c2258934878f014c4b386d3078a0f241e384e7126a123c21e894a8e270e6c2208935078e110c42f43c78a9629ca1cdc39b12be014c4b38615078e0f244a78c830c66252c62586490c9624d436989570a5a15044a9895b07aa1654376857711391bb65958a6d0b81179e30a86d5056e1a3221bc6d30c910e6e029896712d6199470b4399858a28c2029c05312c5015664a8b5a80a7014c47a80550732254c3708d67190210dc49a894f088a217a1c8caed13b22caa02ac39100a623d402a82a911390e664af8399078e0f1432985950736253c2208c59126a20242a58a6b06fe0d3c4ab85730a5313d429785048737194c1cc895f078e0f246418633129610bc4ab85fb0736312c49a43cb87aa14cc2388d0e873715cc5424399878e0f2c4ad86310a82371c2904391873218c41c8895a8733255c4af85730c32014c47a83c7078a0f2c1c8895b0a52150429081b7139a13cc4b58ae50ffa1ef4283850b0a6a2f1a1c8c95700a623d44af8c9b1b7201564b587230fe1014e4b1861900aa194c39187131c5a1bb445e896300aa194c39183151c3e257c44e821f12ae14bc2f389631c5a1bb418a80550ca6387c4b586c712a618643918053078a0e446e280ab06ce252c5c18e3c80ab257c71689570ae619ec40187fd0eea1ef402a8d5f12b501564af889d043e38b44b186190dda22f418a863100a601543c88dc480ab21ec1928e2112d5014e4ab839911b6196402986ed00aa0c54185895f07920f2c2b9867b0fee28444b1839b0d7625ac608871399ba256a1cdc95f0732236c32c8963078e0f2c3038d8d12b6150429043998dda22f44af831507320e6c1c882430e26194c4b58d471c42255c2b989630d8e227412a8953043e)))) (q (q (q (ReplayFast.packedGroup 6 0x3622778ceeb0c3a22141628b8a9ddf3bac4c84c37848230dc12a4eeb88921452767c24f1b9b09043d88bc10196102c496808b041a3732765cc1900fe18d418887789d8f158c0eb4009801200f275dc8e91b123a3c03f87b0949f0ab41968a4f02313ac608287b09d37111c42d4e7d9b1201fc42c414d8c820532620c2c50c3a30746204e2385920b541678851014609045058e3300fa216228ac515075a219468f84470c662dc442d4515875a21b20fbc1f70a29385e4698e229b0b22145f88d7788f63a6a686ce7d15c120de2a08bfa8dd31a3c702845b09450ede32e84ab0d390eb61d683b713621c8c70b83ad13621c8c1db899512f618642238b6d128d0ede6c283ad119e241c4ca86770c3a20dc3918d0d12f62f4c0558eb113be0edc29688ed0da2224416582a3135a267c0b386e90d0e22bc6bb84210aee39ee194834f13cd34363918e7a99332dc44a34837875a26c2374ca51126113961d283dc875b1ba441b83ad193202ac30f8d0d192a264452b8d8709ca108a705c58119d1328e233842299331ba41d689930ca623ec6c288c305aa25bc4c886191d9625f470587f71422328c4c6837517be263c2a3843d193224ea70ac3590132106205ccc630171382e45187e19b06262a1d6c6e911f6361446182d51c2a2dd43f0898f1d8e26341d6893b0a66382c470898b0cbe3b3c4514e158dd22642705c6150576361e52887c88dd3361c37488210156187c64a8ebb1c163434211890314ae13961ba84e51cd5382e6c3861f0dd23aec0558821192a3bac21188f912061f842728e0a99a3186c2028cd08dd3361c6c286e90156187c6868e1514ae0dd470b86050c063b7e12a8e6b09ca108a70bc9df1dbe2f4a272caad005a152c272812501e538560558e9f119626bc16a861f108a261464a8e0d1c2e38544044eed992a108a74fc61f053e36a474cc29f1bea316a686c61f0156100c212842316d20ecc6868125094a11647764d0d8c3e100c212825514023bba60fcdd91dbe2e3a374cd871b0a186c3748a5716ea1f847688a3b81563a7c74c84071cd5247e32f8c1f100a1dac4c08d0d13051ba66c38d85123e02ac46582d51dd63a3c3748985111a23a40b38bf51156203c3ba87570652085410f89a90882250c0168a3b0a9202c40e181a11a793bae055861b0806108c2438b691dd63bb640b8eec9ddf18145e383469ddb3a7c74c48178006205a775c14709912da60558e9f01e5247e30d829f01560954308824316d2247a768c02d0a960e141c383631da13ba63f0861b0c66312c6418a1702a21324770c395090e38f61b28cce9b0f38f447b8d85117e0b546c3897912ee1864765896d1c1a20244f0889f1b0625c2765c6331dc138f67658ee51c793b9e3198b709dcb152c0168b710f9e298271ececb1b0e38f4771c6330c323b864f5864b1dbf151c3734edd8c32192c2a380069db7294440a4ed98c3229443ea4ed78c3229443d24ed58c3229443db4ecb9b0e361476589029da72ea43d84ecb919610ec4d7898508e222ac42282d5055e2bdc3fb8a11170e3b062548ec09d8b03043d84d879b0e3b1430a8ecb11ee0b545ba89751d8e25cc75e82c505760a7c44080a31ae6059c2f447e19c3e1f82765cec50c2a3b2c21d844711f2312c47843ad805a152c1c28387075a3b461fb804b161e2272765cec50c2a361c16a8ecb053e10ec2238b751d8e3b440b382bb0146197c7698983130235e42f44ed38c66312c3258941127e226c296893d0b2a087c2bb8c009da3111c21d8615058a3b22767c21f1d9b15dc4e349238a6a15dc1ea89229d973b1430a843b088e29443d28c4b12153b2643e8c4b11053b1e2a0863116ed3b164bb861d1d7210ec2238985128600b4761c7b1049e393a760c8170f613afe30e8eb89d7b29443e94ebb94a21eba75cce731452095275ac61d058a3a9e5a187b09b0f361445988bf1d6a18544ed8d87014622c45ba88c91d4e087c4494ea78546059c75346fd8aee087c37e8b249d6f18cc20580c10c96387c21a4eb59b0a232a40bc09d08160304077802d102d276e12189da9b0f18746c34eb382ce0ab41934e6786e21492651c6311ccd0ede30b8b690c22328a01fc3b7007d3ac60558e8e876b0ed42c54eaf82ce0ac419346e98c360b145b4849d0c1210143748bfe9d5b059c23a8e9a95132a441b78a889d5722b415288949d530aec47440bb87f60ffc05d4ea786521dac5088be7118e302c22388b893b738cc04e87d48497092c4ed4ea584862d3a751c0a70c32090c6c846e98d2633243744ea18cbe23a272eca110e9e0dbc3c28a89816218f41328269034217b4570869b0952163c544409b8136397273cc2430cd639e47194e9b856227a457b4013802600541324e5d84963972747c2431c6539760608e5c9413090c5044e81914a0d4c44d48b185aa0b3c4584e5d881639726c2ce97171b2e344ca897b1b0a18d473dcb71088e251a1bdc37b06e536164d88b8d9d2e39ec31a8b71171a186467883730c92151c74786e71c3219dc71e898d12de24ec4be88a31b0a3a042bb87c514d62bea74bce9f1d223a6273dc2411d2e00640148e9f1d3618fc74481af12ce319c6e180bf1cf6015a74fc02d003202ac74ec61f00a93a6e74b8e9d0c823a6a74ece97005a0dcc7468e9b932200b471e4e979d223a5c74cc0ab0c3e) (ReplayFast.packedGroup 6 0x194c32f899d1daa028c47083418a2a15dc71287dc84b3165406d86190c9614b421b8bdf101e2024406880b0eca29ac399873506821d644ce89651daa233427a8515165634dc14f89b911c215a42ba8259034a23ac38e8ae307fa1bea616c5a3114910c66f68ed7130626042998c2d0fb610c450882bb17ce23a2616c9830b2a25fc28a88a0983b02bc06d886910da096c42d8c1d0c6610f44314c1d94b221ac21b886f0506219a5fbc02901e5145610f8cba8863261c4bf8283130506ee31a81bb018e14542fe843104f52db64d185311335145631a81bb0bf62ca20cec515033a2c965928b6c97c3168c4534b6d84822db431f81af04f602fc67f87b096db268c6a7893e969f261449c8b3f8c32302a592c0db14f7090453d89a30c7e06bc73a827a94f70ddc18a869714120dc431a8619189e29ec21b852d0736265c4d286531de224761a98573139e381a0cec515033a247442b48d78c3a235c15d8acb94a2242a504c24112c63a1c50449db855a05944ed4a4b8dae1874328865f11d20aec603868d09063322504c2410c82258c594831113f302741a549db843a0ca248ec19d0a2a118c46ac43d130922ee49e8d83113522d62a48a4a90af250c01688199d221ec23f0c6530eb32f7c40489e10b462294141c52f0ae60a0a2d1c2af1a690c7e15889f88507194c540831f138d067628a8257015e036c31a8619086e06ec5b882830eb206741a2c987087a25120cec0db19e214b431a89eb0dba186428782411de206741a28579887a250227cc4770ec10d162b5891d12aa13e449e434186820d14289456b9a6215cc18f8a808a2b1454436454f862209dc6e18a6d00ae08442ee451584ae02bc06d861914b2096c141886b10b61d6467f88690a2a21bc3698a2f109e218c43385770721145642e8857159a13e6329853317be2a0440485790ad627843b0839d88da19f2040ca091d1e02041a542d98dba14e45fd42d78b2a14bc6cc41cb8ae62caa0cece09164902be16a80af033a22c442889db1199067605782cf0592036c0ce81cb0a9e23542a78b7f04820b5c71987b685af029c3db839f073a19ac6c48295022201440eb41cb85922dfc167824f0396235405f8275036e06ac5a741cb849e2dfc15d85a30f6d0676429886f1cfa3a3a057c7e1062e0c6c16a80db0ca602bc28a88b1103222ec45a87d5118a01cc04e8a8f0b02200c5438749006207840ce887505720604736419d8ca60b6416b847b006e00ec01a8bf70de213e40e5819d144e0ff43f34515815e0b3c164824116fe2b2c2a78515183217d42fb82771cfe0a5446a451585920b3c739851501452b2e12080af0ca61f8418b831b05b20b5c16a82cf0592036c1278251167e2b2a2d1c0bf04ea168c0db8b4f92b603aa565c8e905062d3c4218961111a1d744cd845d006a2b2a59fc2410c6a2dfc4b38029031603ca592c98315022602057c0af10d92bee31f8b3e815f0c5c32982cf10a610443f080af0572213423d867d0ffa1ef452c825b10d6216c592886687ff11541ff80fe815f0b3c42982d510a20b2443686191416306403e8c1d015d238615d88ac8fc30b544278893059222ac50580bf0f25153e12080bf14a217d413c4515848618d46d68cf081b71a5c208831516da14545b680db11861f844c840db96da1a5c18a8ef7075a219457d8be11b0a0ae447081150ca60a7c48c8951046e036c3b5876d0e9e1d7c4f085a1185a0a2c33e867b0166114423b854e81b72db434b83151dee0eb44328afb17c2361415c88e1046e228c14f8ce3064e07743a880db0b410776329874b13c22b8c0ee867a8fc32db44518db10eda27843f04db18d2e0c545b686191dee0eb44328afb17c2228c671821f131e151c6274be191460a7c4a882c9059e0b5416b82d911c2230c12182bb0572264c4428bf10ca611ec04a867d10061dd4381872f065a047c21f821d006e25f432082790162039422589f295f70a7c4328697062a36c44c8825b14b224ec4c788a3043e2bec4c98ef305760b140518bf119fe197c5f04afb931e1a5c33b857b0dce2b9423987fd0f7a2bea77bcb6d0d2e0c542088ef70a2b14544c94ef79dee3bec5b68697062a0eb443286531dfa36144c88b8b8c322e2a77ec865062a36c44c8861914b230dc4c78161190d3bde5b682c905aa230c77b89909df72db44514ef982d21c3a77bc6191416306403e87c897372e6c4464e9b85aa23326c7c2450f6d303e30c8243181d2db634b83150822363c28a8619075a112421d886316da3a6a778c29f055e0ac46284b6d8c662db2501c1eb03de280a3c6c6530bba177c2c785670f1a1a6a60ec6190572307460c4eef8816032c2194d8f875a363a775c0cb0f61363e224886c8f1b2aa433c45158a2a3bac7778ef102c23bcc3c68db10c6a2cec67f898f1146263410f82ad06521dac3b68a110e8a2f9c05182bb1ded1e36451878d043e2dd44c7478d855a0584193876b14221d7c3a78d8f11862dd44c78ef905761e3277cc2ad02c20c9c3b687450ed628443af874f1dee1e36470865f046e243c6168ae31c3a304460a828b0d3a072407d81a906da1e3439d4ef78cd6090c74787c900fe262c14d85771deb07140f04d8f8c6a33fc59d88a3131a263c156821f06461db45358d8f0aee262a779c61d05920b5416788c30146090433582bb1d96)) (q (ReplayFast.packedGroup 6 0x1b744f647599bda036a09cc619027115a60ad8ef8827304e42b489ab133222a43ac8a5713411d6637d8941189610fc4c145698272014c2b480a30eb2267462d8811132e33fc4628ae71149204618a8d6b17c51d66408875914ae26923acc0a3059e197c0298c5b0eb2200c3ba8325062a295c6b648118146197c2ca8c110a5e202440689e10e6a145445687598ae6316c33d4569862a090c2b4899d114a35ac77885a310061dd41968161110e362c6c84569862a15a43ac854b181633c44d28d6d118e15cc7788e1a8eb31d6422589448eb3194c2b98ef10ad624fc67f889b1172087c70d456b9de20c322b4c5950a5e15ac2b48c4b1aa20c5477882d7087e35e22b5c115181e0ae412c8c508273014c06d841114f6028c09c89ab133221ac7728a570eb2250209cc8bb0272295c4cb413991760b3c32f805301b6133420888111dca295c49f89a512b220ec2b5857315ca304c09c4811859e197c02980db099a21bc408885d153221a456681391816304c42d48bb8cbe1044608880913c22d3c45d8ee515312d3e616899c9177304440489e1169e22ec4a24b4f982220242978212953321bc5668b4c94f7104453d8ee5181621bc4358867109e21a45668bc094f72a647528a5714f626ac4a089990eb31d644d04a7b862a15a444489a5127e265c6b682b10ae629ec5a745698ad2251449e889b1de22f0610f82d68ad315a444788870df621ca5a7c9a51c36231a2b4c5950a6615a44ce8259114915a62ca8341115a194c18f85730ad10d062998340953321bc42d886b10ce213c5668573043e1bec70d886919fe2142540c75716a928365ef8a0d15d9296631a8436940702dc16a865317de360c501821d0fee1bfc3a7873916aa099411c81a8946b056c6184a2d981a223a3f0c2890b8f06640d441398ca61fdc4018a110eea1a6c5c38325064e166409c822302dd16e61ed85c68ad70ac462d8ea31111153e0b08d7684b30abc62e40af93c60c7a029c0db0d2e0c5405782810ad6232c120805304b2250c3f086d70a920fa4141c2830c7e06bc557854e85071b5c1f485490d2e1ec414181ab036a16e24adc6d7049e05c2415ca9906cd16e62ee85df0b0e16e23f0c56b015e09644a18281119626a43f088ab043e266c2bb826d8a5e09b22f4c2cf054617a22bcc241105609ea029c56b015e0a044658053035e1ec4141c92d062d014e2b5899b0af215ac06d82831352250c1f48549135e014c455410181920404045433f98fa1ec2029c653015e15ac4d18d830fee284458b87fd0f7a160427a8281119609043d8850b06ae0d740298641062d014e1a780731422250c4d1865312b60b2434d869d0b3612a4777834f1286194c4b08843125221144c2837507f612c45d88383067e01640db805311d1256e13b8bc1036e0dd41c1491d8c822f02415c07d0f6115e62b589a31336271c4d742838ad602bc2bc89430b7626bc14088cb1336383c14187e19346253c18bc43f13090a0e2978283062e2a022bcc56b17c226ba2b5c315015e249c31a80db086e0c540578927048218d406b8a5904b633fc12c893f1282251449e852f0ad50c3629a891c84b3112c057421386a613d451641e9999224ac0cec4930d1505c66038493090624ac6648ca8827b15e44c140af815e067412c87e1146a232c4218929108a036c208899b02e226bc30e8eb51d72223414f82bb11d222ac32f8237027a250c2a1802d0426070c3d88a61049e3b0c10a8369180203bc0798b4f03d208a4058882b07f626a43b5876d0aee1e8c3c3874503ce10b427b803b006a2ec2109c02d035a256c60e413d82e226bc30e8eb905761a5c18a830d108a036c09e89a90a7a1b5c3d8824f180206b42d582290426175c2c381d89803256c07980ed005202f402b413d86ee232c0b889af0c3a3ae415d88e9046e197c455829f1d6a22344cd8843125214d410f85771802163c09e832902aa1ec412780f301da07040db80c11ccd04f632f8c010ed61dc43af8a110e6a32d434e85cb01f604f41eb83cf19f105c642280db0ca605c44a18543005a2db4446831f0562200c3ba882b183b39cc079482b82aa256c19481ad105505c606d8c1d111a060405380ed1d8a036c5f089a9183a22345b680290a7a0ddc42283710f6206dc0b885250b56015a60ec653087a0c7c4c287f70c7a28445c384a91da52f863298be11335304e29a82b112392f8629a8e6f12392db60c080a701e52a4e31e8a92946b331412c427d84fa10623f0ccc510d909660578c1d04b2268c3f089a901b61a5c2088a3516da250c4d78205805a15241f486d718da35ec1b3839704092db651a8943005a036c3f0899b135213d42a48c6d11560d3c6c185811b0128d63f0884501b62f844d7899b13522db4525843d130a28d4760869c946b0d4c51a4be19336271e37d88aa8fc31f844d7861d13363ae429788ab043e15dc4e382bb1d41096660e819d015e036c6f6841104b23b9449f894104b2036c3f08be10c66235e208837514920fec67588b9128a24f446b84f50cbe304c5f34be1886e2dc44a24a499272261c218c54b1491096606d8259087a10c212cc61901b618cc21b864b0a5a09644d2839b132e15cc1a98be113ca1ff212cc6330c323adc12c8edc8eb322a437dcd830b0215a63fe87bd1655096606d86190c9614b421b859504b2) (ReplayFast.packedGroup 6 0x266c04d837511561bec4a1802d1169026e04d87b08027194c09c89611252210c43680531aee11ec18f815902ca1fdc3fe874f14221e8434d869d162e166c2548013130a18fe40b87b088c7118c4a140138e1e0fec0098e15176115e609c886d0d2e0c5450481390c7e21b2231c6fb13350cae32e82d500221a5c29c82cf11d2091c31082c900221a5c2318b7f0af234d41954463859e23a416480110d2e2db46ed84630655197609c82cf11d20b54465886d0592090c3d3863f930a10f442b45398c42232c5be88c90c3214e4325432b848e188419583150c7e1e9c7348c028c7f245c22388648af30cac23187a718060b6472b446390d60b64436432b9bb61e9c55340dd8c7e34e203bcacf0c822dfc06587788067158c281401180ee118c2bc87e10022058401988d708c615e4465862705aa0a0458c832b0ed61d3c508844b1286150c69b8a8909521834613869e8067118c2bc88cb1346004414085bb006623a4608880f0eea26da019c07708c615e4465862701b600cc4468497058a268c30e866b0d2622ac10f80dc87a714bc4cd40dd8ace09b44cd40338022058423185791346232c16a82810066203c3ba8afe806700440b0859511ae10ac23185791196189c06d84cd05aa0a044b0892910862f7c34f85ed0cb619745a5826904ce02d405980dd034a069c1b687ab0f521eb4378876108ba00cc1e9822317c21c343b94b4b8e9e1dac57fcb190655235e231857911ae2612564cd571335236e313874f14222bfc5aa457980ee16ec34b8315027218845be8b7b0a82236c5bb446380ee1a5c18a8463159218843118c030af2268a564c01108c601dc75a888d02c21c2c455821f0d2e0c5402988d7065626143b5864114222b242bcc1af0af23a3c6e64ac99346165434f84a913f332a43d848d7887e0042385c2c9059e3aea231c077002218d409c8623086e33fc5fe40a38d2e0c5416482cf08c6028a207c2c905aa22c46c48e8f00fe1f52044c089081d118e15d866b0376362203bc5bb11ae189c34b807716fa2dec46586190a82330203bc5bb11ae188c34b80771806268c1ccc1af06f724b43d8407799fe18642dd88d70c46178434b8e55154e312c49f856b132d004600880770c4e1a5c30e837b16fa295c465437b982601dc34b837b08c6300a1bdc07718261a5c00886250c460dea008cc1300ee189c31186210d2e27e460980770d2e0c54008437b8c420c541888d350c4210dc18a824107322b2406387a719e21c2c7448e3f06f52b264c0897d088e2b245a549f99806268c46580c7035e319a008c6190022295c5be40118c420c4467f8aa700223b8a1bdc37b01e114664b189f90a31304e03b86270d2e21446ed8cff10d92db6711886c969726ec4c249179bb621b459f885a80ef01dc2dd88d702721f8675a888c826b04d409b85758bda09a20e7c2370cbe1f8448740778aea245c2dd8c130272014c46588e9108624a44b082370cbe0a8c5a5876b0eda1d3c3af8a110e56243c2d0828905163054608869b033201dc2a980fb03521cdc39c873f0dde1d8473b81cf006e11e404c811e969715d409c8917119616ec02989b68aeb04e42dd88d705762c921c5c38b0afa00ec0e881e288af0ff422b427d86ae15d413e4b259d7e21b248bcc2d122e16ec46b81390732223248bcc2d0b76314448b876b142223a46088b24922f16ec628891700a6304c192821f16d916461fd85908427085c10941bb8c322d2a008ce21037500260088008951718a454546838c7639022f2c6650d050ec61d783b10d2116462f2859084270abc70b40b98a62084a009c013017134de3138e5c96970904765491f8a662d2a47ac2cf123d1bb629986ec90bf18f442f40818c3623d202dc61d0101002602d80089a6b187473c4b9d8c762e7268bc61f1cbd2a2e2988a8a8e17190438541718dae05c267dc6191b0d20161678804844f18fc11349358c0a24d25e1c639178533e61518e1c8203092408042ff848e0bfa1e2c02b07890af633582bc98ab18ec62a4ceb857e3592663c1891a2d331600d8cc69977186460c4ca98c823bba597c6391ca11a0e3418b2e992f18bc64b4ab18c762ac263cc61714ad179e33585e698bb1f3c5e94c5191ae30b409c82bb1d7d30c631f89a2985b04e44364c1385aa235c09c886d1826232a60ec1650659304e30e8cfb1ce6306246bc13911ae26ba606cc6304d1300628a88ac91af04e446b89a897c305a4111832a91af014c46b85a316db04e44554b4f97be13d463c4b2395f6229a46bc2d5059e0b2409c88e91196090c57d89a311560abc46b4b19843e22aa2d1c2af043e2c642d14a99843e2fba524c02d16d9235e64d899a8683190459141398682036c09c86d30c2a28bc2188a7a868304e41a080db0da618542188473145e26043aac43d127d0d0606d813906821d542a388db089610fc524475581b61b4c30a8a2f00a6036c46b844b149210c445c894105aa16542978b4f0bda2d5454c8754978315642814b4f85aa1a6c4068a998e6a145444d4a49886224e246bc61501b61b4c519434181b604e43698615145e37b406d81390862296433b8411068210f452482d50a1e216c46b89409493214477288b8868319dc4c1859514920d044504a7b92fe10f449e4a03914e1d662c08a0302b633a209cc759027122ee22288a09023))) (q (q (ReplayFast.packedGroup 6 0x26bc4cd88ab0c4e0b5400682810ca6258442182af1b0608ec2d18bef0fee056c0b482171422011422e8b870d361f5c3d68e310eb2167c1c6836c8e3f026c4cd809b135e250c38f872708561cf44bb8d5d1cd61e3605287b08ee713d4672473d848e1cec4e389a28e773bac06e4727813626bc32989430d2e300c1b888ab0b02360c3fb87fd14221ef434d858f0fda268c08e81af1c76149238fc09b12860b2423186fb923a2612231c44500190b6616c846289b3110c49c4311862a249a102c0110272189c46440bb83422c1a04dc205013602ec2018dab1cd502ee04d8945133a08140068315130e02ec4668d9b02de0c4422189928623185c6f68a57135626941b58b49141a1f2c2f68a808177026c4c38945017611044c940bb8136261c4a2899d040a185c34b8315062221fc29a89a506d616545a489d70fb6300204dc2050d2e0c5405d88390136100c60f8dd9171e387c64184d91aa9026e1028e190c2e295c4cb893d1bda2664299809b114902ee10280bb0c2e3bc22a8ca01102902ee102800d0176154406b85190c66387c4dd4551817608140068551062a249c34b8b7b0c2e295c41d89591302280c4634551801a154437d846388c624e237dc2d9001915e638f8315124e1a5c5bd86fb081e15e238fc2d5116221d4121870d85722d1237dc8c1047622822bcc8c30476228a2a9c8c112fa0b547564551993615446f689408aa3326c6f685508177081405d85530af233fc49f457992721a5c006831519360c44231c443127502ee05d861710fe18d41b98dcb142d02ee2878c9b06e618d450b80cb0d2e118c05d80068aa7081400685530af1197664a8a1c8af3185c43f8a7c8aa7003434b831519360b64188c635062202ec56b8e9c8aa311144c1453988c639a41b945198c2e18cc6ca44638c2e100c6418bed072a116471e440f895a33da16cc44d088a25f2102c2d9040a003409c8dd484770abc70542058d2e08ec20782050271103e36e8619126e25e44b8847312e613d42988ef1113e0cae2c08b62847708ec16cc6210c4618643258a5712e600441cd423b801a0c5409c861912f225c44ba823b117e36bc16a82598b46227a11dc13912f225d467f8ef1193625ca102c6dd0c3208144898b7c840b186436e82d9145e2a9a0fcc6971cc6004472b41eb8902390a09bc09f0f6104d6369848f086210dc30185ff010104ce668848f0dae332445b89c2801b003434b8315026e04cc09a8977108a232c30f80ab0c4e0eb40f589af091e3bb20f5c133001a04d44bb81371196189c16a861f0d2e0c541d680ab108a325421184671d32194c4cd81dd01e619f40aa84e309c21fdc4018a110eea1a6c194858f042a07ac4d4878d0bb614b429e839b0ace13d45f541eb8ca6321c45541358266186409a831503d607be6568a3a83d702ac30286030f9e3b7a0eec02d16b5073e21b8603143505be2078e9a82cb02ec5e8860316b504d60068619026604dc34b8315117e0b5431383ad1d7a37b452b829f12ea25c44b9852f193625e415d88e9113e35cc32f8ecc826704dc006869710c221b4428861f05aa295c434816510de2dd4620813510d62134429865f02de219477488f510c6096c099416f8da610c45c7886710b62834431416590a20b54566816f10d6151c6f68dd910ca0594431416f8c3e2b3452b88691936219a09ac1351d1d05966ad8e0c826f003409b81651d2e25da0b2c137001a0c540b28e970c6a1a5c4bc8437171905960068619026e3bc474b8697062a21fc4b98623075a37b46d08974826f003434b886110da18d4656885b026e21bc52c88651dd2110443141378c3e2b34678854710ce21ac64d887f10d104d605288588267110442d411d8c6a30c205dc6dd13bd026e2ca82588027029c04e8814801b1a5c00686230c4e004c4368c031346232c063824101b9004e30c800d0c4e1894311862100221a5c18a85390622004c43f86211bb62a9c4f58cf10dba15141b98e8c80270904435898313421464678400d82720cac2bc88cb001a26bc009813901b600444d4861d02e20aec474823711560b14446829f1496258442184cd00a6026c3b589db064e0c940ac82170e2e01143d987d90e7602ec40787570eca073a05dc69b0d3a167c1c685530aa20db457183fb1d05026e11b874f0ebe28444878ae30d3607e42a981cf0b3e1cf43ec40138272036c00889a90c3a05c415d88e9046e0b14446829f14962584421886d00a61a5c208850f040a266c4a184f5017214c41a9876d0ea2202419385a1162e04dc73b871f01761e1c5fc400d801a23a415281390af2232c11b865312c2210c06d84cd00a60cac009809b1156266c2c08bef1b0633a410e821703ba1fdc0b7876d0ebe04ca04dc2a5046e194c02980111aee0c7c0ac81650fee200c3a7875f14221dd44878ae30d3621ec0f58b94802704e42bc88cb10da036c1958013111a22ac5248462801b04e42bc88cb06560a1c09c89611252210c06d84cd00a6026c287800d133622ac157858117de360c674821d042e1fdc0b7874f142204d2006c65301b613340298011056235dc23d831f02b205943fb88030ffa28443ba872f0f421a6c34e887b03de1174022870f0f5a1c9c3eb859f071a15441b683fb0fce08ec63180ff01321064006811c813704e443680111352036c4d18013111a) (ReplayFast.packedGroup 6 0x13d43d8824f0a16101c5104139812222ac048884500a605bc393831502720b1a0b7c61f0cb904e604889af001a014c393829f151e1ff43de88030e5e1dd43fb8a110b0204e414088cb0c3e0114143847f111a05844ed8329042e1ec41278073080e108c212846703d60d3c2a6850b02de313427a89a282df258442189290d2e26146018b87096212cc38b870f0e4a03fc08d803b0f1d04e6048800d0502232c12080530e4e0a7c4d7804505922bec48e89a306ea13d464d88ab1352160454783e90a921ff41bf87bd069e142a06fc4491321014e0488977133626bc0b7842b03f2014c46588ab0c4e003414080110ca602444b0884312520abc11d8a8f17de085c0ad81690ad21fdc40187fd0e2e28443ba87a10fb21a6c386838d08da0ff42cf84f50fce08e46318ba504a5014e0fc8045085602444bb80111352266c0068641129e268c31184f500a6153c446813911d222ac15280530ca602444b08843125200345478bef042e1fdc40187fd0ebe28443ba87a1170e0c9c386856908da0ff422987e7051a08fc06f86ef04a70d74569413985723a9c2fb85fb04a604e20fcc09105920b5448e88ca82df024418b800c8273090442282fd05720bfc02b87b1155e041463e8271011502460228ee7012218c43d54091808a024409c816f059e07e4006416f827205bc006809103f328043e484430f4905be16b8139008a003406b825b01222f4450087d5000e1e4c3cd87b705aa2a6209cc69705ae2dec09c800d01ae25cc0b78d1f086201120b7c00d01ae05bc68f869705ae2dec09c80450c322f440fc8ef11b41103e31a861904822d0c51142d79a9e0112167c615091e1cf430486670cd2107c12cc363195d08163068d5481230114773809081fb165428a4091808a003406b825b01fa185414f837705760b1447480910e863b245ba8a5711e90246006809101fa0b145f882bb11d21a5c1028b7b0272011406b825b053e25f44b788c311462d845ba821f0eb1081602280fd0c2a340207ec091008a003407e899308863b9c4c340fd808a3b9c022854b04b2185c627869716f6104400680d704b6024414f80fd02d608142bc84430aa503f634b8b7b008a003406b825b012225f448c89511316230c05b80fd0572228c5f8823a84b3011477380911a5a0032102c6971b92103c4bf40fd91d208dc07e85a082df1a5c4bc8e53027104d61f483c51539026e2978b4e8123026c09a809b0c2e02440228315058e28743018b7081230a7c0228bd101220ae40b78815110e223c4458581043e386c16b8875111214fc678416f853e00340228bd1012205840b788e1114a22a42b98ce91a02224a0b7c04517a202440b789ab133208ec68088c882df00340228091043e0cb43b5876d142227846808c4b181608140b788cd130e26942ca88da840b1a5c3298a8f1b922f7c4cb409b808a0a7c006809b11d218645e8825914b21b4c1888205113e2a7c4ba821f17c625ca12cc091013623a4167804517a220144bc825912e920160228bd10c323404102409b8576201404d8815857221ca04dc80501220034470889f01360b542a748058122003404d8627027225e44b882b904760584440409b81361eae5b880448137188431a8139117d0246022800d01ae096a022c091001a250c022809a8643123c6aa40458122011419088450f56123c3ebc4031aa91eae00680911286112c4bb47a98c823b3a3a1c2cf0f510c860488320814702b4758812c812302440228697026a3ba40068045012204d416c40918146011400687d70e8618cc59d87ab100a02446e9480f8c2a0b14355cb430fa5024618a80110272081431182411342024457d84730d560372402c3151d1e20144b8896f12ea227c62385351ae615dc44082ad191920160088139040a188c67f89a08e8701143a18b7503f2235c4b6844112dd1f5e0228615001a1a5c3698a2f08e61d0c5538139088a25b23e7c55d05351eae49b801112811d664c1898f100a2fa4445875911911ea66928bf48eb309041628b448e871a5c7308139126d07e60fc813912e91cf630a8c9c8147011433b80a302dd1c7e21c8a0708c91c3632982dd064e0c940ad8169042e117438b87ad0be20db455545f18b0a15c43c7446391960a0411d88aa813711344c84045813601144c88463128511fe123870c88c7113400643219286118c4c240fd854a0b3c32987510e9e1d4c3a589e10ed6202c145856f15ca2bdc59a8b8708a611fa022c09b008a1c7c4bb83150eb21a5c04d8c03130a03f44cd804511d21c7c4bb89af059e194c4a1884512520c5430f872711560b1c2c08d830b462fbc24880ad0fee1ff464a8a110f7a109c5c3873d0d3503f604d80450e3e25dc34b83150eb2300c04d89af13360c54006804511d20b3c152871f12ee1d6445585811b061ff43de8727058e1244056861f108a3254213834f0a1617c41b283a50f6201cc40187490fee28443af898512c2210c494874302c2056c0b48321170e078425880fc8eb31c9c30f8403143a0b1a3a1c09b13360114474871f12ee1c9c30f89af054a0b3c3298943108a24a418a898511560b1c2c08d83190e124405687f710061ff464a8a110eea1ef42138b870d360ca439ec34f06ca142c3f684b1074a13dc3a1472794021ec238fc09b1286112c00640458136250c38f88cb099a)) (q (ReplayFast.packedGroup 6 0x97e55f8984847310fc22480450592066e20b80898486022420982950416066c1094009887e00220ddc0890486104c14b82950472233c0dd89b080130024231821f008a112404482430592104c20b8297052a08e611c807f0faa082c5cd8635012d08e6121808908260a5410582130e4632ec6fd86b284270cfc446400988c607b410e821f008a0b4c14681e5087e112400441e5859e084c2c2868081130ae4448888b1972223201ec6bb0c7200e628489828013200412182c908260e2c25982ff0e2e0a5c14a87b30f3203d425b838d0be2112c1ef8009007a0d6401c8714807b112c20b87f704860b2420984b3052e03d403d8295038a0e2c38782ff0ffa1ef440187490e9e08e437789f3041607941d4803d01b20224285899b03371c8c04bce490d6502262f1819b04d500f63fe87a110061c0c3fb80e50832098c5ec40098e2e1e0c225801705920bfc3d984b7100203d41c685f1038a1f643e688030e921c0c3ff84110f1e19540448555080200f404b80090c561ff43de87f713ae098c12f85170fce14dc20a850a882f26244ca89ad0fe226c201ec03d03c90a36169846303da087410f804508da11dc10987f710061ff43ff87030e9210fc238841304860b241c584b3051a0a5c07a807a882717fc3388995135a20444d8428d8e2e1f64387847708da11c412182c9082212cc17f8297052a1e3c2f881c50caa105c225841301121554200862b0e3a097c004c00901c9022627984f709f60a344cd87230c32184c0448b8b1932392455f40098012079220bc097082e2e9411c84ff0e3a155431584008427087410f88d3187a30ec28882131972210a288ccb91251142665c898489d317dc33888cf11220ae460c42ff923224bc48a82ff124912ce14382b901b6224444582ff110912c645786a71155002e005802688c7112c02288ab1136115e3918b7088a724541cec6c7157d0e3632b846d08ad08e611c8c63113224a44978915071a24921c5c843109220d46ff838b10610e36362838b8ce22afa17fc6cb157d0b5e23b8e3885ab2c8c44942cf8cae0e72146c891110a222c4448c81110508f611e81c915c50a0e157879284a719cc3e742059d5605be1578ac4826735ec63640fd8006216206dc8df0572220a048c2410f4d0116048804513350036221800c808b024445580db008a0244006813311960a0416a805301fa123c4c884430822357424e8bf10cee1c4c233861b055a3acc3b5876d0e9e28443958a6b0506268c102811f0236023407a8425069e13d451487b1011602c40b78508840b024402280db082204cc465800d05020b543138053091e264422186770e263acc3b5874f14220a0c4d18961108624a401a8037007606a42f68d0c8353099c13481a7034a2c8207ec05301b6186c048800d01fa264422184111aba1e34211416f8c4e09a413285ed0a2205ba07ec05301b6024407e81a9027304e444641a98c36287420387b081fb0244455805304a6036c30d8045012205c44d4813311960b5400682810822211410f8ccd0ed61dc43a78a110e6a03f44d18205050610ac05b88db035209942c7888d03421a543018a1c8507189c4c28d5d151103f629780fc835300340b080910266232c10f8ccd0eda1d143b58a110e9e0b541408961125202dc5b088db16aa09942c985990b2a08e457081a909621cdc39f838b0ec1094e14f80910266232c31382d5001a0a0406d841100a60aec474865f046e094c4a5848f0d0a1a244c88443184a26146ae876b0e9e1d7c50885a115c61a6c34e80b1038a163c25485650c0210ca129c0db012204cc4658053057623a411b82c5111a0b5400682810822211459a876b0e9e2d546ae8d548267024402980db0266223411dc2c50e4d04ce09980910476264211fc8451aa908ee02980db0122003434b83150e4e0aec3d481f988862612099c09100a6036c30d81f91352256c09941f9808a036c029848f001a05840488411108a07e458c8727053e0aec19488e90ed6197c2f48a1102de268c08e858f040a06bc4a7869481b702444bb80111352014c11d88cb0c4e036c11f888d0c3a0b140b8423f8122232c0068161012200444d480450c4e036c1f480530dae0b54140861d149605c414f82bb11d222ac11f843f130a094c14183230ed62844351858f0a921752129c6d719921a24582423b812225dc022823b04a6036a11dc09100a625dc00889a90dae08ea11fc29f07d21b5c0b084a9047e139c3b6868906460a0e10a8af484a71a5c3118c03129e268a11fc72b099a02544b089290952139c2338493090610fc0ab8119023e24ac07d803b0a9a289211dc091002226a402283e900a6003434b83150482152414141f981221c2c0294139855a22aa029c091133602444d7800d027226440b584630122014c455414d90be268a029c091135e04e44c880530d2e0abc54787f714221c9c0fc8e0d130a1ec4127814c83f30244006813913220b2422186fa827302444cd8139115505be34b869b0d3e18843118625180612a44d18d5d175904e609c8091135e0114029800d055e2a3c3fb8a1102de232c16a86270476168c5c3815502c226a4254888d07d213a20b7c091135e0abc54788030eea04e40298845001a07e4193816102de22320fcc241012226bc1578a8f0ffa1ef42c080530c3e0b243938afb1346) (ReplayFast.packedGroup 6 0x26ba0edc1c100e100e6004888d057223a432c82dd132222ac1208d4b087e2234422863b130a12f45dc80391352087c2bd8b1a80731b2c01c40b9817226ba0a5c9e90cf502e644682b9115610fc00488e90cb20b744c8804511962b9c6fc89a9046e22344228315130a18e425e81db02961824337866d1256125413f89f502ea250c106899b1786268c1b9862b017210e43a889ca829712f4422814a83b7002432c82dd132201146fc81db04bd0d661208b58859f3a9c4464039908a05d44ee8039090a24ac33682ce867f0c9c192815b03bd052e47385a704220c2c0ba814b04fe24ac2048da6863f0ee427642cf8d62169c0f6827f892a308a0efc2d7059e0c6203bc8ab043e37e2004c43f008a002403b81df08922a920efc1df008a26c2083c161012a046203bc1df008a00244d9861d03be011400489b305922cc408380771311041e0ef8045001226cc30e804503be233c16588ed001226cc59882c908220cfc1218d89057609fc0838e05063e1a3219fc04503be233c16588ed001226cc59882c904860aec3478e050d1a120c18fc30f1bc90c7636084c6863711244c28ac113210bfe35389ae82e326440b889a885d314bc1ec4077848201da152cc75111d0a0e702868d0aae07b213fc61d05761ba211cce050d1a155c49541ed874607b20f2c61d058a37ca0efc43f00120b24022841101ae077c165844904722cc40f28d1f118229644c241e59582230c0f289908473261c4d789930c32066a0f9c6c11be507b6002877883cb1af468141df80120b2420880d703be112447481f303da079468f41ed857618741218639158207b435e899083e7261c4c9839d135d079612189870d82187415d8e050d1a1a3c14a855d03c907b614a86b31c0a1a3c2b0857e83cb120c68741df8cca19c447541db8cda19bc4d48985111a076c49541498d8e20da06dc54b1a85002602280db0ca200244d880451b9e01140a48de083b71b2c25e81db00362af20edc3e5092a076a0ddc1bb04ed076e35b84ed0b5a05d20cdc6c7145d00e60ba849513b9002606d82c90336104406b80091a3e182c2ff827901ae032c01c80df0d4e1f243c9816b043e15ec7094039923a32e400340098592066c06d860b0bfe09dc022800911d20a94328803915f606ec4d18d8d133506ee36381b917f500e621f80390c1609fc2fb88d91239066e00488e90596232c06d8651054a0b2c0cd88c308e219f44018775033e32e4464881f1125066e06d82cb0ca217fc2fb86c719722f5446488c50a9615ac45c41698d961ad435984c11705036e00482c911d20b2c06d80451b9e01144d888e90cb205244c488af119e09044d8872304ee068430c8afb1a02269c4a3899f0b022a2a0a4c619008a28bc66086dd135a18640228b390ad6267a09fccb91191036e00488e905960b2406d814901b604fc0b480451416090430c872315f6066c04380c90c26140c1d0855f1c59066e120827f0c321c8c3bc41698482186403b414985920b2c09f8449118504fe0228723073a1b1c09f82411b5a2fea09fc6c7008a1c8c4608bd50a9610f445c40db81be232c4748659054a011418b88ab099a10ac1ac828d0b1e15ec10f867b0ffe1cd42e1824115f60f4c4d1408981962b3a004c2c900122584044844912a1022602289690ce20e7421f894c80870454044400b8f6218643bc400980120abc02280db00120abc15888730592002414f8c7d05050026022800b115e0b240048161001601140b588150486228c4558e030e46010a06dc671115d010e33886b304160a52005c009063a05ac0b4815b02c2011418a800b087e010a03fc2b918fa1de2021c2c901b606ec2bd828707160f7c17481f300fe0b3c46982d70ec21e5c0f087450fba112c021407f83e601fa005c009063a0b24168843f008a058406d816b0716002c2b440db8bee19c444882b91bbd002e0cd857b0486036c1ef8295038a002a03fc57b0e8d002e3a382cf11a613e434040098892035c02282c908c60024140819f00160c6c03f8671136204ee12d81118896251a03fc43f00fd025e10586b280ff11ec04a811504860a1c164838b00fe15ec34088030ffe1cbc39a8119023e03d409d8035053a0ba40fd85c30a5a082c1c6407f8486105c31d8ab104ee01fc04b829d0292020c08884610d6a39246fc40978ac231fa03fc09706b1002e121827f0016076c14b8295027e36ec03f8e7e83b70ae444886a71119067e14083111195010e02181fb0b7104fe12182550c32084a005c6710ce619d4274884b112237940508392801310fc224800908f6025423182c9008a002c196833f14321db42bd85810ae21cac3cf89e1023e0b3c18f80370ca217ac17f841908961d9a005c46303da087410f800908f6025414382c9008a0e2c20983df033e0b3c18f868103ca17ac0ef85f1027e047c384872d08961c843d080e5001610620cfc1ed08f602543fb88030ffa1c0c39787a10232047c09d81db006e00ec38b870f0e020ba43be872518c61c141ff841908960d8401380e504c6067c590400988c60024196876d13c208e42bd8e130cf6194421f832d0eda1d1412182c9008a036c77a829487bf24a448c8453125d0e361ef838d13610f7e1ac838d8e4626ea1acc991130a18e45db40db850e0ae406d8891110a0e74446433f88ee161450c428d9bf2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x233c43f8d01134e251c0e5899e801300ac0048045041a22ba059c4cd0056011401c89ad136224bc4b4884901662a94093872316e2330452b894716a6267c59589a6816700ac0228a2f136100e6022802b007226c203bc45f099500e6022802b1b9e011439188108057002402280d7007200ac0d186770c3204c470789a900ee26440b584710d02200c3ba8329043e12c203bc43f099a00ac01c8619026226a40d186771c1e17f40cf8d4b12c2210c0ed85f516b2002402280d7130a2ee402c80b30df60c044748659169a112c3fe87ff12861ef439a8953134613d42978505096201dc1ab8c870a2a172c1ed815b0b2e2d02059c4bd007200ac0cf86190bea04c44d481a303b617dc02280d7157e1ac418088e90cb22d343ff87350166163c4d4852f0a2a12c2098c02b0072186406f819f087e186428484bd1dd604c20edc6191335068e30c8ab4805700ac01c8619062d04ce4ce8615133504c62fd85f5086500ae01c861d0c3226bc01c861901be12f401c8619005602ce05989a2805700e430c802b1086258449489a9024e18747078ac8824f00243e087bd0eea1ff419f402b8072186401580de82130c0448e402b805600e42fb86cb157e12f430c85fb108a2e742258a5d0262250a015c0390c32037c01c86190c3a26bc25e80390c3200ac059c7910bf617d45d6402b805600e430c84bd0c3a17ec004884312c224a44cd8e0f1196268c4d4852f0c5613d452e80b1015e0c9c1928e4b02b615a40ef87f70ffa1d3c3de8c0d06ba1412057c76b0eda1d3c4f082690bda2d32015c0390c32037c01c85f711ce16b42fd86190d962afc25e8411108a112c52e8943029e0fa42a48a6d00ae177c0158132807302bc69580af0072312c45e40af80721b1c5198039103a10fc22580d70d8e152c70f8d071271016e15d805b17821a3201cc0df007202bc059843f021102ce0cf8127135202cc36080de824f1b2c06f40af815e067c21f80df0213261425e89f8820f0fb457a40af815e037a07fc63b0d1e2a5c2c38cc90812130c23286b505221a841248126819b18e43478a9719922cbc20484c30b5a119435a82910d42042418540af808a00e407f80af166218ec42280cd089610fc18d8943130a0c241b783eb097a2c0427386b10926351a066c92912c221144218045007203fc06680af166216ec31d809502c200244d1844b087e0c6c4a18985060e0c0418483eb097a23a402c86b109ce163c2da84670a9a2c64191876d0ee21cac0ab8107023e03e407d88ab007600dc51389c5038e068c0fe41a98eda06765358d56815f058400489af015e194432c88e9087e0c0412f41918aae162a066c9a9019a0c5a093c5031865033607f863b097a311401c8115062a035c0ce86090cde24ac1f2844b09de139c52e8943019a06440358126833b03fc31d84bd188a211455f8b9d07de112c27784e7128627dc093892b08122974098c271155d049e1ca85c881ff0c5c0228039024e02cc5988ac10c7212f46e38211062a232c07f88e907fe0c2c2338493090604c40a7892b0a9a16bc4d1862b1346232c11b892912c2210c31c84bd0166371c2c7809502c2002406b8d0714ba0da41fc899b0a5e13d428987cb0f8a1dd43cf8a6b0e360c8c13e86630446086a07fc0451662067415d82388167058400488cb12c224a44d7847b064e02bc3b5876d0bda178432a86570cb21d3c39589e104d2041c16b80b501661ca407f4175958212f431c8dc704223114640817503520e341858345029e0dcc21c8611081207b20d4c1750c7212f46228ac1085629dc0cec48308121194148868e82eb16240ce4127808a035c4d4812716620c5c31c84bd190231140f4848307160dcc0f24127935e00e40b08009024e23a432c80ae82d30f942d4853d1be21adc2ea89f7063d049e4d48845099a01142088671089610fc4a18985051a0fa41a2854913b227dc03285df1af60e22071c037035102be05783268073035c01c86a701be035c01c87e105fe223475382b911d2196402284b1024e002426680e31bf1049e01c80d7024e0bfc35387e0824f00e406b86a701be00e406b86a70072067c004804501ae223475382b911d212c432c81271352038e0718c86824f223442282411a9605d42008495090a049c49581690b4e0fbc11881db0309100642284eb098220bc02b43ff8c722b0425e8bcb028a371c108830a83cb1024261871e8073079401c844911090f7e491888687a732e4445403983ca00e21cecbc913090e360a2830a807300e406f82c508922e2a0f2c04500721b040f2888d008a1c8c21b438b8d962efa1a2c6cb07d212f427741698c76211449583090cda05a20cdc74d061502e64a28923133900e605c8039033611244c9419b908e236406d834480ff09045ac8671060201fa05cc039017210fc0cd4361860209da0cdc44b1d9102e601c80b9087e066a16ecb93043e0d8213fc359048232ec5a1840f0ef21e6c3288cb9000e06bc6c68c488337002413f82b911d2196416e819b114632e44c7821f0af60d8619289e318c9066e0cd8509130634044bf856b127109fe6b1819b089230da05cc43f0171083610f857b064a1dac3b6874f13c231ac5aa40b9808a00e43918449197202e415c88e915de083205cc0b91ac50836451898f15ce230a05cc19b171500e616780b90072) (ReplayFast.packedGroup 6 0x11344a1404393521afc00489770c36232c3328315132205c40218175130a3aa43168161055a0b2c11b8a1e807b00ac34b803d0e46018c05780db026a22b4156881f0ee21cd40048979195a02e209ac2b108ea049c004889f195a04c6226889a824f15ec64f881e81b70024440888f10e60abc40f87710e6a32b41ef887c815f02bc34b8723195a04ec06d8dd905b1036e06b8e1f0a320b62057c697001228e44b78619145e036c4b6807f888a24da031c03d00c632e44d54063807a018c65c88a880c700f4031807f1082151c2a5854113322504093839a80ff00ac1e9406380121a5c724872317aa151c098403d805622ac465888d135e266c01e8581055a058449489611086002410f832d14321db423a847d08de1d144f089910ade3804021878f015e0b441698717006a079a01ec9af133622ac2c0802b111a0ab40b088cb12c2210c4d4806308ea1a0450c88031002085410e82170eea1ed40ae8eaf0e020b24165879511d219c401e89a30c6e16a429e86b30d7611342218943027e0e7201ec8cb005622ac4d7899b00c622342c08475055a1a0440187751d5e0b2c47481611432085c10e884312c205743808795059220043da87fd0f7a0854004850f09ea01fc0938443048619c44d489770c3e26146ae86390c2604d409f803d0b4e140a09fc4a90d5213541e683dd0bb20e942ac858c826b18e44d486b50d6612a426185a709aa139449541278b0211d41568e2f0d0101fe296850680c726a40048977108a1a5c18a80d7132237e403f8063134616a40c28127026a0dc41f48adf153a015c0f5866d0e9904d62d4863705322e0429289d90c0e083c0cd41278b5218dc42284bd165e31140b4892a80c701fc34b8df9132226a40048977062a035c287806312860fa40938375026a22d424081bd16b9049e31c84bd071631140f540638a1e00244c8837700c501fe0048991135214f42a4894300c70dcc22289851aba2f3201cc3270ed61db43a789e11c0215d433d402b801200e4015866500c500ae01c800900fe227c4568617177a22a4452857300fe22b4004802b0072229444f813b114605ac30b8bbd024e22a209cc2c906020c9c474876d0cb238a2093c61704ae11fc1208b451de2319447488030cb21dd46c6832705920b5203fc039001201fc0938617177a2e4c6c989aa824f25e42c0897081bf207c644892280ff00e4015807f0c7632b41ac80ad1d39028e4a280a3134901fe01c800912f232e4015803900120abc31d831501ae25d46b980df12de2c4430c865900fe23a206fc14901b60dcc63d8975055e18ec08a8619048209fc16e82c9037500e601c8009047625da051c3d50a66172a01cc8ab005626bc157800912ee211431d872708fe187c12080ad11d2325432c87b11336160405186070cde19b4495849b007213d44d18afb035e1abc49686948147040400489770c76184c279803908ce124424d8489024619fc4c88005148a200c0b5855f01961dd419384c7079100e64cd8427069e273c285402b801200e4332802b00c71af45ff849d101d00ae01c86650cee0454004831501ae25dc455871301be018c14f82a111d202b412180a30f621fa4015819680c7037c4c8816b001225dc30d81150cee1c4c465866517fe0b1435f86931352159c40f821f0eda1d1403188e916c22aec4c240df8012045433b87130cca1b045ff40398072049c09c80df11260024466813f016615ec10f8c91162104e6093803902d6002409c815b115a02cc65c8c5b064e23a4454876d0cb227845a688a482b7002434b872302b625e46568dd082b7002409c816b055e0c9c3b689e1016623a432c867b19722e4a09cc2cb016623a2093c0391156232c4d782af001225dc0b584cd01ae049c47482cb0cb20c9c3b689e1151a266a093c0ad055e045418a86710572090c3d88213020a29144cd82c91a5e16041938467193d00e601c8009024e23a409c88bf0276230a09cc1391326228c65c8ae7131d04e600481390276227a09cc009027204ec4bc413980121b1c34b872313da2b9c098412f8332074201cc8cb132226bc455803911d208dc165800900862b9c4d4812f04d22d54132862b130a06845e189a2825f196415787510e9e1d2c4f0876b13e100e6004899112ee124401c815501470ae40514039807223a4102812f0c321a5c10288e9001232e409881390276264c4618ae7114504ee34b87230d8e277a09cc009062a28e445f8d73145e2d844b641318d2e1c8c72489df12e904be004897711962644165823709220c9c3b5874f015a187c5aa8d5d084500e601c8127801202ca088c21f0a2a36cc2e140b38572090c30c8b43168a1f4a01cc8ab135e0abc3388039043e15ec196876d0e8a018e15c82430f6207840828a68808702c405b89851aba297a01cc00912ee1a5c4c88491108a0ae405680430f622764015c10500c500260598009008a2dcc02280b31362186401c802a80c704bc031812c81bf224c15788cc816700ac64b80090272011401586770346002414f81f301bd00ae01580090c3239bc0d1402b805626bc00482050012303c152402b9de200260158045001226c406b813a8013011401589b10c32011401580091b9d00e61628dde801300ac02289b1001226cc2188110801300ac02289b10166262401c89ad125e25a442481270012)) (q (ReplayFast.packedGroup 6 0x21a411cc6a7004d08d62b985350a09088e0b28902843714f449a8afa8183102c0608434841f11d40ad40b98c36301c05c86671295083619e83350312255a102c65f05162b8c07b80f90de507f60c4833c83eb351470641e5862a07ac30b8d0b03ca1b7c68e8d3f03ea34446ec84030c66312c70f8a17085e031463441f598f210ac1ba81f3088225020f9cc790c2e340476841ed81562d6a0f5c3151a9234cc4ba41e99be236f42ee833b175e0fca0f2caad1475077e0528e6a83a319b46ac86b2839f33f465089b5144e0c6460e41cb81ce01f463741bb874600141a3834b083d066e2c181e7075214320ccc009004e25ec4c48b8f1361061632f8c3e82cb05940c241978cb21e1a0c2cd33120105c6057892710a905960b281711165059668e89010d8a34fc368863502ca33cc31a80af10aa110c29c88f882cb02bc0b2885482eb0ae443c41719a7e095c0578855089223dc22188f902d318cc01541659a7e112447b415d991e19fa057c61902e223dc055815d015e059448040af91fa061448280af02e223dc0558619104215cc0b48bd30a5a31e447f84f51a7505760b888f7015605d44108c95030a2414317817111ee277c47e86971a9a15cc0ae87fd0f7a2f4c29680ab0c3210941a78e06830b05c447b80ab192e073c0ba417188223b9430c88f1030a05c448286d3145e10f447c417191fa23c40c28ca7120e02bc0b8865313d60c3468e418591e2111c47d4175875a37f4708824112c505c66538907015e23f431988f90c6223fc21e8c9b11e22f4448041698c6223fc301815d0ffa1ef430c80ab084a0d3c52688fc82bb02bc572815d120e329c47d415d815e19ec340865908ea057446840af912e19dc15980af02bb3a8c43c415b8af60acc3404159988e22020a4c63b06c104fe15b8e7082733284192832702b20c6209ac167055a0cb2098c63b04ee2abc184412785c20a240fa869a82470e541d0858a821319ac3474101872a03fe1d0858c81df02943d740e3817a027407540db93ae28445838b4917be30240d08369059212a464540d9808a22ac36a88968113090404440d596e22d6a066c0d501dd02d602382351aa5028e05682410c3e18ec5ac80a31dd902be1028c851209028e31d824101462d6464a40a3819a0ae414f849b0912124431d8d710482187c08a80b5000a02bc06c83651a02028a05ac63b0482187c05a866d0c2609045ac834c816b119c31d83c719ba2eac4958a951c8e02d43ff8cb9195a1cd40038923121502d633e86810cb2349a051c61f015a1094066812309361224248849d0c7635c41208b5b16b202d41a38005148a352c33680cb00ae184c1ba80a3078a1bac2af86b081b302b430f84070849033630f80ad183102d60268101068d02be3368cd48147131c22f83a11bad018e05580f2807b0b4c617402b8c2e2dc46ec8e1f1b29009e01e80270c7600ac05780b501b232b467f86c717e21af412080db019a028c36286c70d7a18ec34b821f00c60ab41968aa512fa24ec53c898d15b21dac5c9836b13ae2f7409c8c4281b71b1435e86971356392444588a9134225046fb8ad7172611d467740d999fe18ec65683730806320c5e386a50482345c73540a38262228a031c2ad043e207c3b8873500c626742bb80a280c70ab403140cd81b62212057c03d00561a5c004889f11020ab405a86c5147202bc54240b5804e340c01e40af92ea018e23a8126807b00f4031800912ee26144228c950642110c4c84063807a00ac0048977004e0c5406b88450c761c9c30f82c705fa2ac459b8807192a075c2b18c54808706bc6e2403d8056009c01e8043001225dc3938687015d010e455802b004e00244bb803d0086018c4c882411a9621145dc8049001225dc39382bb11d2223431d80b5011a334408987b10196291205ac2ad1352207c3b887350eda1cac10f800912ee186c20181611252210c4cd8577015e119c4a58a4f02ae399407d82e9134502be201823e80c709046a586650c7612f44e1839917e6371a021c665108a2e7411880b90c36090439d80ff12961a242d385d70f6206e4496403d801225dc18a872702120b1a013c03d192e00f401588ab111a010c031899103f2232c0318991019a0ab440f87710e6a1db4535800912ee186c06b84030c72266c2bb8923128602d44d1852f01b224a44b08843015e009a05ac6390806186c1b7890c804f0ab440f87710e6a248c2bb876f0e421db4395876b13ae1d3c10f862b0a5e13d42e589b915d6009a057c00912ee0ab440f87710e6a248c4a1857708061db4395876b13ae1d3c10f81611252258442180b1016a285c5488369134618ac29784f507b2145c575846b015d03360fc852d055a207c3b887350ede1c843b68a6b0e561dac4eb874f043e058400489770c3624a44b08843080618e44cd8577124614542e58aeb1286150c4d1862b09ea165c066802701b30234212834f0a19009e0b082ad01ca134c08f803713e6009c1698c0d0e0d0336315852d016202d450b83d906d211ac28b80d9015f098c13080e3023d018e10f800912ee186c33286c1091e1a3c15d800912ee123c36088cb0cca0c5447483ff19f22612021c00912ee26a44468043062a018c05781f88173186c6f38c92815f1afc30d88450cca18e40668487129633242d38c450bae131453640638a92) (ReplayFast.packedGroup 6 0x139443286190f923adc4be801d00aa25bc772843d127504ee4c584f90a2a186409d8a2f12fa263c2098b5f12760dac2988a0f09ea141c3dc89d70a26163c0f489d3118507a62728865131e186409d8413145e283c5af82571972151c1d682b5045e07a209dcd3f1c92143a04bc2f1027619c404b45178ca2196447482b505e2025c09d44e589ca25bc45e84e512de18646258d288a2b160445144e58a22262c28a89950a2e13e432984e50a330a7c6c645178a2a2654022898f1a7e34ca28ac0d71a1208e447d45118c320ffa287c045132913e64c884f911f6011455284ff8e4627aa27cc4ff09f226444c982c10daa187432485ff0d1a38145ba84e51b2d14263468e050b15140e0a983368a031b5465f44ff93260b044c886d50c3a13ee652868e89f326444c982c1171513de0bb822a89d30dbc06044e594021f221a2c667003e0d142b244d586361b641178587068a175a269c23d04090bce3018611090a06241798438898b086c0148460896f02dc2d044b3880612c60ef8006840318cc6ec8e1f142d01ae19b8201028601ac02b449b9402001a24ac4030642184a13fc9a903ca21aa001c00304fd0b5e00182d6857b000c15e41f3800607ca119c0030465015600180548913000c3eb4131800604c2106c0030419016e001805a8017000c005448780063252113c003044d12160018e5888ff000c72643dd80060f7223bc00314dd11ce0018d5488db000c53941b1800606c2235c00314d90d1e0018346869b000c1a64463800629fa1cfc003073d0d2e001834a8727000c1c94461800628c222fc00313ed0c26001830888bb000c4ec4453800625aa21cc00312cd10de0018af08457000c115443580062c2a219c00312ad015e0018056840b0a9c102402781ae1ec402289310d4e0114013893082130aec084416d8a920fb40b640cf819e10d2218c2c10679109e15a88e8882f143c5f240338a1e00ca008cb3f0021086e10d801080b7143c02d40438086004220acb030021104e4898010881f2a4c008440b90fe0042204c50f1781037606e801088032bec00843ff94ae00421efce650021089e113801087bb391400843db8d2a00421eccc7900210f4e3c28010879320dc00843c788e600421d4cbc900210e96605801087472de4008439d96d600421cdccbd002106c60d8801087332f14008438b95f200421beca91002106b60d6801086eb1474008436f86de00421b9c5ab00210d862d9801086b316bc00843458b4a00420d7c1af00210cfe28f8010864f18dc00843218c7a004218fc63100210c6e29e80108633150400843118a860042183c53f00210bfe29d80108367143c0d942fd8a1e2c3a174c52b00210b76292801085b3148c00840fd8a4e004205ac5210021013e2d48010809b146c00840478a1e140a00fc5010021007628783748037143c1b94019937a0042001c8450006007407e87c9003e1ebc16c8813009e152c4138019088e1f4a00cc04d008e006400d8aa11d29013e02780b485b3000c0228931108a0b6412b8311004d007e07e801d108a011c00f801905ba0ba441342dd81fa0b74419800308821f22177c7b91abd0b7617782dc85d3152c53342dd908a18cc07e804d003e006c4af40fd908a03f4174884b05ba011468c882081fb20cc422801900360bf44108a411ace03f4222882685fb000c4228045194e24c2177cd0910890076177884b008a007441042ef9972211200ec8450a8e007400c8a3e85d3007c00d8b1485c318744e042dd803e006c2fa85fb08690b6640d8359103618d442242d7856e083419b822d12ad094e32c8252857b00b40638b9914ea3962131c41d01e508fe33582b70daa1a3a11dc74f04dd07ce19b81f3067908ce4ab805702060af20f9c23312ad004600888ff107a268c11f8045134e098c11d8ca717a6277c3628e1f00ab02ac30c81f300a908ee00888ff008a269c11d89a284c725cc4d1801111fe01144d3800910d2329c131898c85ab1afc54b428d848a296a130c65f1455094e1548e368277090c3fa407b81f201ea031c02d00c5004600889a71a12268a008c26104a6268409d88a70582269415f8889056a239400888c705be0a344c6820f15523832146c261051a25cc21e89a31ace24fa146c28d1346063403180ab0c3e1b8469089eb0c061094152c37d16b50a36130842b10d2268c2218a7d1ace2632130c98104c2269c4d186190d9228ba130c9810276229c16089a504a6268415a88e50022231c15f8889053e389c16f828d041e1fdc5088b870952268c30c82a104c225ca150cdd91c3e320a146c959124220ec16f857b0cb208dc5728b1f04be1fdc40180f701f203ec3af8a110e920db411e81270f5a1ecc37c845d006e09f611081e684a7348c4d1413b93461864129891b131a04ec4b98d670ea9094e13e813b051904861218e8f05de04841298ddc8533057c08f427d84fa18644d1429181ee0a2a130cc4b04c109f613e8868851b11244b941ff83fe075a13fc33d066e0bd453740118022268a13eca510f3904ee500879c802309fc4c6801112e61cc409d827c802309fc4c686190c6a192436386e10dba269c47f8011134109fe13f89730c323404130427f8c6a32b449f8e97089a21a213ec9a7008a23fa131c4111dca0986223893e84bf0a2c4fe867a847f268c02287228477))) (q (q (ReplayFast.packedGroup 6 0x25dc684897a80bb0a1c1e3852f0c321aac44f85770d2e017410a8335067a0b240a2819b032602cc5d783d517f6152c49b419b80ba085419a82c9113e088430c86ab11020f1c2978577105a244451785a312da22fc11b819b0f721434556893706aa2bb400687650f95066e430874f13ae2d54576825b126d02ce5688a1317cd017632f83c70b2a227c30c86ab11020a9c2978577105a244402e85c50fb61f943ee8a110e9229ac0f081e7033607340e380350a2d01761e385950a5e227c2bb805d0fca170a02ec65f078e165444f86190d5622041538577105a24443a481e103ce07340e383a700ba02cc50885178a2e2f6c6044517878e188c30c882d122228bc2d0896d05922ec435140b38b2a14bc2bb87db0b85025e4bb8971113e25d404b897b016623741548c9b078d02ce4ba809712f625dc4b8889f078e02cc6d18c9a812f16e447b89770c5e145c46e82b5012d17266c683c68a2f16e447b89770c5e145c4ba8971113e36d41e345b992ee011427f45b59246322419445b392f228f4335813f02422bca0ffc243066a0cdc23b87e9028219cc0ff82928b5f11dc19d45ab8482357c20045a9805a093c07945a585f6114c23b818f0679168e230818f0005168619a833702f611da2cfc58b0742128a2ccc2b11665165e0bd818f00ad08ce4bc8a3d05823af20e9c2b70b0e37a434684a30bfa074c119459387d20e1a2c8c3ef00a915662a485588b0b18e425e86b48a9f11ac2ee4367815639aa0f6c3e905fe0dbc2a781ed09e22e7c1b3454f8a72063c0bd854e8747100c190836f085e0bfc1d1458381f2023c08c457f8f021eb22b4c321080615a22bccb970d19134e55c89fb0199003600684d2840b003410241cf801a073a09cc00d027115d600685f08ae300344e2456b801a28d2173c00d05cd1586006859086a300341a84545801a32ca112c00d04490b6e00682da8a370034513438f801a0e3a28ac00d0e2d144e006870e897300343c4446d801a1bfa1e1c00d13a10f0628f8560877f12b4604400d801a2582062c02d031a03c419d80c508ed0ef62368461035631ca183c3eb031e01520f6c36f06fd014e1f4837e801b00344b283bd0a2a186431081ed00a619220f6c307126607b42238948877b0c1c49981ed129212e42238052860f07b44a483bd00a60c1c4dd863308762532183c1ed129200344b283bd00a611c42968545060e25744aa83bf0ae6178450a8c34877b1864517894d097214b42a2830712ba255431483be83db144c1de893303da11044a641ed877a24cc4b086170a26100c22681ed10b90ef64b0800d12ca0f0c1de851b10ba07a4008829f12aa0f045e98cf30a5a25742b983bf0bc2315a1e0c00d12ca258428d885d03d20a7c055861707820f0c30186210e46108c3298dbf08ce1fe228dc5130a36110c4a6451b9dce2582289c51300a700344b085270a42014a289c00d12ca25544b08617097234cc296895d0ae6192400689650c42146c39144b98c9a25821d1c3e909720dbc1d1825906fd014e479805312d10efe006896507860efc1de85128ad30dbc217456389d601b4273456189261a42006c56310ba1584479800d0c3a258436a8c4b171e24cc22589488ac7158447982c10c3a29443b44561801a18744b0804512d21af4517400d929a158400689610a961104499400d92c215844a68aa312d2003452388f28ac325844a6856111e6147c160856310ba063432681bf0679158e479851f0c3a19242ff8af3091e10fc4a445618c3a258402287230a461922281c48f09ce0fa42e680810c061ac203bc5610d1e01dc0a385028ac3120c26d8503099515661f485de8aab12f43584553891e1a3a2a7c05704560dcc2ee4543831a13c209cc2b10271134e15384d280b7016c1e3425f8cb2097a093c65f024d145628a8318812f1b2404b403d850200f211cc0d704710616313818484c3189c13045418dbe2d7a29fc6231361133626686e68a7b13343724193899a064a0cac4cd0329129626684a48947133425144a1899a1282277c4cd0dd50fce26683f287ef13341fb43f1899a0fc2264c4cd0991131e26684c680ab13bc02a44ed89da0152275c4eb00a9139e273805489e313c402a418b831601520c7c18f00a905e60bc805482f705ec02a44b989720152241c48300a9138e27180548903120402a418d831a0152270c4e100a90fbe1f7805489bb137402a43eb87d601521f4c3e900a9136e26d805489af135c02a44bf897e015226fc4df00a913062608054897712ec02a44bd897a01521f2c3e500a9123624680548927124c02a43e187c2015229dc6cb00a9124624880548303060402a4497892e015229cc6e300a9123e24780548a6f1b5c02a452b8d820152293c6e100a914963678054830f061c02a45238da60152290c6c700a9147e36d80548a3b0c841b780fc8a370f041e183bd0ca6317a28ac3c3077e0ef4296854712ba2554289c57309ea1f0a262c5f51a2510662628018846b0d4c20c85ef0469143e190836f19c113e61248e3480ab01544c844e5823a37020cbc237032d104e0c48bf6841b0ad410643b3845e08321d6c24114ea331c242846116ce03aa123c2470291086e0d78aaf08c2086a1b5c3b3075e0e2202ac4e510ca015467d41e98c3204ee52880ab04aa18441a3842480ab18641ff813b0b76) (ReplayFast.packedGroup 6 0x3244548541088e226a064c4710ca615cc33c80c78ffa1ef46ab4089915601bc022872317a6227c2238ee51135021e45580870022226a043c8ab07b2227c18c844700df22ac32685210a4e01ba03cc6191b4901c64558045047222ba037c8af008a225a033c079016e0d0a032c037006a08dc102404385920b7c2138332806700cc145845108aa0572019c7630ebe1c743fb844f0cfd000e0218065006601bc0d580cb136202242cb81b70372266c038800300cd01c6455803300de06ac044859700ca0a7c07480c88007021c64d833b000626a423082bf07de01c2044c0c7011207e4436411d887a250a044c033018e02244d782c10e4e21b406ec44912ed022606589b101ba23a432f824100660ef402c80430a7e01bc0d0884312521ec4455899b00e602240748a8f09ea160416487f70ffa284427e87bd05c62e1c34d850b095616742cd846d0a360d6c37840dd80660bac48e40cb80660bdc032806f0356032c063886d03f200cc17b891c819714942cb833a81930ccc17588e8814735fc12940878a4a14e44d88c9b135101be0198043185626c43d888ab133613d403789770c3e1c9c3c68407053e0ad416088e9135e197c2c080870cfe1ff43de8a210a15021e203861f194501be3d8892d130a031c21f886c80cf26bc16085a28067019c063886d1206090402289b1004e2a6c063886d120600244bb8727008a26c4051861f00861ec4127840700de0b1c5588c55010600cc403406f880e028c120861f0c7619947478613008e0e842af8113051a09c406581d1063a1aea033c0c710da240c02289b1048200244bb87270146187c31d8043048e370c3d8824f058e24b420386650c26011c1d0855f0846123c34384c70d61019602180c710da08540328943010e240c0228009136225dc31d8241036a028c39381311a96370c13b888d053e26a402b82c902c222ac033806f133615dc29781bf0f6224b400e8e7b07050196032808788ee06d406487b080cb240c02289b10c7609040da8dc300ca11ac4d44065842a240c02289b1018e21b41208149001225dc0518727058e22ac31d8277059209ec0218533053e266c2bb8c8d0f62123c04384728087031c43681af023a010c4818045001226c44bb80a3048203743938149058e187c3d8824f010e0f7c4a5842280870194021894280cb04740d7831118e60bd423084771711010e08e81af18e6266c03280430a6a22ac2bb83bb11d204740d782c905ee26c432f87270f6203a4160892d135e300c572832b0fee13cc5088ba307b501964bb81af00c903a615482a70185019621e837b1309010e4d481af048203743d8807d125a019448180451362010c098837080cb26140d7831b023a09046e1846b1336100416483dd1156143410d846105ee0dc4032889d00560e2c60c829f05820cbc4d785df03ea16341dc839481cf10f44bb40c18a920302063c2410082240c02289b10d0600a440c40c38fc226ba060c02d0b25026637880990785029e07d80f70a350246053864101222ca4060834a8123029c061809112c603a474883488187334c05340918122029c06380f1005a00a46698341035606bc02b815300362ed2048c091014f030c053868300523a4a061c2490f49029e02088f9008a262204ec18d01e5010620c80a70082027448540a78c6a06c401682bd0a9632b400e8a60808301040638274808309d41bb80a700820634179818901ce118420c8635087217f45ad8441088e25b2053c275017e00a40e084610f6218d462785fd0871010613a80c308ee03cc0208461049e0cca020c2730bde03cc0538275018611dc05f837707260fc402086b88bdf348c20cce7504e909ce13a841904e609d405f87b10b6f149c4f54419817e106429387b084eb29d424280f1036e00a42308274840b08f410244198676308423b422788b2131a09bc13712ed06c61138419035e04740d8804b0482100404e834105ee0e7c1a685b707b506c612081b08aa7062c0bc805688bb186c2a943098bea1ac435a830908ba08441c643eb83160fac02a44f187d613c2276c21d042e11b21f2c3e909e10e561ca83e509da054c26545eb891e27ea2f4c61d05823b6a0bac5e9056a05d22f4cc6111a1178e15d82c111a116f605283928b47147c2d144e599d621d21ddc1af09c901c603885df077601021d6c2451a3508fe30a823e819f184412280ce80570eb4438802b001225ec498840713621c8c65681de8b47168c2d0402b805616f44d88619158628ca1dec641077916f61d68871089a251c4d883ad10e21c8c30c8cad189637844bd402b875a21c42de897b13621c8c656802b128e11144c445e18b021a022ecc2cb046e2752015c7230055172e30f87230c9116f61d68871001211244d887230c3216e656186488b670f342de8ce6875b0eb44d843898a920fa41c44517835a193a1eec241035e370c1ee450d863606bc1ce43ad8c320eb4772894712f624c475b843d13110eb6055861f090e26c439180d4813b027405f83ac8783186c247868a874f12a41e684e681930bd4064827480bb01744bb435585820f02119c17b097e01520cdc2a9137d025e27583af00a9017602e8d2311ee011465c897a80bb16e447b809712f20b0402e88dd0b6607fa02ec19b0b7223dc04b823312f20b044bb897500ba25c20cdc5b911ee)) (q (ReplayFast.packedGroup 6 0x27e04f80c90d01027e1ec83f1000e185c3fb87ff14221cd41ca8cf5013e02a6625893c813f0f6402083f1003a027c49c403f8082119c23a8439002202a40bf8d1508d2104c477803f025507462ca86230ca615cc27a852f089e14143dc87bd14221ff43ef869903a219e2227c5730ca60d3c21c84d10cf110e623384750842073e054801082731dbc3fe8e4b136a073c1698138884f1244008441f8e923bd20c3c18700210f0630c83bf8a4e28ba0f9c18f0b2103a629c81f301d10e5632983be85e70abc2f042e38a560f0211cc0ab07290046008888c8213187408441ef8cc21fca0cec62f0a4219220bac2110aa500460088879008a224411c884d0e4607bc008887902ea01144488239109a22042238ee510f905d60088879008a2244391852113d500460088527078e221c1f8888b05c600440378577033a149c556887d062a16dc319888315da1f145358b2b02e906761f8888b0022149c556887d05c621dc44887230ce20bc42c289df05e6220a008c31507e2222c171801110fa111c0bac88102ea1542008c0110c320fc44458887083e15cc2a583771d92273444886530b2a31640ce8808883f152c523888e883317f441443f78a2a15d20f9c433031e07ca1fac43d130d0fc66918cb90b760594022802a87670ad41d943ef90de00244bc43dd90b6002449b416d85fa070a083c1071af605b203ac0750e310f6e20e8cde84db355c13687b9042a284460b833487a322cc45f800910a10eee47886d512890b96172897085af0d7416b43b597d223a21cac0a5004d0dee2de87fa86830014013c02710b10b961a088fc84ff15cc30c864d0c9214b4310831f0b2a3674172423f848a1e6a106c6390aa9001e00389a883ff154c2d441eb856a083411f81fe83cb0fd402a413d85820e52003c619027a24041bd823910d618bc5938007147625d2003c13d06f6240411c886b03ca3adc00341e5827a0dec0f285210876260a0f2c13d1b4a0dea09ec1e50c3207ac293813c83d707940f5886b08223b941da81e483d7079406b83bb0c3204f65178aad027907960f581e511d20ad424d41e583d60794464804110d60f444c18635195a11144a041e583d60c540f287231a9a277a0f2c23703d60f444c182df04fe07941ed83ef16aa096c221852707ba277a1f7c2df07a2260c3a9880b1c1a149c4ef8aad07bb180c25843db93560b0424d43d18c2e312c25943bd80aa0ebe27583af07e90eee4d4861910d600244808527087e260c62583b5888e25021d3c7c7160d0e9619084e9005a0c44231439d8cb61bda03ec0f100fa03ca187c2bb048618740848e050d1a116c1878e46872b14941ca438b871621b21cac5a50b410e4e11b878687170e2c42a8045192e21c21c5c5230582185427d85230c2a123c4308a2f10c610f4556885a870b10f442d419b833601ba077c61f01de095218ec3e906390e0e47481751be90df616f86a286f726b4022816483eb0b7c15481f486b70fa42a1414d8c1a0df40a68cc486971a342fa839c8693120c249892a868700141a443418012219a0c4c6330e46011447c409f8a960e140168363070e0fdc0c48deb013e104a197c0af10a90cae1f4853b09cd0c762a9805485eb08dc16f8ae285d711c433c42e58ca61ff43ef880b0cf2170434c8467074d081e23a81671431080e19b833d175e053c101805683ab082c0ea820705b10b8e443888d0c320b8c44782e50a4e2ab4517887d11060bac179c43d11010bae556887d078e277c2a88723053e247a172c2e3111e1964443888d05ca154414f8c3905d6224436485c885d719642a8829f169a1fdc50889d705d60b2416f8875048218d405d42eb8146383418c8dd911050b9630c8881088e10ec76442e3911a0c5436a8c1b0aa201742f4884d0daa2ab4225887c85af13d41a983570ac107ee33582bb08b907de0fd81f6857b14444d7427b848a0e7a13ac22115d1017e2ca80170f061ddc13a8ad10b86017c1e8851505ca151213ac56d0afa31c466584b884e735bc02e4271889a21b2123c003119508fe11684328437181c00f8508840b06b45c241d1899e17020e0c2b503fd06fe39c846c8363186c22e86910c12199c1da841e835f100c57e415d8162331a0a4c477037a038a098c2c10c3a3062074c539066e03a419a406b80d60cd2074c17b0455036629c85588177100405d82768197121c23940898c3e01c62438b5a80df01bc03888ab0c321134221889b18962282043c617074901c645580710a4e1934043854b1135021e45580710a4e01bc04386490c6622ea043c619115501c60378071112d01e611f85e70772167a037c84f1156021c037852d0a8e152c454889b114a022445780790a4235d43218447113e03240558447113e15cc27a8beb0806110445040c9853e07a2044c087115601bc45284f50a96226c2a388a91c3e14b40228595112e02240c685271476227c74080c9115a15cc3298c77013608545a340c98082224c31184f50c2a0b5c5178895114208dc32f83fb0be502062478080811322a42ca862311360f5474586330a0222b42b984470ca6227c66b8c5e80df22ac0378aa3115e0364326406f915601bc04388ad114a022444b8041112618ac68488af0ca6032444f864d1bb2317436f88a11d1622a4256802d0ae616542978c5f079a0e1a064cd09115e) (ReplayFast.packedGroup 6 0x45608a82c6832704540c94195822a0652251c115094504a608a84a482270454089410f822a043a008c129002104b60968010892f125c008417382e60042092c1250021060e0c1801082fb05f4008417f82fe004224ec49d00210b16162801085870b0c00842bf857e0042050c0a10021040e0818010820b041400844bb8d2e14f225cc69709990c4e34b831289671a5c26444b18d2e132a015c6bb005512b6358802a89571ad4015449b8d6600aa24ac6b700551246260802a8917149401544838a4200aa1acc359005511fe2d8802a86070c0c0154305860a00aa17dc2fb00550be617c802a88d3130c015436186c200aa178c2f100550bde17b802a88c316b4015445d8b4e00aa027c04f00550c06180802a88b71b3401544558d7e00aa229c6c30055114635e802a889f1b240154327864e00aa21cc66f0055104e336802a880f18e401543a38c7600aa15bc6710055029e15380a6813f0aa404f4077855201da118c5bf0b65074e0e9813c820f08c408340338cae00ca032c2a700c9048615b812081ab185c06a42078562081a02dc66b00b5086e2fc821a85470a042ec429185460a42133c23704cd07b61d181ec82b7056c39140cf8c0a033a200c40708e5077e20381de833301140cc43f787e2301a1bdc61f06f5092e33a824a81b308bc06c43ef8636145a05cc3f1017106761f888aa807f067401f43e18c3617aa1a2c58706890f6664b803e83e307c42e343cb848210021dec2e31add0e961f88cc886b7067c1ad43959a1600fa1c8c2e311ed0d6e493890283df0fc408e41e786222e120f0c13d000d01ce09e89a90aee18842fa8903043e1f8c75a829f05760044474823705961ec42f5897707f6355c3dc87c10ebe07bc3a4884312521ec40f381e100e600d401d80370392029c3318570859b250c1f8894085230b34148435590860fc441f4347897600aa198c86d07e221aa195c92907e2249213cc52b005501ae1208c7300d609e2029c4f50fda141c28589430a5a0d3c029430983960d6a133c2cb04cd0ae615c801085c70114015897100de25dc1f8897500ba2a14290830905c624da184c977008a115a171c2af0aee248c29a87bb0fb90b5625e802a857b1e6c0ed8a50854b08bc29c81e88533182c5b2400d846e019414c800c851f0e944c241ed8a7207b213fc3ed1cb505360a6849484e70aa447440bf817e1e6a136c48b002108361a38487084903a615a80e88377139c1f081bb0fd508261f7890483a30ad419b41cb87e216ec29c80db1bf104f629b813d0cd2120c57982088287050c0e58ab901a504f61f881d1027a036c0154209827a00ac101c3f101b507de2a9847e83e7011447e41d18a6e07442c3866705c107a60c6833c83a30fc466483551255029e1448cb5038e029a09ec13d03e6074424981e883a307441f8892b03e6199429b84bb090613ac2b1830905a907ce332853707e2332425d84830a060cac27389771286173421e81f683a3169c29b81d10d6e080c0f984528407199429b81d10b4e161c17186b70af21ac43008565051e01740fb82090c760e3402a83e9087a27ba0e8c5870b4e07420fbc5370cca08341f8898483a307440f4c61d05a907462c385370982135c23585da83030dcc302860f035a0c6c16c40db808a240a056c0ad0021027e2bd8b1f05be12b40518527063e277a03cc82b06fd01de32c87630ffa0a24145867f038e03ec07b83f680d3342401f405f88e21a0201fc3f1000e00ac022805f007e1b54057403f80be00fc30a839a807f017c30a802b008a035c01f852300f20cbc16085b7078228cc0c6807704062e84034407980be00fc291802b008a035c0f5832e807f00ac04f805f007e104402280db0cbe23a41f880d7065e3a8c03c40db808a035c037832f058215dc36a826c80bf027c01f805f005503260c0801080bf011406b806f065e15dc02f85270b6e0f0418f80c9130e2ab41c889448193149c13f405f88223b9403785770192194c17587ff0e6a1fdc21d84470c3224e4319864b0a5a0c6449c8825121228444eb862309ea036c5a48bdf03ee017c45c40c980de15dc2088ee5128a0f5415e80b38b2a1bb204fc03f013e1044772409f87e2001c0158045015e027c18f80b30b6d027e015809f016600fc022801b11fa290c2938a7b0c6628bc2fd80c8805300a403e8dea8193194c21784a9097e302423b8809067a278414f80c90cf501a6293818d0c6618d41f883bd00aa01240348cda816718641ff803f013e00ac095893d01920f2a04fc133133a027c05986d5145e378a059c02b008a02ba04fc99d0a4604cc01f8a2f14f502764a28441130d0216477829b0526053c042403f807e00ac0228273007e00ac1f8800703a2011406b806f065e07a4055809f013a0b0447482bd0082121c466899d03ba0b7c2bb852f01e602cc19883d5155a25120e8c6150c2e25e201fc02b008a02bc01f809d8a4e193430c805d13be02ac301809d054a1312095c3f1000d00fe1f8812b007e001a0adc04511e211040c4403f805601141ec803f03a223f2095c05d0cee0fc4266812b02b623a430c82b51d79056e01580450256352433b83f1099a18640378ebd0082144415f88bf0b2a00440c284751552056a095c67707e200fc266409f856a07a201fc3f10056001c1ec81d1007e027c064c57b00dd)))) (q (q (q (ReplayFast.packedGroup 6 0x114099806f13360fc44cc821f0152219c04888c519f223a415b842b033e075418a82e50e46076c05f82bb03f60c3c0848201060a089c14184ac817f02dc156816107e2266410f832d0ee21cd4391899d1726191429681110b1e126c1648038815301bc4cd80450e46076c099803f015225fc0f98315088212e449e40a9807e0fc44cc821f0e4628bc32584510a5a26745c9820f0ffe1cd45c880a88123076c05f897f0122266c022831510ce0b945c78483089a02a205fc99b008a1c8c18a80bf10ce0b94221848313bd02fe4cd83f11332011439181db026601bc01f80bf0eda2784107899d03e711444f540bf933601bc1f88999043e076c09982ad007e059c19482c9133602fc5054133862a07cc172820d026601144cd83a304cf32b404441338f3607cc433819f118a0c54172861f047e0834037813304aa314c15c88e3046e0b2c4cd8169025625fc10f8b1316a907ce18a820d03e6099c24380d51335099e18a820d047e04cc33b82e31336076c01f84b9088e24f2099c99d02660b1412a41f3862a07cc391899a841b004c05682e4840b0c9c015419d864e013c15280b90339075606b8245004d074e0038199043e33e20e5c007133614d44a141a7809e126a0cec04f08b6126a078c2f709160cea077c2050909039e15a8da8819b02ac01683e10199036e11c8e9e814b0b7c053408585aa101c256406785aa101c4ff4033877204f41f885bb0396074c495855b0aae157406d80a50066019c077894301ce12b426d82d5130a03c41f88977094e09fc15c8013010a03b2073c3f101de250c06d85bb080e261407380f19476111419840ef87e2072c1dc81d31256155c06d803307d203c4077849481e30c1426140ef8922130a033c3a301dd00ce47481d507d2159c233813d07e226bc0e9899b033a029448182af0cb219fc40187750fee1d3c06d83b91256155c2ad81cb108603c42dd80030a9209cc26188cb0bba13d402884910c5608dc1658267042a065c18e803304d2069c191833104fe019c2b541d58ace119c09e83f1135e074c4cd819d014a240c15786590cfe1ff43de80db077224ac2ab855b0396250c3f6827281b70fc405280da83a70e840ea40ff83a60bfa052c0a50a720ee409e822f03be03fc25340a583a6083405282ff011108361cf81d4800b1204055861f000a083213fc3f10b760cc4004890283a7155c0ea40f1877204f407885570b1903c607881d482a3120449540f183a60ee409e83f1074203c416e8539045e077c0a884a683bf061c15f833c82a3074c15081df073d03c61dc81d305420e8409e80f102a20322078c3b90742074c15080f10b9e174413f83f100aa036c4a182d51476261421e839084ff04f413f42a585f60be402b40f183a60a841d083b9027a03c413fc2a503df0afc0a8ca3b094d03c60e581d305420fc407884d7073e077c40b839103de2612078c27f0bba11ac02a8151037a03c2150c3f10a920bfc16e82a105e90bfe2a483e90a7228da17ac02d17660f6c1c442dd86b621b213fc17904fd0a860bc84e304ff13842a7427386360c9c256849b09ae054c2a741d5827a0ee42c641d387e2000a0e7c3a305ee12aa083c985087e0cc205cc3270c0e10e42098343016901e613989ae80331b6400c83270bca013c24d84ad05f60be4115805700f22bcc17084590b0e0d0c002834d098101e62c483e70bb5006616081cf0cd21b64170807900321b64117833d066a051417f81070bba0de41f780b8820f0dcc1ba8aaf00ad02e61f685d31506015a03cc61d00f21b6405c8019035a074c083805683a708bc36c81d3028a10c20e9c22f0db20cd203cc1cf0db219a434680b900320bfc16e85cd00f1073e00c82ff0db20a840e981d5039d03f62fc85f501f9075633385871c5610520e9c0b900320bfc36c82f506ea0cfc0268c290686199c2c3834504fe074c0ea42f58542006417f86d905ea073e00283e30b12073a17ac6670b0e0d2a150c3f10f6102e636c80b88403186c65b41318db20b0405c412785be1d7c508812705ea08f40c281cd0dde1f42017c2c11649006610086690db208bc1608af305c210c40988335005e0514090801907de0c4a0c0c17f067904c611786d9058204c4747843114aa0cd40c081450625080626a83f112561b6416085890762073e18d878a8313101c16a8a0482e3073c213842282cb120453140ef8602126a057c4c9072202bc5b881df0f5d02be47e84c907221814077829f0e4614440578905193605920adc253041e02b41c140af815e0a8426483910c2e05c4291818906ee144400d844102b623e41008d94831323c4264839102e2148c19780af05420624100825b16e222cc5f48605096505c60b88aad11e105c647e832f015e0a84264839102ca0ddc1e3801b099a23e42208aed03f61f2c68188d10eae22cc0b884b6899b185c3198d031b2912ce2f180ee854313241c88bd70b95080626483910c2e3404478844111f20a8410081511dc212ca174c01f06b212b417482d506e1131616a84c5158617ec3268e1f085d12e601f83f1164e2ab425c8722831306245b844c989920cbc5b8843f0311028e16f80a289971c8c16a842e89930cbc22588f0898b1c8c2dc44c388d61ab2260c31b016912f6230849a894b11742ed42c787d20f942a484e7028e0d1c2358b6f04b1) (ReplayFast.packedGroup 6 0x3440e783c9092a0cec209841680e31c8c2458071165a12aa038c31503fa06ac09f807f010a01c203fc2a5062a07f40144053800a124423b805301a203c2029c00500a601fc06682d5092203944c2810b087e25dc1a382870226035c06980c08217001424884770916061c15f833881cb122c0e088e8819b122c27f407f80a6035c24882d501a6001423b834709160bc403f808503be044c21f897701830a343d84085827e06ac00e407f930a04fc0d5807192da112c49c40538922001424580530b5e063427f886c80a7001416a849100e20a94014c18f0052014c431407189160bdc06885ae80a7063c014886d027e06ac1c28860807f12340dd4039839a029a01ac32708260d6424d403380561234240892b08260d64042402b85aa06240a184ea80430bc40e8401d887e01fa002c02b003a02bc015800500de04f413c802107160a0c14081d303f623a2010c2570056001430d848f015606bc0668070800b00ac002801d807e091a002c06f000a00ac057809104ae00fc43689af05ba1604157801d085606646fc821f0182058450c84670911007612b8005005602bc037803f05ba26bc4368985006a0b8c057802b00de0244002803f10da26bc12b82dd130a00d4003861f007204742a483e900a60074010837f059623a401985d50ab2117423582e504b2124420d841d0216208a029c3e9019204bc10a8cf911d100861f4854910da05844c280b7055e160400e8387004203943e08052806700cc16340e587d215243ba87030646039410a808d0ab217742ab82e4825f0adc1f48327009e03241068273095a10d41f2411d807e26144368111888a250a01cc02b007e030201ac0b70c5a0abc0488581108624a4573821f018204e40b087530072286419682d105a611f4237876d0e8a27842b7867b0a360e3c2f680350e8209ac09781e28183109c039c4010f6100fe24185ca800b00ac01f861f01563ae42438423084a05c40ee800504c604542a984e303c900fe30b803e805700ac057839100120e2c06082790bca000c0398b2505760442039c02b015e0e44004838b0182000c03782790bca19dc048898503462c9408e882b02ea053c0f98073035107ce0578391001200ac0ff838a80e7232c13c85e500e612b410884aa82eb00b4060800309220c2c26e82a10aa600b4060831102ea06b422f81c28353047401580af072200241c580c10006232c09e800700de2c9415d88e9059619dc13b82ad043e02440f9814f02f20c8c0aa85a882f315dc0d4414f818209e42f2832702ea12b415e8179029d07ce0578391001200ac1c5811d005a030400188cb027a001c0378985164a0aec47482cb046e19dc13b82ad0c5a087c248830b02aa0c8c3b5874f04d202c4538411d805602bc1c880090716030408e898482eb0c9c13c85e50956126c24882bc82230bd40ba40c18c2a00fa015c0af072200ac004886d090613fa015c39100de00ac20382d517520c043d8402b80560894001402b805608944d7402b8056001c09582e311aa0b341f481f30182130c00e804e8193013c18d85dc805702bc15780910b02087c112898511960fec064847b05e610f43fb88030ffa250c3d187750f7a00b412e831d02aa154c56d832911d20b2415b802b0a5a14bc56e82048057024417987ff0e6a1ff43de821f055e16045ab81110b1e00ac19384f5003a08c218ec225061f39cc5d9425d805a18b425484910616055426e8a19065209742168369070e0e04296877306210c2e0168cd91741032611280c900262ecc08e412d857204b408287b08317062c2c8420187d208042ac4301890600fc32685fb1c3e132a0f2c4db060611fc24a4175827a09e42f2840705aa05d404284ab092608441c689c903c90bd620382d5010a12ac108838d0616053e0a78ba085d303240098bb285cb05941a08259091a1082171c4831bf100162468004857b0d841ac855300ae0d2427842a1803a0e020f9c05103e505d613c85e505aa0214275817509550a661c5886e8507179413c8497049318741244277834608944d785e504f2125c124c2c50d1d08fe193841305d102be0578902844b186401f41358ede1ff409a8eaf043a0892106c2b7060612f20d5c5271559034617b848b00820e8c0bd8597035629d413b82990492073c16a80d0840300cc27341fd8e4613120f9c4910639040e0818476827f122c2e541218cd235f2084c66b0212048409f41b1845607f2099c22f03bd02fe22d82bf02fe0cdc19e82fb04550246048899a80d70bdc1d1806a8153063c655409f845a0a92048c3f100de02a44ce89990c32024447e8133056a238c05f839510ce06c41df852713be25fc6818723013e23120d8c44d127a312c6cf40bf812223f44b880bf089201a443340bf8c32024447e83bf007e02fc4bf41338f36024447e82bd10ce1864500897108920efc21f897e8153024447e82c1015228043cd40a9812223f436a81b110ce04cc054805d03b617fc661844b1279076e36a82c10c320fc4579868d1c0a048e09184a28363024447e82c1057904ce11f809111fa362c52940a9812223f430c83bf12fe1b5416080a900ba00fc05fc43f10cd02a61f8848f03610246037899b07e2266410f804502660ab404880a910ce05840cf832d0eda27840ed80bf0331076e1f8899908a2120c107899c817f)) (q (ReplayFast.packedGroup 6 0x241c8803f11d23a3c005803310da002411c8390807f21b41238281055a207c3b68a6b03aa002410f85770c3a059c5b08d5d130a101c11c8ab9084a252c1a7852907bd00ce39184511985009e09580330662091c14080848017004403782ad000a059c0488027043e017c005839101560f647478247128623a416585b48017017c0378027012218742f28011000a019c39184510736191c02d88e9088e00fc45c8241037213e40054067888e250a02fc06f004e087c00280910aee187400882ad02ce00b402f83910156006c1ec848700c63a5c2698bcf1d1e091c212868712960654474834f13920b2c01a83290a5e279a02fc09108223b941238ebf057623a401f80579d0a0a3a01fc21f02ce0ab416581790651009e003812b004e00fc1c880ab090e015c23581bd1d7e1ec412680e3017a0504045403f804e0b342238004804f001c00285e5006604ac0018ebf057600fc008805f045211ac17e8027017a1ec202fc549005a000c0b687b1009601440ca807c80af02ac0028007006604ac0018ebf0576187402b8589074a0d9458440578bca1a2c0908057129601244e4845d00cd015e2f2868b0932252c1f984a480a72b540b6403f864e0c6c027803f095a27240a9846b00ae03246f881ad03ce0fca013c02d0a92070c235824f0f6209340718141028e0514045860309550046008806f000a02bc029805f004e00241c8849d0195009e1628b25004e350202fc2c5015e024400d8ebf07221bf403b401180de001404880af0022001c09589af048e000c2c082af00be09fc19882dd072207540b580ad0c3e01cc47482b705721ec424381050fde01c414b8407060a034a039c2cb0cb2052a038c2b7020a184c14b829b06063b1a02fc0050022004c02f861f0036121c51d8063024a108a02fc12b00260e4422382cd005a1ec47428e4f130900c600987b11d7217dc2fe810d020a106414d83050606075c02b839702fa12840964011815e01bc00280910022091c391803100be02b4133405f843e15dc1c883d104120abc02f844710061ff41ee87750f7a096c67182c90b5500c600882470c3202bc002806f0122004c25c803100e20e4403982b911d201fc37e894480ff1864223865911723634205407399763b62008c0af00de024400285bb04ae0044039807f09de21b416e80858886066203fc61f015a095c3918169195a036c03f82b911d20214437898702d60a8a042c2570aee10a457387ff033e1cd4491885a80ff35040ea825480e70044056806f012215dc057800500360ae447482cb006226bc0cd86590ffe321c39a815512462ecc4a14031815a121c39180d48037187c09d4011815e01bc10f80910aee00141c88009002221bc43682af00be111c40183dd0eea1d2412d8325163a0b244748ef5003500461c880af00de087c002801300220ae44748031135e11c42238adb128605545d9403180e2024430c8ee50dfa251432c8d8d07fd004603780af002601c40488391043e15dc00286fd00e623a4165823700ee26bc238865904be2b6c54380f502aa00c400840778c323b945654073856e090c6fa85f50346002c02f81051006107c14d4071853e0abc0b781a31be9019e24d8495080e131a02cc47505621a0202ace050d1a048c3474053858a18742f2803304921a3413683a5000d00fe19381a6804f0284013403388a211544d4402b829a07e2014c4f309ea0c9c309401b856e090c15c8294800b001400d82c1091602a415285e509160cdc02c84950936136c55940218d1a38140c8401b800a006c4d7831503fa06ac4a2813f07ea25e200dc00509160244029807100361254010803300b200ac4c2806f056a16044748659087e25dc30f80670052001c02a817b0b2e11fc039803f125501ce21c8481080a0594206810f08c90156245849500b20a7c2c7833b012e13ac02a821508ce12041e6867f12561ffc01a87350a5e1712033c111130900ae019802101ae006c048800500a601c4001848b080e12ac2fb86090ca20adc21c841311d224ac155806f0b0200ac4bb847b089619fc4a187fd0f7a10bc014836f1aae001a015c48d0055016619b833502f610da019c01b000a122c0c382bf066d00a611782008043006c048800500a601c4123848b10da063419b85af053e01bc2c08029130a0afc01088e9006625dc05580630c3e025c275816503dd00ce32c862d07f611ec33f87f7032e13d41938035095610e404b892a8053063419d822f161a08cc06283ae80370244002805300e2091c421892909160b2417882fb054a23a423b80590cb208dc014801b130a02dc31680a9053e077c0378581087e25dc019826f034201cc233848d00ee19fc0a887bd0fee15343af80a7060e250c11f84f50a6232c201cc2890516071c0f880f7037d00ce32c87510ea61d2c03b828908fa00e200dc0d700b223a40388003048e210c494848b01520a7c042806f00f625dc30f8067060e006c019407b8b0208dc32c809508f619fc3fb880310021d7c03d872f05120a2c0ab81c9039a071c1e180a70a26045c1ab86ef01c21bd2014c005054a014c038800310da01fc01440858916077a03fc091000a014c03882a509160fac4a182fb08ee07a414f82f111d2196417c81f70316158c04680071c1e119c33f87fd0f421ef411a813680e3122c1f8807105ee) (ReplayFast.packedGroup 6 0x91c005801300120acc00284750ca619f43fb8a1107e2011411180191ce6006c019897680370fc400280450446004c004800b056611d4329867d0fee284400c843b051e111c1664019800a02442c083f1003225dc39382b511d207d41308985095218fa00cc3f1012210ec6b48985128600b43d88e731c9d004e1f880d7000a0114017822280170fc4002804504460afc0bf800b000a194c048858107e20104117801b1bde091c021897705d6111c3fb8943142215240168ab700a60a3a005c005008a088c15f8ebf00110016002806e801326bc1f889aa800b00640058009000a004c00f8031089e009a018c3c7004f000c436844d12861124013402b846e00e4137402792ee187c4368443130a35742b484690a1e109423983630251007e0058009006a035c0048315000a002c00c801f000e00c4142875d0efe1d6c00980910aee0f1c0f58843048e26bc53288e9041e009c32c82370fee1ffc4bb875f0e6a02ac01b8943039600ac1ea827518ae086416d8ba7096900c6004800b006200d6227802712ee02ac019c487006e0d9a018c0130122007c0038577001200640058005078e07ac4218247135e2994474820f0cb21fdc3ff874f0ebe1cd40138977015600dc4a181cb00560f5462b8275042a163c0188035067607641cc8484806308dc16482a5007205741324027800a002c22389430622009a009c009000a00cc2278013006221b201dc60b0bee2e6c12a40318066113c15f80218e4e0372009c0090066113c00c89af003e001c00282bf0e4e25dc2238943048e002c0bf828f002600c4016862d0f6203ac47481490162094c11b81e706661fdc0d082c90475007e004801900160c9c00283f108b6013c18d822f0bae37c42ee8101017216340ce806d095a007c024833d098e09441d687b08033002c1938009000a114c2f2861d05c22bcc16080190772086c010858b093612b417d8227075a0e7a01bc02d06222ecc5e7847701dd009e0168005082210ec4c2836f14c1002e0138009000a02440058007007600dc22789af0f7e083a01bc03700760a9c27f8db9135d00ee15f8033089e26bc6db88e9056e0bc41094033857e00cc1168477054a05cc19b400b8012116c005803791d20bc40e0400b804e0fc44d780050012116c117803308ea002c2dd83310566091c31580910b0213d432c867f0fee1ff40cb87bd07f211244bb80370872104c495803b0a920f8c1bd85de806f0fc40488005001213d400585bb0662009c4d7824708b608bc019844912ee0acc23a85810cb219fc31587f7032e0fe401b403b8fda250a01bc61f0012116c117803307e200142218985080e28a43098047072e0e8409480ca80670afc19a833d03060a92013c5e500120b04229861d1c0a0b840028029004e002422982c100d600141f88131045e017419a82a505f20bf4557806680530b0430e8e0505c200442c5802904f62952014c0a1073d004634683f704da0e92005c091000a002400580110052001c019803b089e111c4bb861f015600da01dc1eb11d200ec5328db9135e068c1ca8a2f07ea017201dc17f057e0cdc04f833c8067250c22784fe805316ec1f8845b017e0ecc16689af056611d447485810cb238bc33f401180120b04229803300520042019c033066a13dc19b403792ee250c2208d5d16b500ce17d81b1054900a6004800508a6179430e82e115e60b041dc802780aa28041cf858a8017024400580070aee00140048029004e035c01789af018e083a005c005001200b4020822f08b61524005805302da05dc19a84610bae37c424a840905820944080858d098e104c1cf8407075900a6016817f002603ca013c44f155900460bf845305860cdc04f8180801708bc22d854900a60cea004c0af002201bc156800502ce0244004800b005215dc10f802b004e00cc1c8803700b211d410388030ffe1dd439a832912460b2442d819f079613d4297823919d900de6e8886e804f009c2888577088e25143df8058805716ec0e58943135e0f54682402982560b3413882cd088e009e51d839080170024008800500de024400580270aee087c22b824710da26bc1408206804f0ddc1568167000e04ac1958355066209fc1238003135e07541ad83910b02016423a820700e604d430f88030ffe085c10e88e90f7a1dd439782b70b3200f4164846d0a2600ac3bd84f5004e046c08f80f50126023c14e8c630de207140d28710804f00dc01d835f0a15002e004801100de0014048800b0aee009c1c880ab0036187c24381150972109415b8243135e0d3c0148d8100b1009e037800b000a02442bb80090022104477289af00b21ff43de8d5f08760a3a005c02d00120044002800702561524001800b072202ac00d861f00c6134c5e78115032a0dac23582b7155e0f14094803f08c6013419f824a80170014048806f001204ac4d7858100220164401872f0fee1d7c23a824706aa0cac0b384111ce6002c47482b700ae001c0168027007f090c0958003000e152401681c302da014c3d881b30096014414e8195010603aa013cbcf08d5002e156865915b608dc1658289158e0a4410b821d039203e404c84ec8013004403782ad000a024430e800b004e002401f872308a2192201fc24710da250c14080de8067104422383dc801301bc00280110016009c048803310da))) (q (q (ReplayFast.packedGroup 6 0x317c508821904420aa425782e717bd003e003861907fe0004004800b088e001c30c8005008a0084051820f0051002e001800b126d003645c8635048202ec1648bdf07fd002e04880010aee0014004865305d6001c30c802107fd00260028045015e001c00180090a4e002c4ef86030bfe02240408daa8017001c00482250532006c2258007000a01140578009044a0a641e08003003a24e2004c0070c320ffc0028045015e000c003800900160004048857719ea00343ed8b8f080618cc36a8bbb01ce3a82006c00b088202741608a010f49002e4a282c11402242a004c005000e186402280030036002c1dd8009146622e2005c001000e18641ea83ff012200042bb80b3000900260038619000a01140578003128a24241dd8937078e002c47481090381001e0008005001202440038003128616ec0e58843008a02bc2bb82470c4e187c393802f053e0ad457288e90fee1ff416f82370ebe28443de825f047a0e7407c80fb06a2381a004c007135e00140228017015d001e04880010006250c4bb8007000a194c00482b306190026001894312ee001402280af0012112c4364009888e061c00f4007935e0244001894312ee0d4c00085bb0396210c4948005008a02bc2bb8247001a147c00482c1000e02a42d084330592279447487630cbe08dc15380650512073400780a502be088401283d700c1003e23c83cf075500360018943000a0114057844d000d000e001800d0022003c04340118006001402280af0356001402280af001a000c1ca86170a96096c6258a471a02039c4c3886f076a2332006c003001a1444007c0050ca60004048801105663632006c003000a011405781ab000a000c0088045015e068c0348c4b0a9600344bc8d5110dd003659e81da80170244000800505be0e9c00a80128007000c00580050ca60004048801105662d3440187490fee28443af874f108624a402280af0aee091c313800d005a0c443938031056a21b447482df00ca003c4c280b704fa00aa006c2470006002c00286530002024400882b3169a0114057857700421c9c15a88e9163e07d425485691309000e008800b12ee11ec0028653000202441598b4d10061cbc3fb8a11108624a402280af048e000c3138019005a0c44018886d012a10fc4c2836f019e003447482b5001e0b240118477097e0f4c2078a0704160a4a011c045015e0ad416485a10642010c0aa859709be0464176842f01ea18246ee400f8ca62e1c34d84a90b1e103a006c09508f60014329800101220acc5a688030e5e1fdc3af87fd05be003403d806506ba008c0074031831a0c3a016c0050ca600046c68090803325dc00580050ca60004048801105662d3421d802108920a3c436400b935e001402280af0016005e1608726801700144d78045015e00042dd89770c3a0b0400384490a3e1684164810911d2002c10d8033062d002e0088247062e024415380010aee0ddc215800b0f72355a005c09109ea00142ca82370cbe189c3af89d71422002c1458b490d460ff407b80170afe0db2009c091000214bc27a8237000a197c313857717ce0e9c04d8809101a069438d873305ad00460028045015e004c0d58011000a011405782bf0026061c00c824700060ba4436803b005a0c4401785f90bfa17d42fd803111d200cc5cd87b1020a022c5a8829680670c441b7851d036e2982018c0050c4e0004329825305be1fdc3a78a110d36163c16c83a90342261405b8d3c805f0afc167402d800a011405782bf0002194c05188e90486009c5088bdf0592010c0818296804f02441778000802700040028019008a02bc00980270c2e0afc0568c190706021c05184e4804f004c00c86191896009c288402982b20e0a013c001000a194c0488595004e25b46b08c58804f024400080050ca615dc01082ea8027004c008c005008a00440574013800a011405782bf012200042bb80190ca625dc17587f7142216ec33b84bb048e0084188843b130a0dbc5cd87b1048a09542fc80fd075206d42c78013030a23a2010c7fd0f7a00046af809080370ef402e40198186001402280af03460afc2a58019000a011405786d5167a00a200cca2d1b1e0952004c9af173628a452a4007805e26ba000c00700020fc4004897707e21e340444011857e1c9a004c001059a112c00d400180320fc400089770c3e0042000c00107d2006429c801b01ae0fc400280090ca602442c08021056611ec083867f03da08cc3fb862304562844123820105fe12a4074858f06fa23a2010c001003214e4099401b80320fc44368001031a0fc400d8b6912ed006e000801b059a0fc40c6801f91aa39cc76280ec80370c2407f80d88033080c0024011800214e409e800507d20bfc06c80ff0202155c1f284e704b205ec66784b0801300040f080088017197c1c94001800e0244002801100320acc54788030e5e1fdc508875f00160cc4221847502c619dc1f883550656011411182470c4e007c4bb8727056a23a416f8583076e019411e811f0126006c00084f500ea065a00fc00b08920cc200dc62706aa0cac4748079046e049a00cc005008a088c15f83f1001600841984013867a0cd40c184328023002c00280090346011411182c10db200441f88003045e10c419a8109028a0c4c025819280230fdc1f880110cce127a005c00707e2) (ReplayFast.packedGroup 2 0x2440048001000a001c30c8045015e002c0ad87ff0e6a1ff43de8395000615dc12b816906e2003c29a83d519ea170418f83190b1e301405a400f808a02bc1ca84d910b5002e00480070c32001402280010122002c29a83d5088e20b400788bf0c6a09041ff8001000a194c04885770b2a188c0138d3118ae)) (q (ReplayFast.packedGroup 1 0x2f7c16485190b41000e0008005001202440038619008a000c2bb800b02b61fdc3ff89d714221cd4007800d19ea0ffa006c0050ca618640068090801f) (ReplayFast.packedGroup 0 0x6f000e001402280af0002024400486530006149c1e380271422))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2226918 : (runProg 6 (evenMask 217) (s2226918,get4 s2226918 0) p2226918).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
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
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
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
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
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
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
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
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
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
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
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
  intro h44 h58 h60 h64 h82 h84 h90 h92
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u82 Z864 82)
  have u81 := (R u90 (R u84 (R u82 Z892 82) 84) 90)
  have u86 := (R u90 (R u84 (R u82 Z901 82) 84) 90)
  have u66 := (R u90 (R u84 (R u82 Z904 82) 84) 90)
  have u114 := (R u90 (R u84 (R u82 Z905 82) 84) 90)
  have u20 := (R u84 Z970 84)
  have u26 := (R u90 Z1288 90)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2226918 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3878,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u71 Z1161 71),Z2086,(R u121 Z2936 121)⟩,⟨⟨(R u65 Z422 65),Z3971,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1400,Z2356,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z626,Z4075,Z626,Z626⟩,Z1592,(R u121 Z2525 121),Z3336⟩,⟨⟨Z797,Z4142,Z797,Z797⟩,(R Z1866 u108 108),Z2771,Z3647⟩⟩,⟨⟨⟨Z141,Z3910,Z141,Z141⟩,Z1198,(R Z2165 u108 108),Z2999⟩,⟨⟨(R u90 Z472 90),(R Z4009 u86 86),(R u90 Z472 90),(R u90 Z472 90)⟩,Z1502,Z2376,(R Z3236 u64 64)⟩,⟨⟨Z685,Z4093,Z685,Z685⟩,Z1623,Z2641,Z3434⟩,⟨⟨Z917,Z4158,Z917,Z917⟩,(R u101 Z1901 101),Z2831,Z3710⟩⟩,⟨⟨⟨(R (R (R Z298 u66 66) u69 69) u86 86),Z3932,(R (R (R Z298 u66 66) u69 69) u86 86),(R (R (R Z298 u66 66) u69 69) u86 86)⟩,(R u121 (R u90 Z1265 90) 121),(R u44 Z2228 44),(R u121 Z3041 121)⟩,⟨⟨Z523,Z4042,Z523,Z523⟩,(R u90 Z1539 90),Z2418,Z3293⟩,⟨⟨(R u71 Z733 71),Z4110,(R u71 Z733 71),(R u71 Z733 71)⟩,(R u37 (R u1 Z1672 1) 37),(R u84 Z2682 84),Z3524⟩,⟨(R u84 (R u82 Z1012 82) 84),(R u37 (R u7 Z1973 7) 37),(R Z2880 u64 64),Z3783⟩⟩,⟨⟨⟨Z360,Z3951,Z360,Z360⟩,Z1355,(R u101 Z2317 101),(R u57 Z3123 57)⟩,⟨⟨(R u44 Z564 44),Z4058,(R u44 Z564 44),(R u44 Z564 44)⟩,Z1568,Z2476,Z3309⟩,⟨⟨Z770,(R Z4126 u60 60),Z770,Z770⟩,Z1735,(R u101 Z2742 101),Z3591⟩,⟨(R Z1098 u18 18),Z2048,(R u57 Z2919 57),Z3829⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3882,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u71 Z1169 71),(R u121 Z2102 121),(R u121 Z2940 121)⟩,⟨⟨(R u65 Z431 65),Z3975,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1469,Z2362,Z3204⟩,⟨⟨Z638,Z4079,Z638,Z638⟩,Z1598,(R (R Z2565 u18 18) u58 58),Z3359⟩,⟨⟨Z801,Z4146,Z801,Z801⟩,(R Z1870 u108 108),Z2793,Z3665⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3919,(R u84 Z184 84),(R u84 Z184 84)⟩,(R u84 Z1215 84),(R Z2169 u108 108),(R u57 Z3013 57)⟩,⟨⟨Z479,(R Z4013 u86 86),Z479,Z479⟩,Z1509,Z2382,Z3245⟩,⟨⟨Z699,(R Z4097 u60 60),Z699,Z699⟩,(R Z1630 u64 64),Z2645,Z3449⟩,⟨⟨(R Z940 u20 20),(R Z4162 u60 60),(R Z940 u20 20),(R Z940 u20 20)⟩,(R u37 Z1912 37),Z2837,Z3752⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3937,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u121 Z1277 121),(R u44 Z2236 44),(R (R Z3101 u92 92) u108 108)⟩,⟨⟨Z531,Z4046,Z531,Z531⟩,Z1553,Z2432,Z3297⟩,⟨⟨(R u71 Z742 71),Z4114,(R u71 Z742 71),(R u71 Z742 71)⟩,(R u101 (R u65 Z1698 65) 101),(R u84 Z2692 84),Z3534⟩,⟨Z1028,(R u101 (R u71 Z1999 71) 101),(R Z2884 u64 64),Z3789⟩⟩,⟨⟨⟨(R u71 Z367 71),Z3955,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1364,Z2332,(R u121 Z3137 121)⟩,⟨⟨Z583,(R Z4062 u60 60),Z583,Z583⟩,Z1579,(R Z2483 u108 108),Z3315⟩,⟨⟨Z775,Z4130,Z775,Z775⟩,Z1765,Z2754,Z3613⟩,⟨Z1129,Z2054,(R u57 Z2923 57),Z3835⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3895,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u71 Z1175 71),Z2117,(R u121 Z2944 121)⟩,⟨⟨Z444,Z3979,Z444,Z444⟩,Z1476,Z2368,Z3208⟩,⟨⟨(R Z647 u69 69),Z4085,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1603,Z2601,Z3385⟩,⟨⟨Z805,(R Z4150 u60 60),Z805,Z805⟩,(R u101 Z1889 101),Z2807,Z3674⟩⟩,⟨⟨⟨Z247,Z3923,Z247,Z247⟩,(R u84 Z1227 84),(R Z2218 u108 108),(R u121 Z3027 121)⟩,⟨⟨Z493,Z4034,Z493,Z493⟩,Z1516,Z2394,Z3258⟩,⟨⟨Z705,Z4102,Z705,Z705⟩,Z1648,Z2650,Z3469⟩,⟨⟨Z961,(R Z4166 u60 60),Z961,Z961⟩,(R u101 Z1934 101),Z2847,Z3756⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3943,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u90 (R u82 Z1332 82) 90),(R u37 Z2285 37),Z3105⟩,⟨⟨Z541,Z4050,Z541,Z541⟩,Z1558,(R u44 Z2440 44),Z3301⟩,⟨⟨(R u71 Z749 71),Z4118,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1724,(R u37 Z2712 37),Z3574⟩,⟨(R Z1049 u5 5),Z2025,Z2897,Z3820⟩⟩,⟨⟨⟨Z386,Z3959,Z386,Z386⟩,Z1384,Z2341,(R u121 Z3144 121)⟩,⟨⟨(R (R Z597 u92 92) u108 108),Z4067,(R (R Z597 u92 92) u108 108),(R (R Z597 u92 92) u108 108)⟩,Z1583,(R Z2487 u108 108),Z3321⟩,⟨⟨Z785,(R Z4134 u114 114),Z785,Z785⟩,Z1813,Z2762,Z3617⟩,⟨(R u7 Z1141 7),Z2058,(R u57 Z2927 57),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3905,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1186,(R Z2142 u58 58),(R u121 (R u90 Z2976 90) 121)⟩,⟨⟨Z458,(R Z4004 u86 86),Z458,Z458⟩,Z1497,Z2372,(R Z3232 u64 64)⟩,⟨⟨Z675,Z4089,Z675,Z675⟩,Z1608,Z2630,Z3394⟩,⟨⟨(R u1 Z823 1),(R Z4154 u114 114),(R u1 Z823 1),(R u1 Z823 1)⟩,(R u101 Z1895 101),Z2815,Z3696⟩⟩,⟨⟨⟨Z266,(R Z3928 u114 114),Z266,Z266⟩,(R u57 Z1250 57),Z2222,(R u121 Z3037 121)⟩,⟨⟨Z509,Z4038,Z509,Z509⟩,(R u90 Z1532 90),Z2409,Z3262⟩,⟨⟨(R u7 Z714 7),Z4106,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1656,Z2678,Z3501⟩,⟨(R u84 (R u82 Z1000 82) 84),(R u101 Z1939 101),Z2858,Z3775⟩⟩,⟨⟨⟨Z334,Z3947,Z334,Z334⟩,Z1343,(R u101 Z2304 101),(R u57 Z3112 57)⟩,⟨⟨(R u44 Z550 44),Z4054,(R u44 Z550 44),(R u44 Z550 44)⟩,Z1563,Z2464,Z3305⟩,⟨⟨Z761,Z4122,Z761,Z761⟩,Z1730,(R u101 Z2732 101),Z3582⟩,⟨(R (R (R Z1074 u69 69) u81 81) u86 86),Z2031,Z2908,Z3825⟩⟩,⟨⟨⟨(R u1 Z402 1),Z3965,(R u1 Z402 1),(R u1 Z402 1)⟩,(R Z1390 u92 92),Z2347,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z605,Z4071,Z605,Z605⟩,Z1588,(R u57 Z2497 57),Z3327⟩,⟨⟨Z791,Z4138,Z791,Z791⟩,Z1851,Z2767,Z3632⟩,⟨(R u7 Z1148 7),Z2064,(R u121 Z2932 121),Z3874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3879,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u71 Z1163 71),(R u121 Z2093 121),(R u121 Z2937 121)⟩,⟨⟨(R u65 Z424 65),Z3972,(R u65 Z424 65),(R u65 Z424 65)⟩,(R (R (R Z1418 u20 20) u26 26) u60 60),Z2358,Z3187⟩,⟨⟨Z628,(R Z4076 u60 60),Z628,Z628⟩,Z1594,(R (R Z2537 u81 81) u114 114),Z3339⟩,⟨⟨Z798,Z4143,Z798,Z798⟩,Z1867,Z2772,Z3651⟩⟩,⟨⟨⟨Z152,Z3914,Z152,Z152⟩,Z1202,(R Z2166 u108 108),(R u57 Z3010 57)⟩,⟨⟨Z473,(R Z4010 u86 86),Z473,Z473⟩,Z1503,Z2377,Z3237⟩,⟨⟨Z688,Z4094,Z688,Z688⟩,Z1627,Z2642,Z3439⟩,⟨⟨Z930,(R Z4159 u60 60),Z930,Z930⟩,(R u101 (R Z1904 u69 69) 101),Z2832,Z3716⟩⟩,⟨⟨⟨(R u7 Z305 7),(R Z3933 u60 60),(R u7 Z305 7),(R u7 Z305 7)⟩,(R u121 (R u90 Z1268 90) 121),(R u44 Z2230 44),Z3089⟩,⟨⟨Z525,Z4043,Z525,Z525⟩,Z1542,Z2420,Z3294⟩,⟨⟨(R u71 Z736 71),(R Z4111 u60 60),(R u71 Z736 71),(R u71 Z736 71)⟩,(R u37 (R u1 Z1677 1) 37),(R u84 Z2683 84),Z3525⟩,⟨(R (R u84 Z1021 84) u92 92),(R u37 (R u7 Z1974 7) 37),(R Z2881 u64 64),Z3784⟩⟩,⟨⟨⟨(R u71 Z362 71),Z3952,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1358,(R u101 Z2320 101),(R u57 Z3124 57)⟩,⟨⟨(R u44 Z565 44),(R Z4059 u114 114),(R u44 Z565 44),(R u44 Z565 44)⟩,Z1569,Z2477,Z3310⟩,⟨⟨Z771,(R Z4127 u60 60),Z771,Z771⟩,Z1749,(R u101 Z2745 101),Z3593⟩,⟨Z1100,Z2049,(R u57 Z2920 57),Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3883,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u71 Z1171 71),(R u121 Z2106 121),(R u121 Z2941 121)⟩,⟨⟨Z436,Z3976,Z436,Z436⟩,Z1470,Z2365,Z3205⟩,⟨⟨Z641,Z4080,Z641,Z641⟩,Z1600,(R (R Z2566 u18 18) u58 58),Z3372⟩,⟨⟨Z802,(R Z4147 u114 114),Z802,Z802⟩,(R u37 Z1876 37),(R (R Z2802 u86 86) u114 114),Z3666⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3920,(R u84 Z186 84),(R u84 Z186 84)⟩,Z1217,Z2170,(R u57 Z3014 57)⟩,⟨⟨(R u90 Z482 90),(R (R Z4014 u60 60) u86 86),(R u90 Z482 90),(R u90 Z482 90)⟩,Z1510,Z2385,Z3246⟩,⟨⟨Z700,(R Z4098 u60 60),Z700,Z700⟩,(R Z1631 u64 64),Z2646,Z3452⟩,⟨⟨(R u84 Z948 84),Z4163,(R u84 Z948 84),(R u84 Z948 84)⟩,Z1931,Z2839,Z3753⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3938,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u121 Z1280 121),(R u44 Z2238 44),(R (R Z3102 u92 92) u108 108)⟩,⟨⟨Z535,(R Z4047 u60 60),Z535,Z535⟩,Z1554,Z2434,Z3298⟩,⟨⟨(R u71 Z745 71),Z4115,(R u71 Z745 71),(R u71 Z745 71)⟩,(R u101 (R u65 Z1703 65) 101),(R u84 Z2693 84),Z3540⟩,⟨Z1030,(R u101 (R u71 Z2000 71) 101),(R Z2885 u64 64),Z3792⟩⟩,⟨⟨⟨(R u71 Z368 71),Z3956,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1365,Z2333,(R u121 Z3138 121)⟩,⟨⟨(R Z593 u92 92),Z4063,(R Z593 u92 92),(R Z593 u92 92)⟩,Z1580,(R Z2484 u108 108),Z3316⟩,⟨⟨Z777,Z4131,Z777,Z777⟩,Z1773,Z2755,Z3614⟩,⟨(R u7 Z1135 7),Z2055,(R u57 Z2924 57),Z3837⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3896,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1177,(R u44 Z2118 44),(R u121 Z2945 121)⟩,⟨⟨Z451,(R Z4000 u86 86),Z451,Z451⟩,Z1494,Z2369,Z3209⟩,⟨⟨(R Z649 u69 69),Z4086,(R Z649 u69 69),(R Z649 u69 69)⟩,Z1605,Z2615,Z3386⟩,⟨⟨Z806,Z4151,Z806,Z806⟩,(R u101 Z1890 101),Z2808,Z3677⟩⟩,⟨⟨⟨Z258,Z3924,Z258,Z258⟩,Z1228,(R Z2219 u108 108),(R u121 Z3028 121)⟩,⟨⟨Z496,Z4035,Z496,Z496⟩,Z1520,Z2401,Z3259⟩,⟨⟨(R u7 Z707 7),Z4103,(R u7 Z707 7),(R u7 Z707 7)⟩,(R Z1653 u92 92),Z2653,Z3477⟩,⟨⟨(R Z969 u81 81),Z4167,(R Z969 u81 81),(R Z969 u81 81)⟩,(R u101 Z1936 101),Z2850,Z3757⟩⟩,⟨⟨⟨(R u71 Z331 71),Z3944,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u90 (R u82 Z1334 82) 90),(R u37 Z2291 37),(R u57 Z3106 57)⟩,⟨⟨Z544,Z4051,Z544,Z544⟩,Z1559,(R u44 Z2446 44),Z3302⟩,⟨⟨(R u71 Z751 71),Z4119,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1726,(R u37 Z2716 37),Z3575⟩,⟨Z1064,Z2027,Z2901,Z3822⟩⟩,⟨⟨⟨Z387,(R Z3961 u86 86),Z387,Z387⟩,Z1386,Z2343,(R u121 Z3149 121)⟩,⟨⟨(R (R Z598 u92 92) u108 108),Z4068,(R (R Z598 u92 92) u108 108),(R (R Z598 u92 92) u108 108)⟩,Z1584,Z2488,Z3322⟩,⟨⟨Z787,Z4135,Z787,Z787⟩,Z1814,Z2764,Z3618⟩,⟨(R u7 Z1143 7),Z2059,(R (R u57 Z2929 57) u58 58),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3906,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1191,Z2152,(R u121 Z2978 121)⟩,⟨⟨Z467,(R Z4005 u86 86),Z467,Z467⟩,Z1498,Z2373,(R Z3233 u64 64)⟩,⟨⟨Z676,Z4090,Z676,Z676⟩,Z1611,Z2636,Z3397⟩,⟨⟨(R u1 Z827 1),(R (R Z4155 u60 60) u114 114),(R u1 Z827 1),(R u1 Z827 1)⟩,(R u101 Z1896 101),Z2817,Z3701⟩⟩,⟨⟨⟨Z267,Z3929,Z267,Z267⟩,(R u57 Z1251 57),(R u44 Z2224 44),(R u121 Z3038 121)⟩,⟨⟨Z515,Z4039,Z515,Z515⟩,(R u90 Z1533 90),Z2411,Z3263⟩,⟨⟨(R u7 Z719 7),Z4107,(R u7 Z719 7),(R u7 Z719 7)⟩,(R Z1657 u92 92),Z2679,Z3505⟩,⟨(R u84 Z1006 84),(R u101 Z1941 101),Z2859,Z3776⟩⟩,⟨⟨⟨(R u7 Z335 7),Z3948,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1346,(R u101 Z2310 101),(R u57 Z3116 57)⟩,⟨⟨(R u44 Z553 44),Z4055,(R u44 Z553 44),(R u44 Z553 44)⟩,Z1564,Z2465,Z3306⟩,⟨⟨Z764,Z4123,Z764,Z764⟩,Z1731,(R u101 Z2734 101),Z3583⟩,⟨Z1079,Z2033,Z2909,Z3826⟩⟩,⟨⟨⟨Z410,Z3967,Z410,Z410⟩,(R Z1391 u92 92),Z2348,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z609,Z4072,Z609,Z609⟩,Z1589,(R u57 Z2499 57),Z3328⟩,⟨⟨Z794,Z4139,Z794,Z794⟩,Z1854,Z2768,Z3635⟩,⟨(R u7 Z1149 7),(R u57 Z2067 57),(R u121 Z2933 121),Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z3880,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u71 Z1165 71),(R u121 Z2096 121),(R u121 Z2938 121)⟩,⟨⟨(R u65 Z427 65),Z3973,(R u65 Z427 65),(R u65 Z427 65)⟩,(R (R (R Z1420 u20 20) u26 26) u60 60),Z2359,Z3194⟩,⟨⟨Z631,Z4077,Z631,Z631⟩,Z1595,(R Z2562 u58 58),Z3351⟩,⟨⟨Z799,(R Z4144 u60 60),Z799,Z799⟩,(R Z1868 u108 108),Z2773,Z3661⟩⟩,⟨⟨⟨Z159,Z3915,Z159,Z159⟩,(R Z1205 u20 20),(R Z2167 u108 108),(R u57 Z3011 57)⟩,⟨⟨(R u90 Z476 90),(R (R Z4011 u86 86) u114 114),(R u90 Z476 90),(R u90 Z476 90)⟩,Z1504,Z2379,Z3240⟩,⟨⟨Z694,Z4095,Z694,Z694⟩,(R Z1628 u64 64),Z2643,Z3443⟩,⟨⟨Z932,Z4160,Z932,Z932⟩,Z1905,Z2833,Z3739⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),(R Z3934 u60 60),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u121 (R u90 Z1271 90) 121),(R u44 Z2232 44),(R Z3099 u108 108)⟩,⟨⟨Z526,(R Z4044 u114 114),Z526,Z526⟩,(R u90 Z1545 90),Z2427,Z3295⟩,⟨⟨(R u71 Z739 71),Z4112,(R u71 Z739 71),(R u71 Z739 71)⟩,(R u37 (R u1 Z1678 1) 37),Z2690,Z3528⟩,⟨Z1023,(R u101 (R u71 Z1988 71) 101),Z2882,Z3786⟩⟩,⟨⟨⟨(R u71 Z365 71),Z3953,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1362,Z2325,(R u121 Z3132 121)⟩,⟨⟨Z567,Z4060,Z567,Z567⟩,Z1572,Z2481,Z3311⟩,⟨⟨Z772,Z4128,Z772,Z772⟩,(R (R Z1761 u66 66) u114 114),Z2748,Z3596⟩,⟨(R Z1101 u18 18),Z2051,(R u57 Z2921 57),Z3832⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3884,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u71 Z1172 71),(R u121 Z2109 121),(R u121 Z2942 121)⟩,⟨⟨Z440,(R Z3977 u60 60),Z440,Z440⟩,Z1473,Z2366,Z3206⟩,⟨⟨Z644,Z4083,Z644,Z644⟩,Z1601,(R (R Z2567 u18 18) u58 58),Z3382⟩,⟨⟨Z803,Z4148,Z803,Z803⟩,(R u37 Z1885 37),(R (R Z2804 u86 86) u114 114),Z3668⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3921,(R u84 Z187 84),(R u84 Z187 84)⟩,(R u84 Z1225 84),Z2196,(R u57 Z3015 57)⟩,⟨⟨(R u90 Z485 90),(R Z4015 u86 86),(R u90 Z485 90),(R u90 Z485 90)⟩,Z1514,Z2388,Z3247⟩,⟨⟨Z701,Z4100,Z701,Z701⟩,(R Z1632 u64 64),Z2647,Z3454⟩,⟨⟨(R u84 Z950 84),Z4164,(R u84 Z950 84),(R u84 Z950 84)⟩,(R u101 Z1932 101),Z2841,Z3754⟩⟩,⟨⟨⟨(R u71 Z327 71),Z3939,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u90 (R u82 Z1319 82) 90),(R u44 Z2241 44),(R (R Z3103 u92 92) u108 108)⟩,⟨⟨Z538,Z4048,Z538,Z538⟩,Z1556,Z2435,Z3299⟩,⟨⟨(R u71 Z746 71),Z4116,(R u71 Z746 71),(R u71 Z746 71)⟩,(R u101 (R u65 Z1704 65) 101),Z2700,Z3545⟩,⟨Z1032,Z2011,Z2888,Z3800⟩⟩,⟨⟨⟨(R u71 Z369 71),(R Z3957 u60 60),(R u71 Z369 71),(R u71 Z369 71)⟩,Z1366,Z2335,(R u121 Z3142 121)⟩,⟨⟨(R (R Z595 u92 92) u108 108),Z4064,(R (R Z595 u92 92) u108 108),(R (R Z595 u92 92) u108 108)⟩,Z1581,Z2485,Z3318⟩,⟨⟨Z778,Z4132,Z778,Z778⟩,Z1787,Z2757,Z3615⟩,⟨(R u7 Z1137 7),Z2056,(R u57 Z2925 57),Z3839⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3898,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1182,(R u44 Z2119 44),(R u121 Z2973 121)⟩,⟨⟨Z453,(R Z4001 u86 86),Z453,Z453⟩,Z1495,Z2370,Z3210⟩,⟨⟨Z652,Z4087,Z652,Z652⟩,Z1606,Z2616,Z3388⟩,⟨⟨Z808,Z4152,Z808,Z808⟩,(R u101 Z1891 101),Z2811,Z3689⟩⟩,⟨⟨⟨Z261,Z3925,Z261,Z261⟩,(R Z1232 u86 86),(R Z2220 u108 108),(R u121 Z3029 121)⟩,⟨⟨Z499,Z4036,Z499,Z499⟩,(R u90 Z1527 90),Z2404,Z3260⟩,⟨⟨(R u7 Z710 7),Z4104,(R u7 Z710 7),(R u7 Z710 7)⟩,(R Z1654 u92 92),Z2659,Z3483⟩,⟨(R u84 (R u82 Z997 82) 84),(R u101 Z1937 101),Z2855,Z3762⟩⟩,⟨⟨⟨(R u71 Z332 71),Z3945,(R u71 Z332 71),(R u71 Z332 71)⟩,(R (R u90 Z1337 90) u92 92),(R u37 Z2294 37),(R u57 Z3110 57)⟩,⟨⟨Z545,Z4052,Z545,Z545⟩,Z1560,(R Z2459 u64 64),Z3303⟩,⟨⟨Z758,(R Z4120 u114 114),Z758,Z758⟩,Z1728,Z2722,Z3577⟩,⟨(R (R (R Z1070 u69 69) u81 81) u86 86),Z2028,Z2906,Z3823⟩⟩,⟨⟨⟨(R u1 Z396 1),Z3963,(R u1 Z396 1),(R u1 Z396 1)⟩,(R Z1388 u92 92),Z2345,(R u121 Z3150 121)⟩,⟨⟨Z599,Z4069,Z599,Z599⟩,Z1585,(R u57 Z2490 57),Z3323⟩,⟨⟨Z788,Z4136,Z788,Z788⟩,Z1817,Z2765,Z3619⟩,⟨(R u7 Z1145 7),Z2060,(R u121 Z2930 121),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3907,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1196,Z2161,(R u121 (R u90 Z2979 90) 121)⟩,⟨⟨(R u90 Z469 90),(R Z4007 u86 86),(R u90 Z469 90),(R u90 Z469 90)⟩,Z1499,Z2374,(R Z3234 u64 64)⟩,⟨⟨Z677,(R Z4091 u114 114),Z677,Z677⟩,Z1614,Z2639,Z3401⟩,⟨⟨(R u1 Z828 1),(R Z4156 u114 114),(R u1 Z828 1),(R u1 Z828 1)⟩,(R u101 Z1898 101),Z2824,Z3703⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3930,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u57 Z1253 57),(R u44 Z2225 44),(R u121 Z3039 121)⟩,⟨⟨Z520,Z4040,Z520,Z520⟩,Z1536,Z2414,Z3291⟩,⟨⟨(R u7 Z720 7),(R Z4108 u114 114),(R u7 Z720 7),(R u7 Z720 7)⟩,(R Z1658 u92 92),(R u84 Z2680 84),Z3506⟩,⟨(R u84 (R u82 Z1008 82) 84),(R u37 (R u7 Z1962 7) 37),Z2862,Z3778⟩⟩,⟨⟨⟨(R u7 Z338 7),Z3949,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1347,(R u101 Z2311 101),(R u57 Z3117 57)⟩,⟨⟨(R u44 Z555 44),Z4056,(R u44 Z555 44),(R u44 Z555 44)⟩,Z1565,Z2470,Z3307⟩,⟨⟨Z768,Z4124,Z768,Z768⟩,Z1732,(R u101 Z2736 101),Z3585⟩,⟨Z1080,Z2034,Z2910,Z3827⟩⟩,⟨⟨⟨(R u65 Z415 65),Z3968,(R u65 Z415 65),(R u65 Z415 65)⟩,(R Z1392 u92 92),Z2349,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R Z621 u5 5),(R Z4073 u114 114),(R Z621 u5 5),(R Z621 u5 5)⟩,Z1590,(R u57 Z2503 57),Z3331⟩,⟨⟨Z795,Z4140,Z795,Z795⟩,Z1860,Z2769,Z3641⟩,⟨Z1151,(R u57 Z2070 57),(R u121 Z2934 121),Z3876⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81),Z3881,(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81),(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81)⟩,(R u71 Z1167 71),(R u121 Z2100 121),(R u121 Z2939 121)⟩,⟨⟨(R u65 Z428 65),(R Z3974 u114 114),(R u65 Z428 65),(R u65 Z428 65)⟩,Z1447,Z2361,Z3200⟩,⟨⟨Z635,Z4078,Z635,Z635⟩,Z1597,(R (R Z2563 u18 18) u58 58),Z3352⟩,⟨⟨Z800,Z4145,Z800,Z800⟩,(R Z1869 u108 108),Z2781,Z3663⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3916,(R Z164 u20 20),(R Z164 u20 20)⟩,(R u84 Z1213 84),Z2168,(R u57 Z3012 57)⟩,⟨⟨(R u90 Z478 90),(R Z4012 u86 86),(R u90 Z478 90),(R u90 Z478 90)⟩,Z1508,Z2380,Z3241⟩,⟨⟨Z698,Z4096,Z698,Z698⟩,(R Z1629 u64 64),Z2644,Z3446⟩,⟨⟨Z935,Z4161,Z935,Z935⟩,(R u37 Z1909 37),Z2834,Z3746⟩⟩,⟨⟨⟨(R u71 Z319 71),Z3936,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u121 Z1274 121),(R u44 Z2234 44),(R Z3100 u92 92)⟩,⟨⟨Z529,Z4045,Z529,Z529⟩,(R Z1550 u86 86),Z2430,Z3296⟩,⟨⟨(R u71 Z740 71),Z4113,(R u71 Z740 71),(R u71 Z740 71)⟩,(R u101 (R u65 Z1692 65) 101),(R u84 Z2691 84),Z3531⟩,⟨Z1025,(R u101 (R u71 Z1997 71) 101),(R Z2883 u64 64),Z3787⟩⟩,⟨⟨⟨(R u71 Z366 71),(R Z3954 u114 114),(R u71 Z366 71),(R u71 Z366 71)⟩,Z1363,Z2329,(R u121 Z3136 121)⟩,⟨⟨Z573,Z4061,Z573,Z573⟩,Z1574,(R Z2482 u108 108),Z3314⟩,⟨⟨Z774,Z4129,Z774,Z774⟩,(R (R Z1763 u66 66) u114 114),Z2753,Z3610⟩,⟨(R Z1102 u18 18),Z2053,(R u57 Z2922 57),Z3833⟩⟩⟩,⟨⟨⟨⟨(R Z61 u18 18),Z3886,(R Z61 u18 18),(R Z61 u18 18)⟩,(R u71 Z1174 71),Z2112,(R u121 Z2943 121)⟩,⟨⟨Z441,Z3978,Z441,Z441⟩,Z1475,Z2367,Z3207⟩,⟨⟨(R Z646 u69 69),Z4084,(R Z646 u69 69),(R Z646 u69 69)⟩,Z1602,Z2594,Z3384⟩,⟨⟨Z804,Z4149,Z804,Z804⟩,(R u37 (R Z1888 u5 5) 37),Z2806,Z3670⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3922,(R Z189 u66 66),(R Z189 u66 66)⟩,(R u84 Z1226 84),(R Z2217 u108 108),(R u121 Z3026 121)⟩,⟨⟨(R Z488 u66 66),(R Z4016 u86 86),(R Z488 u66 66),(R Z488 u66 66)⟩,Z1515,Z2392,Z3252⟩,⟨⟨Z703,Z4101,Z703,Z703⟩,Z1636,Z2648,Z3458⟩,⟨⟨(R u84 Z952 84),(R Z4165 u60 60),(R u84 Z952 84),(R u84 Z952 84)⟩,(R u101 Z1933 101),Z2843,Z3755⟩⟩,⟨⟨⟨(R u71 Z328 71),(R Z3941 u86 86),(R u71 Z328 71),(R u71 Z328 71)⟩,(R u90 (R u82 Z1331 82) 90),(R u37 Z2281 37),(R (R Z3104 u92 92) u108 108)⟩,⟨⟨Z540,Z4049,Z540,Z540⟩,Z1557,Z2437,Z3300⟩,⟨⟨(R u71 Z748 71),Z4117,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1712,(R u37 Z2710 37),Z3572⟩,⟨(R Z1046 u5 5),Z2023,Z2896,Z3806⟩⟩,⟨⟨⟨(R u71 Z370 71),Z3958,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1367,Z2339,(R u121 Z3143 121)⟩,⟨⟨(R (R Z596 u92 92) u108 108),Z4066,(R (R Z596 u92 92) u108 108),(R (R Z596 u92 92) u108 108)⟩,Z1582,(R Z2486 u108 108),Z3319⟩,⟨⟨Z780,Z4133,Z780,Z780⟩,Z1799,Z2758,Z3616⟩,⟨(R u7 Z1139 7),Z2057,(R u57 Z2926 57),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3902 u86 86),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1184,Z2124,(R u121 Z2975 121)⟩,⟨⟨Z455,(R Z4002 u86 86),Z455,Z455⟩,Z1496,Z2371,Z3211⟩,⟨⟨Z654,Z4088,Z654,Z654⟩,Z1607,Z2618,Z3390⟩,⟨⟨Z809,(R Z4153 u114 114),Z809,Z809⟩,(R u101 Z1892 101),Z2813,Z3690⟩⟩,⟨⟨⟨Z264,Z3926,Z264,Z264⟩,(R u57 Z1248 57),(R Z2221 u108 108),(R u121 Z3036 121)⟩,⟨⟨Z503,Z4037,Z503,Z503⟩,Z1530,Z2407,Z3261⟩,⟨⟨(R u7 Z713 7),Z4105,(R u7 Z713 7),(R u7 Z713 7)⟩,(R Z1655 u92 92),(R (R Z2673 u20 20) u60 60),Z3500⟩,⟨(R u84 (R u82 Z999 82) 84),(R u101 Z1938 101),Z2856,Z3763⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z3946,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1341,Z2299,(R u57 Z3111 57)⟩,⟨⟨Z546,Z4053,Z546,Z546⟩,Z1562,Z2463,Z3304⟩,⟨⟨Z759,(R Z4121 u114 114),Z759,Z759⟩,Z1729,(R u101 Z2729 101),Z3579⟩,⟨(R (R (R Z1072 u69 69) u81 81) u86 86),Z2030,Z2907,Z3824⟩⟩,⟨⟨⟨(R u1 Z398 1),Z3964,(R u1 Z398 1),(R u1 Z398 1)⟩,(R Z1389 u92 92),Z2346,Z3158⟩,⟨⟨Z602,Z4070,Z602,Z602⟩,Z1586,(R u57 Z2493 57),Z3324⟩,⟨⟨Z790,(R Z4137 u60 60),Z790,Z790⟩,Z1818,Z2766,Z3620⟩,⟨(R u7 Z1146 7),Z2061,(R u121 Z2931 121),Z3873⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3908,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1197,(R Z2164 u108 108),(R u121 (R u90 Z2982 90) 121)⟩,⟨⟨Z470,(R Z4008 u86 86),Z470,Z470⟩,Z1500,Z2375,(R Z3235 u64 64)⟩,⟨⟨Z678,(R Z4092 u114 114),Z678,Z678⟩,Z1617,Z2640,Z3425⟩,⟨⟨(R Z833 u18 18),(R Z4157 u114 114),(R Z833 u18 18),(R Z833 u18 18)⟩,(R u101 Z1899 101),Z2829,Z3708⟩⟩,⟨⟨⟨(R (R (R Z296 u66 66) u69 69) u86 86),Z3931,(R (R (R Z296 u66 66) u69 69) u86 86),(R (R (R Z296 u66 66) u69 69) u86 86)⟩,(R u57 Z1254 57),(R u44 Z2227 44),(R u121 Z3040 121)⟩,⟨⟨Z522,Z4041,Z522,Z522⟩,(R u90 Z1538 90),Z2415,Z3292⟩,⟨⟨(R u7 Z722 7),Z4109,(R u7 Z722 7),(R u7 Z722 7)⟩,(R u37 (R u1 Z1666 1) 37),Z2681,Z3519⟩,⟨(R u84 (R u82 Z1009 82) 84),(R u37 (R u7 Z1971 7) 37),Z2865,Z3780⟩⟩,⟨⟨⟨(R u7 Z344 7),Z3950,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1353,(R u101 Z2316 101),(R u57 Z3118 57)⟩,⟨⟨(R u44 Z559 44),Z4057,(R u44 Z559 44),(R u44 Z559 44)⟩,Z1566,Z2471,Z3308⟩,⟨⟨Z769,Z4125,Z769,Z769⟩,Z1734,(R u101 Z2738 101),Z3589⟩,⟨Z1092,Z2036,Z2911,Z3828⟩⟩,⟨⟨⟨(R u65 Z418 65),Z3970,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1393,Z2351,(R Z3183 u58 58)⟩,⟨⟨(R Z625 u5 5),Z4074,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1591,(R u57 Z2506 57),Z3332⟩,⟨⟨Z796,(R Z4141 u114 114),Z796,Z796⟩,(R Z1865 u108 108),Z2770,Z3645⟩,⟨(R u71 Z1158 71),(R u57 Z2074 57),(R u121 Z2935 121),Z3877⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2226918 ok2226918)
