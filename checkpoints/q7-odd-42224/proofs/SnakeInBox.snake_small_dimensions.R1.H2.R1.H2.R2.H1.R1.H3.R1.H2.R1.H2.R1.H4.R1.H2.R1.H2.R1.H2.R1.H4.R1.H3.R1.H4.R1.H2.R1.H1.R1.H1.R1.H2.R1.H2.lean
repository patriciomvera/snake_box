import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s1724058 : Store4 := (node (node (node (node (node (node (lf 548899) (lf 3375485) (lf 548899) (lf 548899)) (lf 55528894341157) (lf 581699) (lf 1612349146718330950)) (node (node (lf 1433735) (lf 10469531676) (lf 1433735) (lf 1433735)) (lf 1053944578930204834) (lf 5436448837) (lf 1957999)) (node (node (lf 47830836387863) (lf 12214460470) (lf 47830836387863) (lf 47830836387863)) (lf 33538661720085) (lf 999917878962176198) (lf 3195139)) (node (node (lf 6375596059) (lf 15302516836) (lf 6375596059) (lf 6375596059)) (lf 106115557187757) (lf 139103053717709) (lf 3359035))) (node (node (node (lf 4630814725) (lf 12080021511) (lf 4630814725) (lf 4630814725)) (lf 125906229436549) (lf 125907571875973) (lf 15638257893)) (node (node (lf 11879456905) (lf 105564391079976) (lf 11879456905) (lf 11879456905)) (lf 6936768500368374268044) (lf 1712335) (lf 16040927409)) (node (node (lf 48929945346057) (lf 117660227125306) (lf 48929945346057) (lf 48929945346057)) (lf 12819292327) (lf 123709622509781) (lf 3162383)) (node (node (lf 35736342749209) (lf 138552827412566) (lf 35736342749209) (lf 35736342749209)) (lf 7084401006900703232156) (lf 123710025195735) (lf 3227975))) (node (node (node (lf 1630343) (lf 15301640199) (lf 1630343) (lf 1630343)) (lf 8486285992611741450374) (lf 1646665) (lf 1925227)) (node (node (lf 7748434236364146507923) (lf 105564659515436) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12819226791) (lf 8265082710607389065360) (lf 827445)) (node (node (lf 10404368998033204142098) (lf 138551351017536) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1414164371881812010) (lf 8265118743802991411352) (lf 3522841)) (node (lf 88521223381137) (lf 106115691405487) (lf 106390194929469984315408416) (lf 3539285))) (node (node (node (lf 24740957888517) (lf 109961363914776) (lf 24740957888517) (lf 24740957888517)) (lf 11879653543) (lf 8560262138234951729288) (lf 16980484331)) (node (node (lf 117108525670547) (lf 13087703092) (lf 117108525670547) (lf 117108525670547)) (lf 12953460909) (lf 121510599237829) (lf 1720445434923434078)) (node (node (lf 85837127663781805736280084) (lf 17047249022) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 33539064504365) (lf 53332555767837) (lf 3522857)) (node (lf 15235063971) (lf 35738356260897) (lf 8634112179769926238370) (lf 3359079)))) (node (node (node (node (lf 1335429) (lf 3383707) (lf 1335429) (lf 1335429)) (lf 99517413499043) (lf 1859779) (lf 128108608643271)) (node (node (lf 1187857) (lf 13892812828) (lf 1187857) (lf 1187857)) (lf 33538393350181) (lf 14027432133) (lf 13503516619794991923246)) (node (node (lf 84023517546408279781031942) (lf 123157516910646) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 103915996995733) (lf 999917328870719638) (lf 3326211)) (node (node (lf 12819112095) (lf 16913129596) (lf 12819112095) (lf 12819112095)) (lf 103916399665309) (lf 9298167940976811344076) (lf 3277117))) (node (node (node (lf 13221568645) (lf 12482723847) (lf 13221568645) (lf 13221568645)) (lf 1368103) (lf 7822338331541218279556) (lf 15638257865)) (node (node (lf 14027202705) (lf 11274936360) (lf 14027202705) (lf 14027202705)) (lf 8707709976289488437388) (lf 1712209) (lf 1071986469257216176)) (node (node (lf 10330573015638421454856) (lf 138550948364346) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 1499317) (lf 15101272279) (lf 3293455)) (node (node (lf 53328528777241) (lf 138553498501216) (lf 53328528777241) (lf 53328528777241)) (lf 35738356244527) (lf 140202699612375) (lf 3457353))) (node (node (node (lf 40134925950981) (lf 16912449543) (lf 40134925950981) (lf 40134925950981)) (lf 22542605918217) (lf 44535120437257) (lf 15906726115)) (node (node (lf 15944596496389) (lf 13892943916) (lf 15944596496389) (lf 15944596496389)) (lf 35737416622125) (lf 14698602707) (lf 2072701)) (node (node (lf 120407060603027) (lf 14227767363) (lf 120407060603027) (lf 120407060603027)) (lf 105015911211163) (lf 14832853203) (lf 3326235)) (node (lf 123705863905425) (lf 140200686117039) (lf 123709622460577) (lf 3490135))) (node (node (node (lf 112711552868493) (lf 117657945423896) (lf 112711552868493) (lf 112711552868493)) (lf 1400875) (lf 876635) (lf 139104127639725)) (node (node (lf 117110136316053) (lf 116560312827956) (lf 117110136316053) (lf 117110136316053)) (lf 7084346957107568115856) (lf 990910679573217428) (lf 1720444884026638398)) (node (node (lf 88521223348365) (lf 117661166649416) (lf 88521223348365) (lf 88521223348365)) (lf 68723570860077) (lf 123709890978005) (lf 3391789)) (node (lf 15235113123) (lf 70922862469153) (lf 125909316706469) (lf 3506535)))) (node (node (node (node (lf 1335443) (lf 10200743943) (lf 1335443) (lf 1335443)) (lf 95119098552453) (lf 46734143692805) (lf 1044962122311188646)) (node (node (lf 3288473609) (lf 125354795368476) (lf 3288473609) (lf 3288473609)) (lf 97318390292645) (lf 15906480325) (lf 17114718439)) (node (node (lf 118209782210711) (lf 139650191573046) (lf 118209782210711) (lf 118209782210711)) (lf 846776247694688404) (lf 48934106603545) (lf 3482023)) (node (node (lf 14966579355) (lf 123159530176596) (lf 14966579355) (lf 14966579355)) (lf 139100906021021) (lf 9298167940976408625308) (lf 3408193))) (node (node (node (lf 13221798021) (lf 1597575) (lf 13221798021) (lf 13221798021)) (lf 56628003282983) (lf 56630687899719) (lf 15638241481)) (node (node (lf 1812127763) (lf 123156577386536) (lf 1812127763) (lf 1812127763)) (lf 7449485359) (lf 12396576851988690042896) (lf 1859795)) (node (node (lf 10268876937) (lf 109964048269376) (lf 10268876937) (lf 10268876937)) (lf 1581237) (lf 15101272277) (lf 3227925)) (node (node (lf 35736342700049) (lf 139653278580836) (lf 35736342700049) (lf 35736342700049)) (lf 69823350956087) (lf 9371954918371161129118) (lf 3244363))) (node (node (node (lf 40134926082057) (lf 92369177608216) (lf 40134926082057) (lf 40134926082057)) (lf 26940786647049) (lf 99135754527523827993837576) (lf 15772442795)) (node (node (lf 46730922074117) (lf 125355869110316) (lf 46730922074117) (lf 46730922074117)) (lf 35737416572945) (lf 1744981) (lf 16980476092)) (node (node (lf 837756402579759250) (lf 15033983072) (lf 837756402579759250) (lf 837756402579759250)) (lf 855787295844155546) (lf 14698569883) (lf 3522847)) (node (lf 8265006124671624741008) (lf 140200551866551) (lf 1013431976446263456) (lf 3375457))) (node (node (node (lf 139271) (lf 138548666662936) (lf 139271) (lf 139271)) (lf 32438747488291) (lf 1925325) (lf 16980484301)) (node (node (lf 117110136283269) (lf 126455917625396) (lf 117110136283269) (lf 117110136283269)) (lf 12148170899) (lf 1761367) (lf 17114579134)) (node (node (lf 8117414157133615939732) (lf 138551887888456) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 68723839311925) (lf 121510733455517) (lf 3424565)) (node (lf 29139809902627) (lf 11806492703664705503264) (lf 1062977070778040516) (lf 3285391)))) (node (node (node (node (lf 1089541) (lf 11274616839) (lf 1089541) (lf 1089541)) (lf 125905424130181) (lf 117111747322053) (lf 57731273498665)) (node (node (lf 9731940489) (lf 94569274638376) (lf 9731940489) (lf 9731940489)) (lf 103915728511141) (lf 663631) (lf 9372022478413690945710)) (node (node (lf 7896026205551422750854) (lf 109963645616186) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 170428463505430) (lf 53332287332425) (lf 3383707)) (node (node (lf 8191210140627843104918) (lf 139652204838996) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 103915996946589) (lf 69825498701911) (lf 3522881))) (node (node (node (lf 581639) (lf 14228185172) (lf 581639) (lf 581639)) (lf 88859811084653856798556166) (lf 127008023060679) (lf 1908937)) (node (node (lf 14161191059) (lf 139649252048936) (lf 14161191059) (lf 14161191059)) (lf 16040468655) (lf 14027432081) (lf 1024101)) (node (node (lf 1269787) (lf 117660629778496) (lf 1269787) (lf 1269787)) (lf 1581209) (lf 15101272265) (lf 3408153)) (node (lf 87046200935750735069642768) (lf 34638576148511) (lf 106389051217826615441096736) (lf 3342673))) (node (node (node (lf 6198790635083801870468) (lf 102264782405656) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 10920940888539839889416) (lf 119311039013063) (lf 68726792478765)) (node (node (lf 83418980840616371454885892) (lf 100067638165556) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 11879702697) (lf 121510599237843) (lf 2089087)) (node (node (lf 1286173) (lf 15436636262) (lf 1286173) (lf 1286173)) (lf 35738222026805) (lf 68725987057755) (lf 3408169)) (node (lf 2885984291) (lf 140200551833759) (lf 15369789603) (lf 3490145))) (node (node (node (lf 1302673) (lf 98966515908636) (lf 1302673) (lf 1302673)) (lf 102815948431523) (lf 1925315) (lf 139104127590573)) (node (node (lf 1237015) (lf 105565330604086) (lf 1237015) (lf 1237015)) (lf 12550824099) (lf 12617996333166656798742) (lf 70927023841345)) (node (node (lf 1302559) (lf 14362001487) (lf 1302559) (lf 1302559)) (lf 33538661785629) (lf 123709890928797) (lf 3424567)) (node (lf 55528357437477) (lf 12953575601) (lf 1062977070777794724) (lf 3252619))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3391869) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 95119098552483) (lf 1614019) (lf 1612349146718330918)) (node (node (lf 1433759) (lf 13087506460) (lf 1433759) (lf 1433759)) (lf 1053944579064422562) (lf 6241787981) (lf 69826438324327)) (node (node (lf 47832447000599) (lf 13893025846) (lf 47832447000599) (lf 47832447000599)) (lf 1387141674136010772) (lf 999917878962176150) (lf 3227907)) (node (node (lf 86441664369572614550798358) (lf 15435874383) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 106115557187741) (lf 121510330736797) (lf 3391803))) (node (node (node (lf 78582687194285503361908741) (lf 12080701492) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 6641602578041397330052) (lf 125908377247941) (lf 15638257893)) (node (node (lf 14026940553) (lf 11274838056) (lf 14026940553) (lf 14026940553)) (lf 8707655931444491223180) (lf 1695943) (lf 15906709713)) (node (node (lf 18143619751945) (lf 123157785346106) (lf 18143619751945) (lf 18143619751945)) (lf 12819292311) (lf 119311441764553) (lf 3211535)) (node (node (lf 53330676293663) (lf 139652339056726) (lf 53330676293663) (lf 53330676293663)) (lf 9298023808194401632412) (lf 140202833862875) (lf 3342663))) (node (node (node (lf 1122313) (lf 15301927012) (lf 1122313) (lf 1122313)) (lf 8486322024707295297670) (lf 44535120453641) (lf 7449976939)) (node (node (lf 1220629) (lf 11543273516) (lf 1220629) (lf 1220629)) (lf 16040452263) (lf 14430150867) (lf 696373)) (node (node (lf 102815008792731) (lf 139650862661696) (lf 102815008792731) (lf 102815008792731)) (lf 1414164371881811994) (lf 1794139) (lf 3195163)) (node (lf 123705863938201) (lf 106115691405471) (lf 123710025212121) (lf 3359063))) (node (node (node (lf 9887797121270329483268) (lf 10201194520) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 11879653541) (lf 8560262142083443769480) (lf 15906726061)) (node (node (lf 117110136283283) (lf 109963242962996) (lf 117110136283283) (lf 117110136283283)) (lf 11879686289) (lf 121510599237781) (lf 1720445434923434046)) (node (node (lf 85837127663781805736230924) (lf 13422420040) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 33539064504349) (lf 68725987057741) (lf 3195179)) (node (lf 11476983971) (lf 70922862583869) (lf 1876069) (lf 3408231)))) (node (node (node (node (lf 1597573) (lf 3441023) (lf 1597573) (lf 1597573)) (lf 125905692565667) (lf 1613893) (lf 131407143526567)) (node (node (lf 1140957193) (lf 116558702215196) (lf 1140957193) (lf 1140957193)) (lf 90673421238059478307651620) (lf 14832771277) (lf 13503584176538449985582)) (node (node (lf 118207768879251) (lf 125356540198966) (lf 118207768879251) (lf 118207768879251)) (lf 12685058213) (lf 1777753) (lf 3350935)) (node (node (lf 14966595743) (lf 17046683727) (lf 14966595743) (lf 14966595743)) (lf 139100906021045) (lf 8265136760400524181660) (lf 3277119))) (node (node (node (lf 13221601413) (lf 12483354682) (lf 13221601413) (lf 13221601413)) (lf 30239321546787) (lf 8412634141899923931268) (lf 15638257865)) (node (node (lf 7674638256168252833928) (lf 13892911144) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3288719403) (lf 53331750395977) (lf 130857723101360)) (node (node (lf 10330573015638421438472) (lf 139650460008506) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 1581239) (lf 123709622509721) (lf 3326223)) (node (node (lf 35736342732817) (lf 139653010145376) (lf 35736342732817) (lf 35736342732817)) (lf 69823350956091) (lf 140202699612319) (lf 3490121))) (node (node (node (lf 22541666230281) (lf 16912539772) (lf 22541666230281) (lf 22541666230281)) (lf 57727112241189) (lf 57729796874249) (lf 15906726059)) (node (node (lf 29139004497941) (lf 116559775957036) (lf 29139004497941) (lf 29139004497941)) (lf 35737416622121) (lf 14430134419) (lf 14020102025498287898684)) (node (node (lf 120409073885339) (lf 14228676692) (lf 120409073885339) (lf 120409073885339)) (lf 102816351084699) (lf 14832853147) (lf 3391773)) (node (lf 123708011454609) (lf 140200686117023) (lf 1013431976714764496) (lf 3539287))) (node (node (node (lf 95118293049477) (lf 123155503644696) (lf 95118293049477) (lf 95118293049477)) (lf 32438747504683) (lf 12175328519692063703106) (lf 16980484325)) (node (node (lf 99516339626117) (lf 117659824472116) (lf 99516339626117) (lf 99516339626117)) (lf 12282405043) (lf 972894631594852500) (lf 140203773386943)) (node (node (lf 103914654638229) (lf 123158724870216) (lf 103914654638229) (lf 103914654638229)) (lf 68723570860061) (lf 139103322218715) (lf 3211569)) (node (lf 8338730055520019054755) (lf 11806208975238779502624) (lf 130307766132933) (lf 3539303)))) (node (node (node (node (lf 1597587) (lf 10201653272) (lf 1597587) (lf 1597587)) (lf 125905692598437) (lf 55530236715013) (lf 1071984270166769830)) (node (node (lf 5435957257) (lf 126454307012636) (lf 5435957257) (lf 5435957257)) (lf 130304007577771) (lf 13758931085) (lf 17114718383)) (node (node (lf 6715326495144419672198) (lf 105565599039546) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1499191) (lf 53332287348809) (lf 3514795)) (node (node (lf 12819095703) (lf 125358553464916) (lf 12819095703) (lf 12819095703)) (lf 139101174472885) (lf 1826911) (lf 3440961))) (node (node (node (lf 73735) (lf 13422362631) (lf 73735) (lf 73735)) (lf 56628540153895) (lf 98530627489893313900199942) (lf 15638241449)) (node (node (lf 10134659219) (lf 125355600674856) (lf 10134659219) (lf 10134659219)) (lf 7449468971) (lf 12396644407632502292496) (lf 1859763)) (node (node (lf 14563877013) (lf 12885549120) (lf 14563877013) (lf 14563877013)) (lf 1482921) (lf 14564368585) (lf 3211543)) (node (node (lf 53328528744465) (lf 138553901154406) (lf 53328528744465) (lf 53328528744465)) (lf 69823350956079) (lf 9371950412022486253726) (lf 3342667))) (node (node (node (lf 79791760605864921497911300) (lf 94568200896536) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 57727649128457) (lf 99135754527527676485877768) (lf 1071986469458690218)) (node (node (lf 46732801155093) (lf 126455380754476) (lf 46732801155093) (lf 46732801155093)) (lf 11215841098488869093392) (lf 51132995510293) (lf 16980345020)) (node (node (lf 981871590655615122) (lf 15301640259) (lf 981871590655615122) (lf 981871590655615122)) (lf 846779546229620890) (lf 999920078253867162) (lf 3178785)) (node (lf 8265006124671490523280) (lf 140200551866543) (lf 1013430876934635680) (lf 3408225))) (node (node (node (lf 253969) (lf 139648178307096) (lf 253969) (lf 253969)) (lf 58827831894059) (lf 1794255) (lf 16980484269)) (node (node (lf 6641530511650192507012) (lf 138550545711156) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12550856883) (lf 1540282755513507910) (lf 140203706269886)) (node (node (lf 8117414157133615939724) (lf 139651399532616) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 35738221912093) (lf 139103053766813) (lf 3522869)) (node (lf 55528088969251) (lf 11806492703664571285536) (lf 1062977070778040484) (lf 3309935)))) (node (node (node (node (lf 4630585349) (lf 11275395112) (lf 4630585349) (lf 4630585349)) (lf 99517413499013) (lf 125907840344261) (lf 57731273269289)) (node (node (lf 10805715085) (lf 98967321215016) (lf 10805715085) (lf 10805715085)) (lf 97318390243469) (lf 647239) (lf 16040960233)) (node (node (lf 1253401) (lf 12482895930) (lf 1253401) (lf 1253401)) (lf 170427993604118) (lf 53332287332377) (lf 3326217)) (node (node (lf 1318945) (lf 123159664394326) (lf 1318945) (lf 1318945)) (lf 139100905971885) (lf 53332690001951) (lf 3547567))) (node (node (node (lf 1122439) (lf 14362001415) (lf 1122439) (lf 1122439)) (lf 127005338443943) (lf 7896134315035445444742) (lf 1908905)) (node (node (lf 10403111059) (lf 98967589650476) (lf 10403111059) (lf 10403111059)) (lf 11745452199) (lf 15101206729) (lf 1024085)) (node (node (lf 32437673631771) (lf 123158187999296) (lf 32437673631771) (lf 32437673631771)) (lf 1384601) (lf 123709622395033) (lf 3424537)) (node (lf 106113677910173) (lf 69823216705591) (lf 106390194929471084095537184) (lf 3375445))) (node (node (node (lf 7379454313395251101828) (lf 105563317338136) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 10920940892388331929608) (lf 119311039013061) (lf 68726792429613)) (node (node (lf 86321931657363) (lf 102266661453876) (lf 86321931657363) (lf 86321931657363)) (lf 12953460911) (lf 119311307530437) (lf 70927023726687)) (node (node (lf 18143888236565) (lf 16912449603) (lf 18143888236565) (lf 18143888236565)) (lf 35738222026797) (lf 53332555816989) (lf 3424553)) (node (lf 2886000675) (lf 7084410014100092207262) (lf 15772475619) (lf 3514795))) (node (node (node (lf 1433745) (lf 100066027552796) (lf 1433745) (lf 1433745)) (lf 129205167038635) (lf 1925339) (lf 130307497500845)) (node (node (lf 30238247673875) (lf 12214362166) (lf 30238247673875) (lf 30238247673875)) (lf 12550824083) (lf 1540282755446259734) (lf 70927023611969)) (node (node (lf 2214846491) (lf 14362992726) (lf 2214846491) (lf 2214846491)) (lf 68723570810925) (lf 139103322218701) (lf 3473719)) (node (lf 29139809902597) (lf 12953559217) (lf 1892455) (lf 3449251))))) (node (node (node (node (node (lf 1106053) (lf 3416479) (lf 1106053) (lf 1106053)) (lf 99517145063587) (lf 1630403) (lf 1612345848116068390)) (node (node (lf 1695919) (lf 109961632350236) (lf 1695919) (lf 1695919)) (lf 1417261) (lf 5436448781) (lf 69826438324271)) (node (node (lf 47832446984211) (lf 116560447045686) (lf 47832446984211) (lf 47832446984211)) (lf 12685058227) (lf 972895731106496662) (lf 3252619)) (node (node (lf 10805829787) (lf 15436734566) (lf 10805829787) (lf 10805829787)) (lf 139101174472891) (lf 139103053717661) (lf 3522875))) (node (node (node (lf 10000343173) (lf 12214255623) (lf 10000343173) (lf 10000343173)) (lf 8412490009117514285188) (lf 117111747289221) (lf 128108608659625)) (node (node (lf 11879587985) (lf 13087604776) (lf 11879587985) (lf 11879587985)) (lf 8707709976289488486540) (lf 1827023) (lf 130857723298000)) (node (node (lf 10330573015638421454868) (lf 125356808634426) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 12282290327) (lf 14564384981) (lf 3244303)) (node (node (lf 18143888220177) (lf 125359358771296) (lf 18143888220177) (lf 18143888220177)) (lf 1564735) (lf 140202833862871) (lf 3375433))) (node (node (node (lf 22541666164741) (lf 15435874311) (lf 22541666164741) (lf 22541666164741)) (lf 1384489) (lf 48933166964745) (lf 7449960491)) (node (node (lf 15944596496403) (lf 13087637548) (lf 15944596496403) (lf 15944596496403)) (lf 16040583343) (lf 14698586323) (lf 1908953)) (node (node (lf 120407194837147) (lf 13422362691) (lf 120407194837147) (lf 120407194837147)) (lf 1414164371814563866) (lf 6376087579) (lf 3244315)) (node (lf 106113677893777) (lf 140200686117051) (lf 123710025212113) (lf 3424599))) (node (node (node (lf 95117487743109) (lf 13892780056) (lf 95117487743109) (lf 95117487743109)) (lf 11342749833) (lf 630851) (lf 139104127639781)) (node (node (lf 117108525703317) (lf 12080242740) (lf 117108525703317) (lf 117108525703317)) (lf 11879653521) (lf 119311307415701) (lf 1720445434923302974)) (node (node (lf 121506840682651) (lf 13893173320) (lf 121506840682651) (lf 121506840682651)) (lf 68723570860085) (lf 68725987057693) (lf 3309867)) (node (lf 12013854883) (lf 70922862583857) (lf 13134568226422339960868) (lf 3424615)))) (node (node (node (node (lf 1204359) (lf 3506559) (lf 1204359) (lf 1204359)) (lf 125906229436579) (lf 55530505183301) (lf 1071984270166999238)) (node (node (lf 3288473613) (lf 117658213859356) (lf 3288473613) (lf 3288473613)) (lf 90673421238057828838834188) (lf 15906513101) (lf 16040943847)) (node (node (lf 100615985488019) (lf 126456051843126) (lf 100615985488019) (lf 100615985488019)) (lf 12685058197) (lf 53332287348821) (lf 3391749)) (node (node (lf 10671579287) (lf 17047347326) (lf 10671579287) (lf 10671579287)) (lf 103916399599773) (lf 9298167940976811344028) (lf 3350935))) (node (node (node (lf 11074183301) (lf 12885426183) (lf 11074183301) (lf 11074183301)) (lf 56627600613411) (lf 8412670172895966150788) (lf 15638257833)) (node (node (lf 1543675923) (lf 116559507521576) (lf 1543675923) (lf 1543675923)) (lf 3288719399) (lf 53331750395921) (lf 130857454665904)) (node (node (lf 10268893333) (lf 12885450816) (lf 10268893333) (lf 10268893333)) (lf 1499305) (lf 14564384969) (lf 3457297)) (node (node (lf 53328528777233) (lf 126459138850916) (lf 53328528777233) (lf 53328528777233)) (lf 35738356211759) (lf 140202699579551) (lf 3539273))) (node (node (node (lf 40133852274697) (lf 17046757502) (lf 40133852274697) (lf 40133852274697)) (lf 26940786663433) (lf 99135754527527676485877828) (lf 16040943843)) (node (node (lf 46731190542357) (lf 117659287601196) (lf 46731190542357) (lf 46731190542357)) (lf 35737416605737) (lf 14698569875) (lf 139104127525053)) (node (node (lf 120407194820755) (lf 14362001475) (lf 120407194820755) (lf 120407194820755)) (lf 855787295844221098) (lf 14967070931) (lf 3440925)) (node (lf 7084274890716363292816) (lf 105015911309487) (lf 1013431976714764448) (lf 3244383))) (node (node (node (lf 112711552966797) (lf 125354526933016) (lf 112711552966797) (lf 112711552966797)) (lf 32438613270563) (lf 1679555) (lf 15906676941)) (node (node (lf 117108525670533) (lf 123157382692916) (lf 117108525670533) (lf 117108525670533)) (lf 12550840499) (lf 990909030104334484) (lf 17114710238)) (node (node (lf 6936696433977169445004) (lf 125357748158536) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 35738221977645) (lf 123709890977949) (lf 3309873)) (node (lf 1351717) (lf 11806492703664705601584) (lf 128108474179749) (lf 3211625)))) (node (node (node (node (lf 1597603) (lf 10469212167) (lf 1597603) (lf 1597603)) (lf 99517145063557) (lf 97926681079912863791333380) (lf 1908841)) (node (node (lf 5436219409) (lf 138548935098396) (lf 5436219409) (lf 5436219409)) (lf 103915460059301) (lf 15906611405) (lf 140203773485287)) (node (node (lf 7895918115861830975622) (lf 12482797626) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 34638307581975) (lf 53332287348761) (lf 3522821)) (node (node (lf 14966579351) (lf 126458065109076) (lf 14966579351) (lf 14966579351)) (lf 139101174472877) (lf 53332690034775) (lf 3473729))) (node (node (node (lf 188423) (lf 13422878792) (lf 188423) (lf 188423)) (lf 56628540137507) (lf 98531217785703672605851654) (lf 15638241481)) (node (node (lf 10403094675) (lf 126455112319016) (lf 10403094675) (lf 10403094675)) (lf 7449468967) (lf 14027432137) (lf 1728691)) (node (node (lf 10805780617) (lf 13893107776) (lf 10805780617) (lf 10805780617)) (lf 1482905) (lf 119311307448473) (lf 3277079)) (node (node (lf 53330676293657) (lf 139653412798566) (lf 53330676293657) (lf 53330676293657)) (lf 69823350956063) (lf 1843297) (lf 3178833))) (node (node (node (lf 110511187435657) (lf 98966247473176) (lf 110511187435657) (lf 110511187435657)) (lf 10920688686960707141640) (lf 99135754527527676485861384) (lf 1941613)) (node (node (lf 46731190509573) (lf 138550008840236) (lf 46731190509573) (lf 46731190509573)) (lf 97318524526761) (lf 6241820693) (lf 139104060407996)) (node (node (lf 981886983952629915) (lf 15302418532) (lf 981886983952629915) (lf 981886983952629915)) (lf 855786745484361882) (lf 1810525) (lf 3326247)) (node (lf 1335331) (lf 140200551866527) (lf 15504023779) (lf 3440993))) (node (node (node (lf 9961593105864873607174) (lf 92369446043676) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 10994736874783114616866) (lf 1925327) (lf 15906480301)) (node (node (lf 7822122132367603810436) (lf 139650057355316) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 12282388643) (lf 1540282755513507862) (lf 140203706269886)) (node (node (lf 8117414155484147122316) (lf 14227767375) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 68723839311917) (lf 123709890928845) (lf 3359031)) (node (lf 29140078370853) (lf 12953575613) (lf 1044961022799544484) (lf 3342703)))) (node (node (node (node (lf 4630618117) (lf 11543085063) (lf 4630618117) (lf 4630618117)) (lf 125906229502117) (lf 125908377215173) (lf 57731139051561)) (node (node (lf 14026940557) (lf 100066832859176) (lf 14026940557) (lf 14026940557)) (lf 130304007577741) (lf 778319) (lf 16040960209)) (node (node (lf 18143619768341) (lf 13893058618) (lf 18143619768341) (lf 18143619768341)) (lf 1396149973036613654) (lf 48933972287513) (lf 3178765)) (node (node (lf 18144022470681) (lf 125358687682646) (lf 18144022470681) (lf 18144022470681)) (lf 139100905971869) (lf 69825498701855) (lf 3178821))) (node (node (node (lf 1237127) (lf 14362402902) (lf 1237127) (lf 1237127)) (lf 127005875298467) (lf 8486430125394151096454) (lf 15638012073)) (node (node (lf 12013723795) (lf 100067101294636) (lf 12013723795) (lf 12013723795)) (lf 12819226795) (lf 14027399313) (lf 1024053)) (node (node (lf 32437539397651) (lf 125357211287616) (lf 32437539397651) (lf 32437539397651)) (lf 864791196094234776) (lf 15101272217) (lf 3473689)) (node (lf 123705863954589) (lf 69823216705567) (lf 106390194929471084095471648) (lf 3391829))) (node (node (node (lf 1155085) (lf 10201096216) (lf 1155085) (lf 1155085)) (lf 10920940892388331913224) (lf 8560262142083443769540) (lf 68726792233005)) (node (node (lf 117108257235091) (lf 105565196386356) (lf 117108257235091) (lf 117108257235091)) (lf 97318390276241) (lf 119311307530389) (lf 70927023595583)) (node (node (lf 15944730714125) (lf 16913031292) (lf 15944730714125) (lf 15944730714125)) (lf 35738222026781) (lf 53332555767885) (lf 3457321)) (node (lf 11208532131) (lf 9371810785588483047582) (lf 15504007331) (lf 3539297))) (node (node (node (lf 1695889) (lf 102265050841116) (lf 1695889) (lf 1695889)) (lf 102816082649251) (lf 1053962173398220994) (lf 139104127393965)) (node (node (lf 47830433718291) (lf 13087719478) (lf 47830433718291) (lf 47830433718291)) (lf 6863008549520194945170) (lf 122610110882003) (lf 70926889394241)) (node (node (lf 2080595991) (lf 15033172047) (lf 2080595991) (lf 2080595991)) (lf 68723570810909) (lf 123709890863261) (lf 3506487)) (node (lf 55528894308389) (lf 869299194305052832) (lf 61029942616103) (lf 3187075))))) (node (node (node (node (node (lf 1204357) (lf 3359103) (lf 1204357) (lf 1204357)) (lf 125905424130211) (lf 1728707) (lf 13208364209916567142438)) (node (node (lf 927837191354318982) (lf 10469629980) (lf 927837191354318982) (lf 927837191354318982)) (lf 26941055131685) (lf 5167947789) (lf 69826438291503)) (node (node (lf 47832447049751) (lf 117659958689846) (lf 47832447049751) (lf 47832447049751)) (lf 12148170901) (lf 999917878962077846) (lf 3260675)) (node (node (lf 10805829783) (lf 16912449615) (lf 10805829783) (lf 10805829783)) (lf 103916399665325) (lf 139103053652125) (lf 3195197))) (node (node (node (lf 11074084997) (lf 12214919222) (lf 11074084997) (lf 11074084997)) (lf 8412526037914533249156) (lf 125908377182341) (lf 1908967)) (node (node (lf 14027071633) (lf 109962437656616) (lf 14027071633) (lf 14027071633)) (lf 8707709974640019669132) (lf 1958095) (lf 130857723297968)) (node (node (lf 10330573011789929414664) (lf 126456320278586) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 855784546461073558) (lf 123709622509769) (lf 3260687)) (node (node (lf 35736342732825) (lf 126458870415456) (lf 35736342732825) (lf 35736342732825)) (lf 35738356244535) (lf 140202833862815) (lf 3424585))) (node (node (node (lf 40133852209157) (lf 15436144742) (lf 40133852209157) (lf 40133852209157)) (lf 26940786663461) (lf 57729796874309) (lf 16040960235)) (node (node (lf 46730922074131) (lf 109962706092076) (lf 46730922074131) (lf 46730922074131)) (lf 1450033) (lf 14295916691) (lf 1900760)) (node (node (lf 102814874558611) (lf 13423370312) (lf 102814874558611) (lf 102814874558611)) (lf 105016045559963) (lf 14967087323) (lf 3277083)) (node (lf 123705863938193) (lf 140200686117047) (lf 123709890961617) (lf 3473751))) (node (node (node (lf 95118293082253) (lf 116558433779736) (lf 95118293082253) (lf 95118293082253)) (lf 8560081976655523119240) (lf 876611) (lf 130307900350637)) (node (node (lf 117108257235077) (lf 13893009460) (lf 117108257235077) (lf 117108257235077)) (lf 12953460881) (lf 990910679573217476) (lf 14093889002892771967038)) (node (node (lf 121508719730843) (lf 116561655005256) (lf 121508719730843) (lf 121508719730843)) (lf 33539064438813) (lf 68725718556701) (lf 3375405)) (node (lf 15235080355) (lf 70922862583841) (lf 130307497681093) (lf 3457383)))) (node (node (node (node (lf 1335431) (lf 3539327) (lf 1335431) (lf 1335431)) (lf 99517413531813) (lf 55531042054213) (lf 1071984270166999206)) (node (node (lf 2214731785) (lf 123155772080156) (lf 2214731785) (lf 2214731785)) (lf 90673421238059478307602444) (lf 14832738501) (lf 17114718443)) (node (node (lf 118209782145171) (lf 138550679928886) (lf 118209782145171) (lf 118209782145171)) (lf 12148056213) (lf 48934106603593) (lf 3449251)) (node (node (lf 12819095707) (lf 117661971955796) (lf 12819095707) (lf 12819095707)) (lf 139100906021037) (lf 9298167940976811278492) (lf 3375425))) (node (node (node (lf 13221666949) (lf 12886007872) (lf 13221666949) (lf 13221666949)) (lf 30239724216359) (lf 1630279) (lf 1908965)) (node (node (lf 1812111379) (lf 117659019165736) (lf 1812111379) (lf 1812111379)) (lf 4228259887) (lf 53331750363153) (lf 129757943038128)) (node (node (lf 10805780631) (lf 13087801408) (lf 10805780631) (lf 10805780631)) (lf 1499289) (lf 14564384921) (lf 3490065)) (node (node (lf 53330676293661) (lf 138553766936676) (lf 53330676293661) (lf 53330676293661)) (lf 35738356211743) (lf 8265145767599913156766) (lf 3195211))) (node (node (node (lf 40134926016521) (lf 85772107743256) (lf 40134926016521) (lf 40134926016521)) (lf 57727649128487) (lf 99135164195684672269221896) (lf 16040943787)) (node (node (lf 29138736029701) (lf 123156845821996) (lf 29138736029701) (lf 29138736029701)) (lf 26941055115281) (lf 8043744303020015894674) (lf 16980476124)) (node (node (lf 120409073868947) (lf 14362894422) (lf 120409073868947) (lf 120409073868947)) (lf 855787295844221082) (lf 14967070875) (lf 3522845)) (node (lf 8265006124671624773784) (lf 105015911309471) (lf 1013431976714698912) (lf 3318163))) (node (node (node (lf 918828891648401540) (lf 126454038577176) (lf 918828891648401540) (lf 918828891648401540)) (lf 58827831877675) (lf 1794253) (lf 15906676909)) (node (node (lf 117110136348821) (lf 125356405981236) (lf 117110136348821) (lf 117110136348821)) (lf 12148170915) (lf 990910679573102740) (lf 17114710206)) (node (node (lf 8117288054694580748428) (lf 126457259802696) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 35738221977629) (lf 139103053766869) (lf 3391797)) (node (lf 24741763391523) (lf 11806492703664705601568) (lf 130307497435301) (lf 3211631)))) (node (node (node (node (lf 873787397950718084) (lf 10470088732) (lf 873787397950718084) (lf 873787397950718084)) (lf 125906229469349) (lf 97926681115943859833552900) (lf 57731273498697)) (node (node (lf 82209907429036952849055752) (lf 139648446742556) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 130303739125925) (lf 8707854109071898083468) (lf 140203773452463)) (node (node (lf 7896026205551489900678) (lf 13087752250) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 170428463505446) (lf 48934106505241) (lf 3547567)) (node (node (lf 14966841503) (lf 138552693194836) (lf 14966841503) (lf 14966841503)) (lf 139101174472861) (lf 69825498701915) (lf 3506497))) (node (node (node (lf 319495) (lf 1695879) (lf 319495) (lf 319495)) (lf 56628540203047) (lf 98531217821735768159698950) (lf 15638241449)) (node (node (lf 12013707411) (lf 138549740404776) (lf 12013707411) (lf 12013707411)) (lf 12819243183) (lf 15101206733) (lf 15168323762)) (node (node (lf 7969714099905612644488) (lf 116561118134336) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1581225) (lf 14564368537) (lf 3375385)) (node (node (lf 53330676293649) (lf 139654889193596) (lf 53330676293649) (lf 53330676293649)) (lf 34638576148527) (lf 70925010329681) (lf 3211601))) (node (node (node (lf 110512261177481) (lf 100065759117336) (lf 110512261177481) (lf 110512261177481)) (lf 10920940892388331929636) (lf 114912455614661) (lf 59930565189677)) (node (node (lf 46732801187861) (lf 139649520484396) (lf 46732801187861) (lf 46732801187861)) (lf 11879702701) (lf 12544200349672429617172) (lf 139104060407996)) (node (node (lf 981886983952621714) (lf 15435874371) (lf 981886983952621714) (lf 981886983952621714)) (lf 1548349) (lf 53332555817045) (lf 3375401)) (node (lf 2617548835) (lf 140200551833775) (lf 15772459235) (lf 3473761))) (node (node (node (lf 1187975) (lf 94568469331996) (lf 1187975) (lf 1187975)) (lf 102816082665643) (lf 1794243) (lf 139104127590605)) (node (node (lf 7822230218758660702340) (lf 102266795671606) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 12282388627) (lf 1540279456911376406) (lf 70927023841377)) (node (node (lf 8117414157133615890572) (lf 14228774996) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 68723839311901) (lf 139103322218709) (lf 3408183)) (node (lf 24741763391493) (lf 106115691421873) (lf 1062975421309026468) (lf 3482023)))) (node (node (node (node (lf 2483200005) (lf 11543830572) (lf 2483200005) (lf 2483200005)) (lf 125905692565637) (lf 117111478853765) (lf 1621353597059760200)) (node (node (lf 10805715081) (lf 102265856147496) (lf 10805715081) (lf 10805715081)) (lf 130303739076749) (lf 909391) (lf 16040927441)) (node (node (lf 13745439023113) (lf 116560715481146) (lf 13745439023113) (lf 13745439023113)) (lf 12282388631) (lf 53332287234073) (lf 3195149)) (node (node (lf 35736342749213) (lf 126458199326806) (lf 35736342749213) (lf 35736342749213)) (lf 139100905906333) (lf 105785658223678075989245982) (lf 3227973))) (node (node (node (lf 1368199) (lf 15033491552) (lf 1368199) (lf 1368199)) (lf 6715398561535624495238) (lf 8486466157489704943750) (lf 15638012073)) (node (node (lf 14161240211) (lf 102266124582956) (lf 14161240211) (lf 14161240211)) (lf 16040452267) (lf 15101206673) (lf 827477)) (node (node (lf 50031738724379) (lf 126456722931776) (lf 50031738724379) (lf 50031738724379)) (lf 1531963) (lf 14564270233) (lf 3490073)) (node (lf 123705863954585) (lf 96114251522628260181950494) (lf 106390194929471083827036192) (lf 3424597))) (node (node (node (lf 24740957921293) (lf 13087473688) (lf 24740957921293) (lf 24740957921293)) (lf 11342766245) (lf 8560226109437932765320) (lf 15906726117)) (node (node (lf 99516339626131) (lf 12080144436) (lf 99516339626131) (lf 99516339626131)) (lf 11879686313) (lf 121510330785941) (lf 69826438225983)) (node (node (lf 51129237069845) (lf 17046683715) (lf 51129237069845) (lf 51129237069845)) (lf 68723839311931) (lf 68725987057749) (lf 3506473)) (node (lf 11476967587) (lf 1581121) (lf 15772442787) (lf 3391845))) (node (node (node (lf 1302663) (lf 105563585773596) (lf 1302663) (lf 1302663)) (lf 1053937981860438178) (lf 1679437) (lf 9298226494919463764140)) (node (node (lf 30238650343447) (lf 109963377180726) (lf 30238650343447) (lf 30238650343447)) (lf 1482805) (lf 122610110881991) (lf 3162371)) (node (node (lf 4228112411) (lf 15301640271) (lf 4228112411) (lf 4228112411)) (lf 95509714816837451367415836) (lf 139103322218653) (lf 3522871)) (node (lf 55528088969221) (lf 565315) (lf 61029808136231) (lf 3219847))))))
set_option maxRecDepth 524288 in
private def p1724058 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ad417789dd14ae13ac00b842712da1ae44b88a4d118e2924533471386d6137c19488ff0666229c19a8861066224c451387e1106a25944a38311143a25b435c89710da6293436889d30b0a231c32588851492069c53383a5074e0d3448c436b89be0ca447f8333114e0cd443083311262289c3f0883512ca251c28586c50a6214944b589690876040c538801706d625c435c896d143a109c18886b30be90dae0818965128e29d4539831b0efa1c4c3e484f50b2616641b5897294eb1b4c368864913a529ce11482330c2225ba538c835128e0bbc18881ed143a07840ee820912da1844463896f059a08cc30c8257063629b64f6875689bf289c3f08835128e0c3c078801709be1b142728a6d12e21ae44b689e98bb217d226fc9470fc220d40788017060e25944f484df148a25b435c897113a6177c35b49e9944e27a2537c19102a527a636389e90da625c2536c4e30da529ae16688c694d30c640928a5f8eea202439b4a5380ea11ac39187ff0f5d289e51383311261289e4fa8a27066a21840d381b5110a25ac1ce853114a5289e1858a5f118e0d5c19988a7059a289c53383a712320e2c5294a6793e629964b78a638c4e1b1a52cc40b09d5289e19a886106ae1b1429289690206289c4b8838b12320e9c52c83ea944f14944b4853112d6142c35c86fd12da289c530c6b109b617d252fc35707360e641c38971110a24641d3833510c2069c52985310a4a25ac4b48a5d8dfa040c52dc3ef14b327bc18c4a5392e21ae4518896c948b176435b4a3b8cce175c51cc62f0be51f8617880e3098e0cc419a8333065224c443088a711fe29141888357147225c435c896d14ae1f84463838712320e9c51d87190f1e294c1f74a57834e06d4442896b0a6229562bc84e88fc30b3435c896d06ae1f8438c878f07e6294e37e896b14a314c4518c62f0d8d1f8626387750fc228c41d283b112e61bbc35b86810baa25bc11989bf0636185408186c70a4a25a2518c35713e625bc3118a3094771e043ba83a7147528e607182f1148a0c441ab832911fe0ccc45383311262131c1cd839d0716231c4428919059a28e41d383eb0f1e1c643ba878114770c6451d8342948b0ccc008800712ca251c1858a4512da089435c8a4d12e1293e24886d6949b1b44369866913a52916185832911fe0ccc453833510c20cc449884c701c6087446382cd149229144b58a358a6228d2522c1b5148a28d42858525144e25a251aca350d8d292e2988a3694930dd41b98971110a291e2c286d2948b1bf4521c971148319ac3684a2782060fcc3c787190eea1f0c513831909ea25cc51fc3a5147b164c3784a3b827203e40604a39834e06bc430896b0a6e28de2bb84e88fb31f6c3ec4a358bda13aa519c4c30a0928c641a8965128e17542f985f50d6e124426184c5087611f4517c6470c1927f6371880793fa201a3f2c7fb0fc9277617582ed13ba23fa3bfc7170efd28b631b85f2945715840d785ba945320244034a2787621dd451383190a4a040c4b44a27900e1dd41d883190dca03e408185930a0625a2512c7e10c05288e0c680bb0225288638c87c309e9287e2cc85ba943b08341108016943717543074a078986140a4fcc80b0ef31fec3bc49f790161fec3e249c5898a1ada1b5c83512ca251c3768691087a27144b889f90c2a27dc43086bb0d7a259c47186c706520dac37883310a6223fc1d2893112d6281c18c89ef140527f6404878e93af19bc17182a9013a1aba1b5c9f90c2a27144b886ed0d2225bc41a894706ae1bc44fe896d1436231c337821d141217e435985d9062200bc00b80df110a0ddc1b589d694370dd41b489d693fb18644fe4a19898614942804a0781f2040c50389688ee71c5c3b94a178986140250ac69d0b9d1dbe3b788050e7127de4e289f712e1284e07783109423019c154472b8f461c2e03a870b0e55283e2b285ba940f130c28449f993f223fc4e289710dda1a444b78681140e1bc2506c337114d282e3178a00940f1af44718333114e08cc503877b0e221f9c3014a098cde08742f94a07874a0c5a502c2c70d5d280e37e89fe93ef0cd44fb4a018cde17ca4fcc9c513f225c24ffc1b507dd27f619988a693f720143c84803900a200a4fcc32913ef1af447149e98c5e1ae44b649dd874e24624e2c6ed12ca251c34786930de227744e286cf0da619ac3388393071625b423e89e913eb0ca447f49e986260f6c0c78553098a27a24ebc931078a24624e2c94712ca1a3c4e98967138a19ac4eb49eb90121f824e2c94712ca1a3c4e989670d261b441cd839307160ca41ed8079138a27aa4f9c2cd04660fac4f8c31713df1e3c4f6c8090ee927ae4eb83330c5e0ba435749e98d7e259a4f3c007002208924f2c1e10bc1278e3fd879293c3058c0b08061027a04ec4efc00300ea1c043ff87228e0b000c381c7050e05277647186ed12ca251c34789dd0d9e274c361896693bb19ac4edc6c112d92766264850893af1afc4b647998e2e1e624eac6c311c5274e2b7858108f9274607c8318939f0f1c1e883a08f7b20143de49cd8ad615ec23e49cb80f201ec1ed49c98aee1b3a3b8c70f0ee1271e25f82e50d5927164b289470d9e122c260856b08f9270e402876e9383071c0de808688f311e400b49bf8466180a4dec1030a2a13da4ddc1070b3613d24dcc41d09cd) (q (ReplayFast.packedGroup 6 0x2e324e6c40913990e06170838083a714b40e94a8185de2a0211cc03704711a2e24f868a89631264258441587fe1052344c49f0d11167e24e859e882f0ffc20b40538066014a21bc039086d10d601c8434886700e421944b3893212ca084c03502112d462538b508853100c214405b8076016a02cc03b00b1130625084c0822b00f408a4119807a0462089c03d0225045e01e8116848300fc120423f807e08fa121c03f048516c625285b0899f101c267442b880610aa4f2c40913c9178620485e08b6712942d945af894a16ba21fc405087d10ee202843a8d33129c34c443d880a10f25a7c2bf169d2ad62528ab4944700f45114b8f887218325c6c10309e91c9e39380749717040c18d4a4d82062482380c7010005202611982588f0b1e6c3c2478190121e02052c0a514991fbe17182d7010d1ebe13c834c8e07050400187030e8911ae23586890f5e1ffc3f74b898a8e1bc25c3c6b10ca52e16179838d17012e0e1798b8184f60d325bfc68f0ddd2df624584950d552dbe32386ee85b70e0c5b783c507060b6c55d814306a20d3c17c8b4f0ddd2dee34886a68ea701d439087fd0ea51a5634a86ee96f310e428347278fe21c9a5bbc1fd11a12dd62a5834e96e7248c495859912412dc6033816c96cb19d43554b5d96ba2d92216c40308590e061c08b6f878a0ff25b6c6290d221ab2512c80914492dae34786630d552da620585f896cf042c2814b658d5a1abc24a864708f92d8e2a485470a012d86247848b08b92d7e10081f511652d76201840508b90f5e1eb83d9010d2d6e25384a10d5916462ea860c8b1b1644237858c96b303e42814b578d221bb25aac5d516892d4e07c85930a052d462ea85d70d312d3e327827e843308642f94b4d840609e41504b4b8b2a13ca5a4c6f70dc92d1e03381c102ed1bfe3fe86ff00051e7e3fc879e968b1a443064b438bba1ada5a0c4f30f161e923e2c103035213d4387c5bb0e1e1f1259fc6710d9d2cf63028b3b93d61d5a59cc37112851ece3d9846a966f27bc1f74b3585da0e1c1884b338cde17e2598c6390a721b1a597c12915b60fca596c5550da52cae2c284e8965312bc2294b2789d62c9635a831096471f542e04b21874e2c7e1f58b1d93de2c6258dc0ff01f6277a58cc10306312ba621886048e83147c574473b8ff61cea38bc7170e811c8e3918074962f0ca44884b1583fa1dbe181876f02552c4e36089b082af06440ab4b118f261de456b4b0f8c561b1a3aec52d15291c46388875c961b106c31a85f09617278c12e475b8ff61d6a584c21d06212c1e31085f2960b03345744b03874e08cc56b8a6d04b52c0628586c693c7278c3ad4aff86ba2bfa3d8c7b108d52bfe0d383ee95fb1d743fb873c8fbf1f7c3ac4afb8d8623d257cc51b036a049257bc56115eb146420784d695e70e5c36b4ae983522ba2578c40b09ad2bbe29c8aed8c6a1b1a575c51d15d301440954ae78cfa1b5a572c1f704b92b8e1ad83ec95c301b41544adf845e0edc18b473f8fb61cfa4e6c5d7139a1b3a56ec3eb15b7278c39d4ad98a5e1f820e9c62b03a52b5e119831695ab00d401b831a95a71864119825695a308cc30d8258959b15bc56647c38aee14c4277478b90121f0a1dfc075077e1c9c3f8878a959f02940434acd898a13b2565c3930da52b2610c84270be92b1e3478ac58cc21a92561c68d0bb618322d0c5a109921402560c3b107d92afe26284e6900327b440042d985b2021a2fec5fd0dc52af62eb85f081cf039c2754abb85ce0b6c0434ab9897a021a0e9c43914ce1ac430841cf839e01e40e94ab78122023c1f84ab58322153c2d8444d88a2024c22647bf8ff61efa559c3bb06310f361e6808702860f3c1a743cd84ee0f32558c41d0be12abe0a38718955b1ebc2354aab870e0d3a1e6c3cd06992aa64fd83f2954f0d6c4944aa593520dd44674aa387a60f540434aa18cd624f254fc5a50de12a761dd8942953709e41a943c381ca161426184e887830f041e14a998b321b92542c34f06a606245424a9787221b4a54ac6390d8d2a4e2c283970da514ee25d853b0ba52a461e483cb010d2a3e3618a8d8d7a265a545c36d06e22352544ca7111d22a1e35f88ee950b0af40434a838baa17c2540c39b14ff0824188474b900a1d2a53ec5d50be929ee33585f294f30b7c33986ae94ef172c2e9818b039929d6248848f0d9d29ce34886ee94e31b04361899294cf10e42824a57878e1bba1e1c3c3010d293615b8189010d1d3e38b874e8fbf20143ef4a498ce61b42521c4c509d11c3e38787d4944f084c13347338e661d0e3ff87428ed320143b44a1d8cf21b424fdc30313861e423b1c7ff0ec527764fd874a9297252c00b49d38976118a48bc83912ee021a38cc4c701811c4e48b882b002d0dae4fa836b12ce1afc4b687190fc225bc35d89710e260e6c463839312620ccc453838b12320e7444283570eea069c19a88608fc3188c3634775874e27ca38cc36b12ce1aec4b88713071624641ce8885072624c41cd88c706ae1afc4b68965128e0cd41998329060a0c2c3628861114e23fc0d382cd074e27cc1f5896f0f1e175438c85f50be61dd42488665063211f435b8103099225a2389c36b12ce1afc4b686bb1485137e51487d086d720d44b289470fc2289c198833506660ca44988861114e23fc26f836b0e26) (ReplayFast.packedGroup 6 0x58c26b85c100be111e2238b9f15be0e02508c939066223aa4a7c2cd1702142c4a785390a5a284443e888f111a06d45904a11859a03340d383f30f1e1e4c39d812b024a040c490894d12f20e9c5d4494f859a2e042858aad10fa20544438881110a0e9c02883ed0f1e1e4c3cb89ed0f0228a439d875b0fb22c644a3888d0a52223c0da8a110252031c06880ff04da1f364a7859f81fe2c6c38284af0f9a17042df85570b3d09b61a083430dca09b42a287028e571d140a0431592960c545db8bb9177a1cac5dfc8d9175f0cc447c472b975e147454a872a977b226c5ddc33111412ee645d8bb3866223025d7cbb3175d2ede42a8bb58662216a5d9cba117630d9c5d14baf952a2e725d6c7370e7227b43a58317128e2eae0b1822b00be0e025d4c04b008a27b44f04ba784562c6a5d2c12714be2aca5cecba1173a2e8e43c833110fd2e86489833111b52e7609e8b9b92820cc44794b238efa1cbc27b413d819a04f40818b230e6e049c5c9c0510e552c8e08189ed0f162c645598b91074a164c37888f50662250a0c0c73b164504f6363813d03522e74532413d8e5601443638615019a04ac39b87390e7a1cec4f687810e961ef438887d5173a29942b085c10b762bd426b8161095e06041ff8411027a04fc5cf8b931566167c3e687050c5e21025c9c0cd0ac2135c1ff85c109322e6c1db8b92973f08ac0f78258973b174c5cac6a30d9d2996476833112751cae498833111c510de24d872b086d0c564a58b81062a22f444e885710f6299428e895894cb0b340d383f30f261cec066812b00a2256654a88fe862b2e0418a895910ee21f44278875059a0e9c28e83ed173a22124acc95910a2147454a88a692b3256445f8853074e2bfc28e878f118e27b456b86c70c56234a4acc2cd14ca256442c4a65859a069c28e83f30f261d6c09089190d8e2bb43158925124e07e45694121859a069c1f987930eb61e3c4f6851d074e1dd4532831902421b1c30a862b0c6a09740fc89ac97032e5443b835b10f90c565c0831510ee21f443a82cd074e0fb45cec78f13da2b5c5878892862b0c54576895d8d7e22ca18ac95d062a22fc1d38aff0f1e27b456b8a6311a50c5606681a7059a0fcc3c9873b024a04ac02580450eb62e741d383ad062a245448d8b1b03de1b1c30a8256973b25840d389f3161e249a4b0c1a7019a0b341f987930e7604ac0258045024a1e3c4f68775128e2584363862b1306255c58d4b9b819a15842e084d709320ffc58d4b81970221dc43e8875059a0d6c1d383ed0f1e27b456b8b9994c6224a5cbc6230baa12462fa85f3092210a25c0cb81172b0d741b988be97032e0444c889f1152228c4538851074e2bfc06681a70f1e1e4c3c0873b024a04ac023804d172609b41a04b93963609ac1a04b8192ba2ab606681a7142328441d388bf12320b3402883f315b604aa508c3ef0f1e1e4c4f6873b024a04ac0228051009625144b189e1928e2c6c4b0c22b062d25764298859059a25661d383ed0f1e27b456b8a6310dd252e48f88e910ce22b4482888b1196252c4aa850b06ce25d44a483a715fe069c166878f0f261e5c59089ed0e761d6c4c789470a5a14a44b3899100a21d0409480c90e42253c58d472180be12bc390494b9196222c456886712962556198893692970d9c1d38aff034e0b343c989f30eb626544a580510d8e1f8430a899312a307e412e494f845607bc12a494b961e259a4a3c22f062d24be45488a313bd04660c680bb023123f61c68067054123861c68a10918b0bec5c08012914b0bec0a3834e9107175c35b485f85e60f441aa483f85f60be423b483190620d3a1e7c143079e0d4241cc2fb0e3120de17c8352906b1ad42764831829e11da40fc0130ffd205e20184ec844f0a9415086630cde00540058226900b24d413d800b126a09e413d80130fed0f361c683cc802f20fc00b47fd90961ff23fdc8130ff51fe641387f88fef20bc3fb47f190461fc23ffc83912951f9e41e87e68fb7211c3ed47cf902e1f3a3e4c8430f911eae42687aa8f53206c3d447a7903e1e9a3c6c8350f1911f641b847c880b0104202443f894610fa21dc4a3087510f6251843c886f126c21b4435893610d2219c49b086510de2008436886b100421a4433880210ca23ec83108f9005600a847c8017002c23e4013802611f200bc951002d1ff64ae80168ff7217c00b47f991fa005a3fbc92f002d1fc647080168fcf253c00b47db92b2005a3e7c883002d1f264aa80168f57258400b47a9914a005a3d3c8c5002d1e364a3801688ef11dc00b4405880a005a203c407002d11b623680168807100c00b44098812005a384c78d0e111d563c687548e931e343a4471b8f1a1c6a03ac7cf00e9000e3f880028e631fe439847a18ff21e823cdc7ff15591c063ff87008f0f1ffc3c3471f8ffe1c7a38ac7fd0e29060e3cd818280471e6c01147618f361d823c1c7fb0f4d1c1e40287068ea320143c147218fb61c82397c7db0f911cb63ed87aa812f1fdc04b47298fee1f9a392c7f70f51060e3a88182812f1cb404b47218e5e025a03ac72900e91c5639080748e1b1c9403a40238e2a008a383c70d0045000e38380028e131c24001438186ce278216dc38105b52d765ad8b5c963700d458d43cd85e60f32235c49f08d52c1628c8b048eeb0d6c3ba4b918a22))) (q (q (ReplayFast.packedGroup 6 0x48617f833c80e714a4531405d8d86219a024c049132e21c449488f300ba23541ad807302422252039c871074e1bfc3c789ed163226843c0835b128e1e5c3ec87930eb61cec51482cd130e256c424899702b20524285852d0a5225c44d48051036a04a409580fb01a201cc3e64149874e1bfc3c789ed082101ce1368073051d01761d38871132e017444a81a7019a2bfc3c7879313da1cec58c8ad715d626844d98971020f18ac04bc52d0d8d01761cc894b0732265c1d38871130e256c42481070a16052458c8ad7134226cc296852912e226a402881b500ba26dc04b86270d2207640bb80c301be2bac3fe873d0bba1c945048b45135e10bc127c61d08a10766033806d09821ab414e86a4812f102c20789af0c46087453e405d836a01441d38ab3049e0c5c1f8822f04561e4c3ca873b0256030c06881771636017425780968293142c1cc83a710e2261c42489970eee1df43bc87510e7e1cbc4058149135214a429c89a112e2040c5c8805109ee049c2c981290862030c0d081b1136605c409c81d516ae26da0eac6e3068a0acc32280750fe61a220a4c9ed0f1e1df4397873f0ef61ca42858159074e21c44c4898712b621244cb85b5036a0fc416382d10596076421b84f102062e444de854115f204a42cd84410186031c068824d04a601d4385870d02e205dc38287f30f4601b40ea84350ffa180c0a480130c821a2a21bc9b70b6a1f6439f850b1312261c4ad8849134214b44b8805115d604a406180c701a205c40bb859f00ce01b40ea84c10ffa2dac0a4801283b31de4405877d0e7e1dec38887770ea2142c4c3895b10921b9437185990b3a165c4d080750e4e14b43f9874712e21f3c0288aeb068a04a4068864516361a240ec8ad0820f0e6414283a7020e104656b8a631365041e1d388710ef61df44f687110e521cfc39787d90f1e041c4db86c7082226a42e685930b4a2e444d044118c2a261c4ad8849036a146c1f882cb0c4e18e431789b312e226bc119805115d618140948259018e034421881f30b3d041e3bc880b074e041c37289a90b261732127c51d00a20e9c18b822f156603fc56b8b1905a2093c147843701a2104240fc7250e79041e3bc880b074e1b942c986e313da1e3c3be873f0eee1d440ac8871130e212418981b50a3616642ce859707e2268416882cb00ea1c9c3b287470f9e0d14322827503aa207c3fe4049809220b4083494b80d603ac0bb482d873e1b5a40fc0df099605c451185028f9f050405780fb0249104609584110e7a1c9422846d78ce61b5a083c0490626041a024c7cf00911f7e1ce86d28f9f0f7c18986d3073a0cf23e2c013002a1e9a3cec7df04b91c1e4f68ad68dff0b34571404986260122090c3a7129e04844b08aac851f0eec4f08ab2820f041c383828f0dfe225449480cd06ba069c1d383ef0f1e1e4c4f6873b16322bac4d0852d12e11bfe37f879d04e221e23cec3a7019a069c57f878f0f2627b439d8b1915d61b4c1cd88e30a5a23aa147c8e904e2265a083c107051e1c1e438827110a90a3e14789290dff09c446d4367802a004c389428f851e21e41388894862b005400987ce851f0e9c06681a715fe1e3c3c989ed0e762b5c57583df0d8e0cf413889b30c5625c2138c39b0da5041e48f886711160e9c57f878f13da2b5c531899481ab005440f404992960c54024889b113e227443a8bbb00c32144066850b074e069c57f878f0f221e4c3cb89ed0f7a1cec3ec8b19025622bc2968529114e22c42b085c10892135a024c3151296012445d8853117a2ecc43b80cd117e142c5c083a7155a2bfc29c852d0f26233c466873b02062be2024c3151296012446c885711ee21ec5d7805f86ce0334480882511f6142c16681a707e61e3c3c887930f2e1e043a587bd0e761f640958125008a014402588ff0a7214b448489070ac203f408085c10b76058c26b85930b32121435f8911082a1bc43ce83a50e2a1bfc138834080930c544a587c510e2216442a884f176a0e9c1b382cd07da1e3c4f68ad710de1e5c3ec850b009214e4296886b10d215840d785bb0b2616645084049874e0d9c16683ed0f1e27b456b8781128e1e5c3ec87910ed228a4431881110ba142c430882d10d614a44348319062e041c082822b0d9e0124382805f0e19012606a8061082201240fb870680bf195402f828f03f219ac4364a658d7e21b2416c86f074e0d9c42e8561035e17042dd84ab0b2620b4508cb5710e520b61a086e30b2e09bc23547c59296253c1db4447845e2e9a1dbcba117621f145d0850b112a21244ad8987019a111c29c852d135226842b081a90206049439b8739175a27b43a583b717560c6a3e2cba10a162e8c22385390a5a28444168103019a29942b081a90f8a04942c985990e6e27b43698b1907260e9437888f4905b040c066882d125a24cc49d856103521f1409285930b322eb44a18b93874a1bc2223cb9b019a142c2238bb71726040c5d281270e6e1b4c4f6878b07262c645c88a3f11e92ede081893100a22e94093894317531cdc4f6878b163228fc5c844478a1628442948a6517522e4c0d48561019a04ac39b87390e7a1cec4f6874b0f7a1c443ea816309ae16ec2e0805f07fe127419888e31042111a5d4c1a90ac20334416892d126624c402887410e6e1ce439e873b13da1d2c3de87110faa) (ReplayFast.packedGroup 6 0x28d62118531123a13a45258a550ad20e8c51d83669003278c12d4155842e0ca447b8923146a0cc419983351226227c42c81b518b60c44400841d084e246428f805117fe1c4c26384e902aa04a439b89ed063608cc49381678baa1ada0aac4c701f2040c38c892102ce152c281819102a92ffe4158217124628d419a88590666227c400841d1232014428f842318b60cc448981b5065223dc48e85d917fe13a45a180f9020624842828503087a151c508865f00292d0e094873713da0c6c1198b43124d2ffe48e84c3098a248400a810302521cdc4f6878b16320c6c5b984f5074a08a42c98bff03d5200610b8a3518b60c441ab833510b20ccc44f833112260ca447b84ef09d630ac2aa84c30a9217d42fb892118aa188c32a81031252249c37e82330d96200418d4c5b8d6a0bc417784eb084e1c4a51aca3518b30cc44894a35865223dc29b88590a4a24840818533105610ec48c81b50a160ccc362889f00a204a439b89ed063608a411989270bdf17543084217905607b410b8221043a083444f88bf0e260bc426385ef12520cc4194891306ea0b3451a89230dfa316c29986c50a4a316421d89270baa309262dc4eb0bd21ada62cc5370a66216448c81b500a2186c585cb0b07e517be1858221041a1c4c263891d0bde15bc2c0836718af19943684c55923a1b342c085f70bae0d9a5c6c58106cd2dce4908b73171917be27685ef0da929ee3198a7a98a7068c1f74c5186e20d7c46d4c4f86520d6447942c385820b0c3774c4985763122626c8a50ffa1ebe17c87ae98972c6460b8b909893078c13f42d985ca0b62623c6c70c4e18e421e49ff8df627fa622c3b106311c7e081812482ff05840b1817f00c61c7c3914c4389ce13a4620c02f085530fe2b485a30b9930f602280c9025530ee17a82f7080530e608080fd13bd30de0fc8c3595a61c1c3ab4c338c3608cc618c6050fd630be3bf8ad696cb0b8c25c8b64985b10742fa8c2b8d6213aa5f1c2330c061a045f1831698531cec3ea4c278c3610c422984a90d4a1a043004c2196aa1a446104baf8b321b825cfc78b145213cc5d786e0859f014430d823315a22e7c18d825b03ee0b3c58d4c258c221834161823e984708745994c2189fe1bca60fc5d91411307625d85390ba5306e06681a715d53066591831a982f1cbc3be4c0f912603ac6074c1590f603ac3fc4c138732037c188419d827606740b04c1187762a644fc8b18981f224c06f87da981b17545044c0b81d6037c3ff43458c8a0d121dcc0ff0771302634786ec980f0b2c1d983ec980b0d7c1b288dc8d0b1a143714c0385a206c41f94c01911e0e644674bff8c9e1bd25fec2f10ff12b5656a8824908325fc4a9884114a52fee26486b697f31e2c27b4bf797ee1c14572c04515c92fde0f7822b04ad2fd618b844706312ee65dc812897e7176420441d784ba075c12d4bf183da09725dccbb904b50ee61dc831897df262400a800b00261ff206ac97701a90ede33583b697db19c421a41a58096069409543b7930219c400a800b076d2fae33588ee97d319ac4684be78cd622425f2c67d0cd21e525f1c3a50ddd2f8606f80eb0e252f7e1ae8bdd835e0fba5edc3ab0dfd155e2ab85ba97b300d4019812897af0e4c1ce887e97ab120c24084d697a70e6c1ce887697a3101c20486b68933126424e85be978f2b5c0ea4bc585960ea41f643bd893e127437040618b3a0ef2024c049113e22b445b8bc517a222745e68bd300c22f1c3634bd38fbe21d202fc8ab00bd2f4645688a106622f325e7c8ad179b1b0c44d4bcb8d02183a5e4cab314be2be25e2cbc50652226a5e3c62f12b92f1636188ac80bf002c00a80130f510126024805f121e265c3618bc3865223ca5e0c62f177f1afc4d743bd877a1b9202fc04900be241419487c4977b0e5c44540d5801603525ddc3ab15fd017e361805e977308a407c8326976f230419588bc886b24d421a4bb58a5224e25d9c6bf11a12ec631c8918862b002c18a4b7783ea2dda088c1110a092ebe21786810c192eb62fc87bd15e12eae0fa8aa8974f0ecc1da870c80bf012402f87c497470cac46e4af58c5e2a224acc66b0d9d253e066856112b22c1202fc05f06522efa02fc94f0652017a3d1c6730f45256639c87bd15e9017e47b86d306ae0e6c1ce88bd10f60b3402f81a7019a0fcc3c9873b15d625625d0c6770cca1e525cec3ab15311e564738794973702cc08a4b6b836a069c4474b579206005400580130ff12c1e28d8af915c713d4556c78b0e6d29f63de84d6822304442d885009423175458349e19532241a4a7c6c3129d25864fb84f28f67155c2ae87b2929f215c4a5c32910a9251e3178a64827b12bc25587cc8093012409e89970d862e6a416c52d15d904f6024813d123e1b0c5d0436780160d9a3e7c0750e4e1d943a38275068b05041a247cd8b2e1674529426d809606cc095413d809209b409e82ff0f8b1b3c3358a888f472324338859f80161f121dbc0130f910ace3618936827b0acc2cf833111d222ec3698357072e21e41db8a9511c6147409e4795802a004c00587f08b3f0acc49b88c111ba1b4c1ab839d076e2a54498851d173910de35f893c886b0054009800b0fed10463b087ac856709c446e829d872a1b4a136c85b0662052602e88548093052402441d98a521b1a0a4c31307be)) (q (ReplayFast.packedGroup 6 0x31940ca84e9190b151c2d84c83820610c427b4c8184b629b418e4c7f818e03443804b25873203bc5928a5483ff0eb43bf876104b2096c0ff81f305a22c6c18d4c7d81ca13ba63dc655142131e62cd859514a531de28b812898eb14cc54a4181830204aa639c3b3076a294a638ca29169131be1f78adb025131b615482a10c960a0a635c1a9141d31a63168612973f17545cf49f78dca27dc27c49e98c5e27a2633c37507d920a641484f898cb141428081950166044a631c77d0e5e13d2630c43f0a5a10f25c6cb8d0be1317e30089eb0f49317626184e68f0f1c8c3c3837e98b7176c35b4c598ade13a262ac62f0be2122435786a505721a62619c0cb0e81306635786a505722d425ffc51513fe28843c74b018c722c025d8c61103ba30925c6c03108512dce21886009687164c3764b3d8a662c3a580c53f0d8d2bf60da83f094971a043764a398c021fa439784f2946b149436349258636297c093491d8726290248cc62303b124561198b8a8bcb14c4363444d859a30da0c5c18b0b6505560aa844d123e1aec36186bf1252246446d444d889a236c36089250c5e113446d86c1124a1af42f2892889bb109c01685f8889b11340aa80e301e21c4a226c4dd122a24a435c844c922b13740aa862f124a1b0435f88db123e0c343688661122a1b4a26ec15509ba216448e8a3501d2039446d86bd0d8224a449285d9148219ac1d0820b0be528d626e8859123e1b0c19a88da923b137419c8858923713d4556812489bb1b1c48e892902360024008815509ba247c07b86bf12330c34520892489bb1b1c48e89291602246c44f81550a4a137429884e50a66248448c8051146a236c36089250bb219ac2f84a359236227c0aa82ef06520cc407788f712262dac0818b42923b055435d86bd0d72247c46d892509ca176410685f4923718ec48d89250d820ccc46d491b8666236c35e86c31252247c2f2c5e502a9245648e856f171917964ac84e30d8d085e0d4812482ab055448f86c311b617940aa891f0d86236c19a82168f3b10c4619421782aa247c35d89290d7e24945208155123e1aec49486c311b61afc49282170662244c3ce8915065223dc335892310b206d41ab839b061622fc50889f3124d245619488f70cd60e941d8892b12b21b445c4839d0616162c415c48f0bf120a639787e88f3b055448f86bf089b18bc492421782aa247c36188db042e0cd442c421782aa247c35f89250c5e1b0c46d86bb12521afc4928217073a21f41c98913034e033419481d911ee24842888103024a1cdc4f6878b16322e441d283b10b261bc449543678f260faa10bc6d30da215ac10b415582aa249435c8929089a0d9c49183a38aee1b4a1b3c155124a1b0446d83a3066a21642618921065223dc0818333113e0cc448986b1105616d40da851506ce246421d8bff00a2249c09487370f16189c5a28b7286cf11340aa89250d82236c19a88590666227c19488f70d7224a41d183311226131448e85330f3a0d9c2c0841909dd1e760da879d074a0ec449586ef0c8e1b42226c155124a1b0446d833510b20e8c2618921065223dc0818333113e1ae4494833112260e6c1ce88bf10fa07e416681a7089a15dc26c89230d8e145430a869500a22ec2226c155124a1b0446d8333113e1ae449483a30662244c1cd88bf059a07e41ce887d09862484262891d089a1b3c53a866106cd1f5e30e80510d2b097457e8128889b1f0c27789230a1614dc29981af10b2246430e805104ba1d7c39f8129020611321d1c155124a1b0446d83a30bcb0ccc44f43a382aa249436088db089a0e8c275853710b214cc48c805102aa249435c8929123a2b34276858106ce292c491858510fa06a429289210a16040c5ff8129124e1cdc4f6878b16322dcc1d286948747055449286b91252292c36088db123a0e8c299841909d215bc2c2836710fa0ca447b8333113e316449181af0bca1e765318661124e1b441ab839b13e622fa2f2c3a5076224ac377864d0c8e1adc18286d087470e8c2f28a628bdb1c943eb45e59232102c0aa89250d7224a436088db0a6e138442c86d30d9e2b2c1cd8655122622fc199889f03f2187416680510f3a1792226c32911ed0e8e0aa89250d82236c4158927087a0e8c2f6844d124117b629285010a0a13a40ca848f0856001c19483350225113648c8155124a185c36088db0d7224a448e843114ea0d9c33083290da223dc1c9839b122622fc199889f03f208cc1668b3d15a50e8e48c8155124a185c20586b91252292c49186c111b620a448a891b08de15bc21584e90032142c29b85250652216449088f70862040c4de87cb0f8e1b4c56587170efe1c94394839d12261134302860110fa06d415a8235024a2c6406283af13bd05560aa88db0d7a24a41d1856f12b10e8e48e83a308460d9c2eb815511b61af44948217147205541d185ed11b61af449482170d8e138436743a382aa236c35e8929159a085c1d1862f0be128be105821f08f10e8e566891d0d62175c5c684ec842f2474332867706cd055648e821702aa14c462d8331062228bc3e184ef185615e42b485750bee0e8c3338366945f20ac10b81550a620cd442c8333113e316c1888331065223dc48e841d0846246451a86b109861314490843b06ce040c28b8bff124e188c5178a1097ff08cc51dc4311831) (ReplayFast.packedGroup 6 0x3c10183c1031e1fba1e0c279071a20da160c6671ae1080e14f82f91ae609e40078009107e0e341018d74853f09e40078009107e0e3417c806d00ce00541e08aa30bbe20dc0c783cd07ba0b04162829f0ca5080e13c800f001220fc1c682f904062d3447e806d002a177c41b82c1031e021a6bbc67d0cd200526bac2a50cea089a4fbc8b1114e22bc45b889d116a21442cc84310dee040c4fb4d73841233026b8c67b002935be33182a493c327844844d6d8fde0a9220cc4190b06139a6b5c41f01da13aa554c0cb034e2aa26b4c52f0a7e10ea6b3c6d1092a1b4a027c04f165135961dd83169ac70014007878c953715bc2c08b56907f0e340a5883f153535861e2834c9abf15fc3694d5d891213ba6adc62f0bf21abc363848908b613026acc6b9121d1236356848d0d4d355e3178d469aab01ac1544bfd85de2ff20d9c1b3009604a23f9c0750fe5354e02888fe9aa31af446c4d4f8cbe17ca6a6c2fb0ff1352e35e890e9a93243c6a3c6b91215351635f890a9a8709dc1504d4182960d3a69fc64b069934f636886710cc22d5c2b986d2991b19843684b6789962d9a39ac7270e6a0422638c9b10762242a55ac9ff18e21e3a52bc2f3098628cc50c8111007a2ad44e2854706aa07a468946978c2618342ee8a570d2e08fa3a9c66d0cbe2fba0dcc7530371308652f83188c1f1a445cb8c210baa0024646860e86cf1d6c1b34d398412086c3fe4c31846618646184cfd89d233f467d49518c3a2542699c12914be0c72617cd330d8e18e43178627087a26bc69c88f3066a0ca469d86bf132d07fe119805103fe30ba69dc4c3142e31940ca8cfb000e044a69cc6c70c5e34de36089ae9a672a546994d358d261a9a699cd311466265c5e086c69a63298c21e4d2f84522f2a696c6750cc62fba695c14b02e934a613d86630d1a194a693c14b0aa5349635885f08a6b2ac420e85351855348e2b786ce98ab19b462a414f801a053a51bc4c3146d348601f80410c25347e25184a70c252ffe2cc8bfe9a03145c680413d893a04f263cc49d18f1277e01b89de987300d461c47cd893a1f32689c6b11a2530863108c20989b0e346264d1d848a0122390c1ad0e4124be40c892e9907143c6414cb78cea32da04fc639013d311e0208c4698270bc46094b0d8cda2c325cec6fb1739313e1af8c4e997319ac65c4c0b81de302a5f4c67317d1167e464859e96bb0bb45ae4c618082318221fc041087d10f6020843c82cb263400581649a3726dc68cc39b149110462088452995f088465785f0903f207c0944a598186296268bc27b06a5337e33486d0842f040c28a8216966f2cdc18b4bf995b6049224bc38b0da50a5e32a86ca852b10c428b812505232fe439b4165931a005400987aa81571e4c1f8406580ca001c0188027052a0a4414b834f0156125c0b2815290631664625414f829e0bec008800708f620c466f83528c4b18942f7443b808210ea68ac0ed0fe1344e27384e9005e02cc2044ba18ae62e82688c46f0a8e32b462084e69a1f12bc0db85c09a1b12bc2df4d0b871a051c0ba4d098c2e2ba2683c4af08a91b8637b86e09a0b1a9c356848d014e130266cc6af19b21ab2676c89101d633b2681c3d10ddd33be2388cee96871a045a14d018862040c414860099ff13fc3764839828e20e267bcac9084e33dc2eb8cfd8b0615c40054cfb89d613a4247842a99f3193435b4cf7959203b435884ec99eb33d4479836111a933d61b283691175063605d818c99e70ecc34386e299e306bc4274cef88f6162a37acb4f0de909ce35f841506821e7c1394ced8f92037c4484ceb874a3222674c2ed07160d3a673c5550ac21f7c43d4ce58d7a338e35c88ee99c313a427380e30805337e15e827e87930f2466ec6930ddd336e25384a50dd93366323869899ab335466b89910a2a263a66bc51b0a22266a66ac86710d614344344cd38df62a62668c7270e8e05041a147b1836a332a0c6c18d0229033e0678047025509ce3d882730e1928de2908a36999f168c378442d805210b206bc0d70196219a555c37d06de2502444c2ed15550c564448314999b10c428985991471310e26185210aee310a567c185159d332e028851f02550b0615e82c103d5332656b8b1910dd14ae23e8013002a101c20287e70b4a1424280852b0225330e00a8cc2998f004c00580f2998b08cc51d4cc38026002c23e82fd17a133061cc8a128ab7156c2cb85ba997f32cc5398abb07922ae234bc69707921bba65ec2b1055a180a3b5c7010ed532ee33983a0997318845414c0d8c4230320e2c5870ce21b520ddc1c5037532de16f8ae0837706ec0434ab996da32cc55c4b558c422d5265ac5a50dd932ce3488cb18dda065c3774145828a154a657c42908e23152656c4c30a4a13a2655c1b50dfa0fca560c6f9158132a62988ca0994f0ccc6284ca58d06294a651c80713fd328631d86c6993f10c427c49df845e08ac4ef4c9d98c60c6a64dc19502253266170866f0be217cc357821f091210a251dc1030a2e28ea64bc7cb0efe0c6a64ac627191d324e2d285010a0e132c08981930de12d7617782f10e25027e29c84bb08ba118c0148059013e028460e85d10a8e2d72648c1b5153204a438b880e991f1a445398b450c261774646c2c1047d322e119831a99131b9426f85ba990f130c2928a191466)))) (q (q (q (ReplayFast.packedGroup 6 0x32e433584290062284202dc07900b5380e35d8970900f2f7c4038b9c97570b345d54e018ae2160c3ca423d8bba08f26ffc0e301e22f426fec147018137be6f786f09bf716046f44df9805e17d26fbc357143a1b443698665117a376c1bc887a9bd3002c00a8de89beb15542dd48c588fa2312073c42701cd37ce25e8b6c9be316b43794def8b5a021a6f6c6ed09fe18326f5c5a90dd937a600987fa9bcf002c00980150f9137961c786d08a57002c29545ef8c4617ba63ec58518f902a635280a90d4d115e5aa866b197210ec22b8dbc847b08f43084de38b261bca6f0c055010d377e2b981648c5b18b431f843c980b0bfc602436386c60dbc1ac887c9bbb003400287da86cb265c1b2891e8e270d643894ddb8ae6161c5ab410982fa04226eccc6509d5375e2c08dc69bab0f4417983269ba7134449a89769ba305c40ba8187013607426e7c391069d10662618523083137362b781649abb35742e94dcb8a42108c62e45278a4e17426dfc57b1b7d37260058013002a1f9a6e3c0130016005400b4dc58016088a211c427084611f400980150805370e009801500161f6a6e0c5811b7f19dc367467b884619ec2fc44258b06109265ac691196905ae2d284c30a4215dc51b85031b0e1b4c2e680b302d603ca6dec6910c521a926ddc0150f1936e617986b69b6f0d6444f4bed8cc22fb26dac03d008214126d9c3d70de21bbc2d68693010d36c636986690ae603526d7c6d10da61a6c33087a30a8e1bb26d6ca49118d27662d489d89b571b4c1fa86f09b5316942838323153d369e1918a329b4b15dc6204da392de145c4cf4da19b42229c30b88b49b43187430c896e9b3f13842fc85f103c21acc2eb801308fa002c5e84d9d898a31026cdc4c500bd366653986910642184a69dc4c31a7614126cbc39f148d326e27785eb0d9d280664d85009373084c2ea8a00853f130c4dc407d80fa0a7a67ec07d19f935de03e8d76823301f408c420380fa080a567c07d159d331e03e8cc68a5701f42954cc380fa330a67bc07d19ed2ae603e8ab8837701f40dd4cbf80fa32fa16cc07d05b1002e03e800a802701f4009422780fa089a00ac07d0029029603e80a487af01f41eb4aa380fa2a8a548c07d15210b6e03e82da8fdf01f43f74abb80fa2aea4e6c07d13992a1603e8a84879b01f41e6408780fa021a4e0c07d138136562ea866f156130160aa8359180a250265bc211196d364e1ab8a489b231a44449437b951625041bd88c0884b03b421284ee95572aac44a837110fd2ce659c89b69b1f01f45ba8013001611f45e84d8d8da6359c3688d5f0ad60c54334887686c721fc1b18154918b01f45c188c500162f426c5c585126a09ec43b4d898722291a6c3c4e7005e13a2620c4e709d229d46204d858da219cc45e4d838da219cc44c4d7f94c624326bcc51b0a3a25aa481c62d0d8d02de05b82f90ff10c964818439064926e629189b8864b28cc19286109a4f13246934733931e1afc4ce41098162050439981089ae318bc0ec4d29934230bc4d485291341295e65680e101da1fe42028a569a3f2fa433788d49a2732b44ce4cdb936623544c6c5db1a51261648789050b0a21ea4c0c24d025125ee5f486d0890716ec24185be92ef265c44a85830ae22fba4b2ca49119524d62c2856f0b020c5247ec3ab11f9240e2ee86b10872148c5338a17022200f42a38d1291fb0d641f748e78b32318a455c3850da121962998c2c894f10c427944a581d601ac0ba44a3841a0884263840689432c7457e423f93da2c6203ec4a1094e01f468f89811ae224d4251886506760cd419788ab11ce240c11f81fd130a1aac1638cdb11fa2632251cd1f130201f425084a70d4a18ec3138639115626144b284a312f633146bc89028947347c4c084a3094a25da6b8cd1f1ae2260211fc627047d35d62188c309aab03e427c4d1f80fa1284253862f0d4932ae1d88ab4986f00a402c4bdd83ea0c0a5adc3a717bd2b061b78bdc9313087459a48c9859a32aa23ac233063911ce1088d54810b03e4284407d93120914239847516b626041db866f0ea618bc4648c37120601f44c68ac10d7a239a03ec08500fa128425284a70de61ab41fc82e8958318bc6bf89850466347c4f8c2cd06ea0ec44f88ac0986f18bc122808500fa0cac6ba4b5b9312360c5ad8c371af30ca46bc4977943225da6c0c241064d30de31389851af2232461b82cd1a3f0cc449a4c379206232425284a71ae224d461b83a5076236025adc24516b508fe2518085094e183468f85dd047d360e23986730d7234b24c4c989115535fe25184a70b2135ee1d88316931335ec6bf86bd13113606379898c9af711cc23a8d7b076d35fe19988e69afb069c5904d758942129c6ba4b5b810a01f436088e716b60cc41744d7b866635e636088e69aeb0ba435649778d7e25da6b8c6c10662239a516c6b10a11081e2ec8207145935b629c852908752e3e3158b8e986b1aec41fc6b9132520de4c980d310d90b0635c88b2853f20dc1c68279053e0b0433a82a68583003c101838d001220fc13c829f058208245444837871a003c13c829f106e050c6b6800f001220fc3318014969b1b0447948fd876230d21eec9ed145231141e0cb530dc90a7e1c6829f0f5d0b0610582c1054d04660c780a5056e021c050813706460462101c38d0f5e) (ReplayFast.packedGroup 6 0xd0c05687470eca04660a0846904e902de05b8203071a1bec71080e502b20bfc268884b1342046427484eb0b0615c44bb8e7b080635ac4b8879d19b504664258203071a039435a84c5098e101c212806b001609ec1a683530232089a098c029065e04c409bc3b11a9504c60c780e5195a15c42c18bcf098613ac6da815900521bec268832f1a9604c40b78c0507ba1e3c36083ef0d7a066c4bb89af0ea618bc29a842700b7175c2f98a2f02162d9c09b805b0b6105be07284c309d636d406d838d0406100c035800b006209ec33182a682631bec09880b78df6388404cc6bd11a900a619780b7113a063c5e783c3115e00a419a889a805322741d886fb005221d4037cac11cea1e3a014c89d05fe0ec437d80e518fa16146c481551b6e2e7440787990efe1e1447e8c450686066c07c8139026e05c40b7802901320e7c249806e87870ec437d84c307860cd443a889b158204c61ee878e816f02dc0c78bcf065e04c455881551c8e2cac73884ad17cb0cd443c4b2b82aa1bec59584c5066a06ac407879917b622ec5f28e1a97330cd446c4ab18df60cd446c83b117320cd41c88e7e826302dc37d818f179e04c41d88ab102aa362c6bf878f158222342cc8a631d2208cc4494d8b87621bec2c286c11afe1e3c7108be90d9d2ac61d882ff0df636246bf878f156135fe36083b10df627b45148d7b15ae2a643718229133e3a5c4ce4d4d871e1ad426284c702a6362c13d86d50cfa0c520a9c34d02a60d4a098c0b7031e2f3c1978d4d1c8e394c43d8d7f06de241c48088fb104a17ec21f81ad11fe1b04485841d0c6a19ac29a813108c1353648386fb1a9a22f47178155095a365c43d4d4d9c421e3c51489e0816f0cd40c78bcf07861bec19780b711b20ec45ccc3630f1e1c1c742436390f20d8c558ce19071e39ba05bc18f179e0f0c26186fb065e02dc1d88ab107ba1e3c5608b9887bb0ec41ee4ab187621bec2fd823315ae1dec3bc872910161b942c98a19085e10f43028615012d23de2ee8ea2816f0f0c26186fb10f61b0448580e7016e391c47b878f14521b942c98a1916ce1fe42ec8ab10fc22432558c5fb087a19ac06ec635156102de26180e71a9a2a6c65680dd016e29143fc4d4d8bae220c6a68ea385f21ada403c1af06ee0fba256c6fb100d11ae344846b0fea12b43854ea193da28a41e0831897bf387c5ed8928917f23541af88be91ef1bec7238bdf11ed3a7e2b9837910fd3a7610f87f69d371b0c46e4e9991ce0c6274bc68115eb188c50d418f979e0cd457a4153831e054a74ac62f18693a4e19a88f29d2335944fc86e495eb2bd43634e8f87221b4c6b386d10ae63a3633080d49d173a0c744ca4911753a1e52488d09d0b298c4784e83873a0e7c45d4e818876398273fc1c50da61b442b986610f2939f633087a29cf70bec0a38d1700252de61198d648edb01d43b682d28a1b166428649d193da27425acc6b516b20c624e8c9d116f139e610d83109cb7024c2e040db81b6396a6ebc56f1bad39de1198d089ceb28a454c4e73866a23b271bca411c6d39c619a88ea9cdf292470c4bcf8a6e2f3a736c02b085539ae35c89a49cd31aec4a04e67951e23a2732c6c31cc71aec4794e618c46077272fc6c31175397635d890e9cb70bec0858dfc9cb30bec6fe4e578d8623b2718ce31119d387e1668c6698030d5c70f8c009cab0bb435b4bcf865e14bc29f8d69066a1b145e78e4f856623725e7ce4f179d39463698d670da215cc330805e9c9f393c482898f12ce0ec43ce8e511329393e7288e4e9ca70e4469e4e51951207762ea8c250c2200240ee8b969c9f393c1d88e4c9c9f392c7268e3f0f3a275233cc6791bc9393636188d89c971b0c4754e4987362c22723c3b1075623da70ece1d062137f62658dfc9c8b33ec01884ea965703945954e439676181a515c9a10d722672286c50d145520a66848513086220a2720c38f117538fe47886c3132907ae13481ea8aa3154426741ab91b62e74475419f980e067c1f781ab07e52f761b68bdc9c371614318c39f0da906b628981ac8a6b18c429a4b49926a222a0f1c2f303c5155e2cb855694a70db470d496185ba021a2adc35d06b221e2241ca291692334c4d041ad8b3210c44b08599086213cc0d785990df61f2c3c587990fa20fbc629855b035a120c1d98a530d062eba40bc407102d1f3637d86e319e61a0c3e64e3d8d7e26c271dc6bb135138e635d89909c6f1afc4d24e358a6e0aca719c6c3132138c61cf8a489c5f0e3c5244e2d8d7a26da715c6bb136538a636189989bbf19846ef41b9949221da047c08f03710aee2c3816483c7078c15d4039806a00e427c4de180763782711c6710f29078e19381e306990d8e0d78bdf07de0d8c46d4e199c32388c713c8bb1c4b0dcc43c4e239c420dbc43b4e2186da387e16683ec85770c9c1a682bb0481387610682210fed386e16683f29c330fb41f782cd035e21da686c9a10fce0dd410d88cc835b06b468641ab85a22e9a0cfc19f03561c32629c3b518a5385e00287e69c2b28a4669894c9c271c345d382cb07e138462478e0498b715bc2c084d918b61adc23e800b002a004c2044e0f93422e744944e0d919a2e7445f4e0b94522e72545ca8b11e60dd445d4e0991360dc445b47138e261fc20d1c1a30b75381e6288c0511e536de6db889a9c0b)) (q (ReplayFast.packedGroup 6 0x292440e40238126068c19f8329066606d428d86fb00461f443ee87d313da28a438b87bd0256135c1ff801b18a5008e0da851b0df612642e087ed13fe360c28d86c905961c2c39387b90f120dfc5208e87129e12c42328bd5090212143dd87c1004627b43db47ed8a3617042ab878f0f221e4c51487bd0e7611220d1c1b50a360ca41998d850f3600dc0d182d11b0500de01a8033006e34ca3cdc1b5082b1bec2ce8c8883470bb4199833f036a1bec20a87d114520b540d18d82882b0bb406183330622033419f81b50a361bec24c85bb0b2616640d18899115e21d4540821b0dce105473d87a88347030c199832901a2033436482cb0e4e1e241bf83ef0f1e27b44a9409385da06d428d86fb07e21e3c3c887930f2e27b451487bd0e761d6c3ec8bd9034617044ee8d0f012604ac06183290f3636141998d830c3f097412a8233045631fc3f686bf0c3d277628d85c10aae27742244c5385aa1eda224c51b17b20b5409584d717aa0ffc22449dd85aa0bb406180d106520ccc4a9c79b0f6f36145fa8d82823f08bc12a811f06391e6e4618e490d7e254a342c37307e627740b04449889212c43db87b50f361a1438a4c07859a25420cfc71b040223b40cf889b188a014c1d88a1b865a2362029c3570df6286c43c8561019a06d428d83ef0f221e4c3cb874b0f7a1cec3ec816300a6135a50dc357113605641c88e8302aa06d428d86fb11ca237c41083ef065a1e3c3cb88d913da1e0451487d907722acc6b280fb0dc606ac2ab834306820ad43ae814104de238c3a387490f66343c3934053803a014a286c01b00a510562b98d26833f1c6c10088ed188a0d5c0da851b0df623944108a1b10f203342b08c03183630f4471875d11d614343ee87d30d7e1e643a787bd033e058c26b879f090e1052601c0cd0e721cec3a587bd0f26058c26b83f307de301c601801d090e0b340bf4a1b8df60e447418155059a0eac37f878f0f2628a43ad86e303561a043ae88e300a209744a882550c2a186c4778229143623c2622ca4115111c6e014820110aa1c6c5f9c33310a12fb62cc88688e372fb44358be5109e158438d4bed90d6335428c875d10c12f961ce87428e371c6c43586fb102221743648be5073a0e2c1f681cf109e055468e878f0f2e06bc25686cd14521f6464488690dc617043ae8681095221843528d0f0956189c3e6886e97cb290453243ed86ae0e6c1f682cd10a51d9636687648e370e941d883ab10ae2164179838b19d21b443698d670a9634fc6f4420184020aca011c045004519f633e843480a7146c26b85c10256024c5ea84490962014c38d87b8878718dc1e14ac18b0e15cc21a48e186ae1b4c52486d111823a7c5f6420184022a3a3b8c66f079a0b8c47042e5808a04aa100c0290d86219c4c881b50df608040aa83ab11fa1e3c3cb8a290fb21b8c3408a710c5e19ac36386a50a1612a42e0855512b108064c886fb036a0bfc747888b01960dbc100838f11962eac456863b065a24141d88ac10f1e2a245148cd30dc619ac4ac898f0d021a9424580970d4e0b9426042019d1e222c1b780cb0df606d45208a491326232c1008bab060622b43b8832d0f2624141d889fe979f040c74c4b9992b2384465c4b678da628be6b38a2e96570dbc1b68b279c62223a558cd3d05e623146e7814b038a32342cf4a2f96ea162a462c6e700fa0bcc5c28dcf02962312503c5870ae637a23b2ca1110dd1d0e0e286d30da215cc3a147638bae17ca3a1c6611bd11b9e2c38ae6884318d42fc85f308422fca014c0290a6a0cd447a44a3883a2c9c25184ea8a6b00a429a85370bfb28c45894535805238a2234c3b113da28a42fe8d7a87bb131462c406f8df60ec40374029867600a21e1c5d70cca17ca0d1c59d034506de0db83f1012a170216ac49f093a1b9a153c2d51a8509d60d7837307dd00a60148e7300522f3c360822794622692101c6bd11b9063e40680e78e5e039a0b7c6bd128104de65684eb083a10f450c8505032a3212014c029179e0cd446e81318d8e18bc08cc6c11279039e28984a680b7164c503402980b600a4073410580ea22da073c8b7066a01d635e889a80b700a437d818f179e0cbc03a805b17320ec408c80e707621bec0824119865e2e641d886fb0986036c082ce93100e2f92072c6b91121016e03a86fb065e2e641d8805b01ca039e3c78a29153239c2072c6fb005201d4197818f17320ec402d8e9302b2387c072815506be2f141f68c5305a20cd41d886fb11d6208447281ab0b321c8c4078e910e861d8c3bf878504562acc1a08343020a0462072c33511d622ec54c8203101e1dfc6728ad711e2188c2ea8c251b2a10ea02dc32f179e063c014807517320ec437d84c3066a23cc02d80db9d421e3a02dc0e5195a15c42c18795098613ac6da83b10df6387c45d80db07de066c3318ce501ce18bc20e805a81b7039426184eb1b6a314406d82030806039c672407580520cbc6a583b1065e00a403a8d4b031e2f3c098878f1afe1bec26183dc82631bec56086bd112901d6014832f026e01d205bc203071a1ad426284c7080e0d34212827b001501d6098818f00522f3c1978d4b00ea35fc3c7407582b21bec71086bd1092261c4d080b70b3205546028e0f1d222f1447e83ed18a6203c1158247036e1dcc3bf878506061c9c03a8c450682) (ReplayFast.packedGroup 6 0x7b44ad8987121e187c41889a10366055416a80c3018e034418884d50d661bec0aa83b9036a16ec2c981b70f1e27b45148d6516b22b5c37182290d8a2f2c4d941b7930e256c42481b503da1bec5ef81b71c26235438281f3141626ba16ac1b50df6146c0d184b115fa0944123812b14be35920d9c6bb0df612042278329121e20c44d081b50a36256c4c3804903da0f7c36c802905da0c4406181a3004215542b0889509620b544ff8afd05122352010c6fb0a36068c0da8169056204ac57e87370e7227b451487bd0366008426b448186520ccc22786bb009207b437d83df0db200a4268887110a2215c240838b07da0e6c1ce878f10a6073c4f681f91a3a2b5c3b2886c89030f7c36c80290666214435d88710092292452084808047008c37d835713fe1e3c51480610f261d6c3c089ed12b6225448781b307322acc6b288d5068603ec1258bf70e55067e0cf8894889f1aec2278048890b1f6424c448190da07e4429444f87620eac36c815506660ca4487889d071629046c281f918e11126337862f0bf22b8415481dd805610a20b4c51b0df6068c12882b115f9012636c83df09a208040008e630d760ccc19480490762243a01ac0350e69012610080011cc6120401484490ac222542aa86fb0652243c41889a1116e1d7461786c503ba0b3416888d505aa05540b4804885ab0e6416a41dd916e25c402886fb121e146c0da895b130e0fc43c984b10eb61e0c0d184af15a20974269844f1366187421781dd135d112645b81b512b62124194890f0c3e146c37d85c1095220c44d089870eba30bc22489710d8a0b1c16682d10b3a1abc46a84b10cde27fc4d7894f0909187e0da851b0df61f443ee89ed14521e6438b8afd05ca06ca0b4c6fb0272225446a8399130e256c0da84b115fa0b1c35f89af1a3e08742cb816905510ee61dc89f900c112c628d878f0f2612c439d82e48b3b04e444a884912b6112416688d507321afc4d7821d183e308c2cb8c13005e1ff22cbcb090d6628220d9c6fb05a206ca16ac07d05aa01f41768b3504361ff40a38dd11bf9143603e8989141203ac06f840885cb034417244b193da2fd2242c51b0f36112416682d105961e1a224c51b0f3606d437d85c10aae0fc43c7879313da28a43ad844901a206cc0258d0f0c3d11263c9873b0f221ef43c78a29036a146c37d81a308911206000802908cf1aec4384465905a238a219c62f11dd0dfe265810f0a050b5606f819f81d61ff2000c0290e36067c00082d5082a0ccc1bf441587620ca4484437f916203340d38329121234644678373059a0fac3c9873b15d625ac3ae8cd50e3e266a16ac001033e223c1ce8e3683a7074c4d3414197f20fc2000c19f0e3600041c58155004604e62b080cd075606d428d86fb05aa2bfa011c39d102a22044438bd3071605541d58357036a146c37d83ef0f1e1e5c4f6878114521f6403086e30aae0ca443d8ab31aca03ec1a08343056a076c13781410e8a1d1c3a487050e4e1ecc0688022823f158406681b50a361bec1bf40018e3606d428d86fb033e000408f83a507620eac0aa8ce902721054066856106e61a140b082cd0e9a1d2c39d87bf0fa604ac28684d6882b0ca40ea411f836a146c37d811f019a15841bfc27505ab008c158c7970fb206d428d86fb082a1fb208fc1b50a361bec1948333023e075415682cd03460fc43c987970e761f6409280ff165a1fb208fc333065207541568b2d023d06ce16a8bf4823f06d437d851b059a0fc43cb87d90f261d6c39d8037023e012c0d982551a1e03e408182290466187c4a6894503a6255a156ce5110e9047e28d879b036a034437d82cd07e21e3c3c9879713da28a43ad87d905aa047c2ab8bf508ca119c52086bf1081075669e887a8003067c00083b1065236120d1c1b504da0b44055c73b0155024e156876c80e3360c19f81b50df60fc416383291b0a00dc038880f0e2e1dfc095824d1ac901c636b86fb0dc61a0437288c31c1a1f34469875d0c4e341200dc875113201f406f80eb0f510006100871b033e2cb40da851b0df6000400d8023156e12040db40238f261e5c39d87d91cb604aa00dc6fb0a3606d403883290666360c02582d107e21e4c3cb875b0fb2343c6c281810c3d00060da851b000200dc19488248003008c0aa86fb036a024c1f8851b1912167424e800103461f443ee87d313da28a438b87bd0dc604ac26b82b100360ffc194876d051e36120d1c3330a3606d437d85c1004600040aa809307e232242ce849d0652068c44e876d05620ab437189f91ac9068e37d81b50126146c644859d093a1bec0da83f105961c9c3a38bbb0b2e146c6c28bc901f6050404a804502561cdc4f6878114522f1a000c1550df606d40498bbb0a3632242ce8597093a0344063833303461f444f687811452000437141a38a3606d437d85c10652031c06881550126322404acd8303021bec0da83f11b0a2eec2ce8597093a0b2c70987270e8e050404a41819492230a04ac7a10b32167424e86fb0f6e277c3bb877b0ef21d44394880b03aa1f3425584330c0a18644bd40938a3632242ce8597093a1e3c3c9879713da1e04514873b0fb21b8c5ec87ed019a0344063833300030ca46c28d65056a1edc00084670f9d008e0da851b0df6024c0d1841506fe008c04a809103011206614812a86ff))) (q (q (ReplayFast.packedGroup 6 0xccc731463d873a357a235ce4108d5187e32485e08a1f0cec199885488931afc22486c311dd135619988f288930ccc039c0010db213441ef844900e6015404f822389aa088a02ac62f0cd627342f98a410a7a0cd4623822309760152039c07312b90b561c78de50c3e19a4369856b00bd01ce000807315de0b5202ac4630d4a1abc02a829905720ba216ac00100e614e426882d5013d01ce361800108921b64268807304461b6426884d4896319dc2cf40738a1e046c000844909a212c4471822502aa0eac039835706b636b2039c4d1023608940aa863d00e6357c44240739b5a046c112815500e627d2325c013001636ea039c1a7059a1dd46be80728c7b0e741cd8885118e069c16683eb0f1e27b419488ff1afa2b5c039c96900e625ba258c00108921344544811b09a208940aa863d06ba0d5c6af84b08c7b134408d822502aa0eac35f8557073a0e6c44888d1034e306c1668adc844b0e2c176848114921b4c3688d670ad61984009800b002a089407a831089630d5c5c0861f0da612c4368461f8af62b9a302cc1b15b62eea2cec3a51c8e0bb4674834d0da61b446b3854b0c962d5a2aec35709023894235450f8d86143a111ca410c5e19ac6b889cd087617cc2f88031085211c425b8c550d5e3a0414c823d0445143e000850f0a7a28c435f833511dd155e36886d31ace19842b58de68a1f000422486d909a2215453284d58c5e19ac6b88329139a3a0465785f289a70d5c1b7836d1b1912c633483158ad60c5224cc9191d0111ae45d8de50da6359c334846a890315fc54b446b8ad61e52224c6c30891119666289b28893000435d844f09e2112443888b709a223cc04f89710652243c66289b31d022efa227c5b51a51112635d86c31d2510b62388c54882b046c04f42d5988e12ec29c863908ba118c09a842d16c230720d9c8bd104e0e64176807d03660b54187814b0ada05c40e38a84813f14e4623809e8803331447543ff918e08742868c131ac50fc644688cd043a143460f8c131c2d0ee6413887b0a1a22f21b1c21d073211221a2c21b16690b5643d8389117a01f40d9821b061e1fe40db8d0b00da39ea158ccc5121508161768893040a234a156c4d1151108e6430879d10d1074e4f58604833f225406f819e80370bb400d825103a6000a0edc34103b608e2128c89900362cd2125c2ed1122234403e8ced166a086c0e987c882e727040b9424980fa05dc0b8806b028e1fc2123c147036e05c210ac05104b5083e6a08bee83a700340e9420580fa37746078b3504361f6c0e9c147036e342c0b88067150906de2b6857d1cf506ce43d8c13182a2cd20d5c3b11621068e2bd86ce83031b6c30041698c6619ac4e685f0827318f44e9411f8a1e129a068c66b139a29ea060c08304fd01c642c838710a5000e001820f040a08543d340039132086c10487a88003000c00088b10db20f7c268820100430ccc476400180060f7c36c802910d6134410088ed0042000403888cf059a0d5c35d89a907160e740aa888f16d60fac3c7879313da1cec60d896b065224245598d651afa1dd407c822903a6266a038c39b1c750006001800100e207e44d286bb148226a204ac9ed1452359469786e280e3000c46786bb149226a2000c6d907be134400180011c75014e0a38dd11a16030403684cd1cf501263bb873913020c72010c6d907be13441008003082a23b2001c3df0db200a426882010006215435d88f3009201c40108053188900861ef86d900521344100804900061aec479807110aa146c0da88df10421bec04a887901a23a0c1ab839103ee07e40f7802102aa23bc3c787930f2e1e04514873b0fb206ac0308557023e332c232411f818e1c0c1a140d180061b641ef84d104021aec479802910aa012403880951cfe21e204ac51b0df60f7c0ac80cd0ac20d8c0d182b080e321541d888d900e20cb444d40718756236c1da83b30762146c0da88e511be208437d807106ae0e441c78879117603342b08c0303ee0b340f7868504da04940588c39006901c674481f9006f2904477402381f61c0a010c1b50df627fc14483f08007113c35d83330902000c45b802300420e740aa813910e9008e240844f0666000c35d88b7055a047c6c140038902146c0da8329089e1aec02486fb00060d5c4ff87930f2e1cec3ec8bd905ca155c01081550272008a010c38b070e0e2446a811f1129000e240851b036a0ca4227804903da1bec068816902aa04e401083110d66075401b8831077201c43c787930f2e27b43c08a290e761e0c3ec8ab315be359456b83bd0dc60b942ab80fb0456092c12486810256025400184d50b81025620083ff129a255c2288b8f06d5000e001846b0e8e0d12038c4810a3606d42278333065203440b48155027201240ea80370df62bf437f8251048e0b440c08d651d2234cc30f877d01f61cfc1728b2d012a1702010c48102d2055409c80d10a3606d41948333089e1aec02486fb07be1b6401484d10186075401085550aba3474038878f0f2627b439d8d65049204aa038c6fb03461bfc038416981a21204227804903da0bb418880c303662cb4010c51b036a05a4010812b07fe29f439c41b389021bec28d844f009207b417683110186068c068832903660ac42b081d483671bec4ff8afd05123612068c4810a360ca422786bb0092) (ReplayFast.packedGroup 6 0x24124bec17b00aa2a3c4be4a7b865a24124bec97d14b30ccc1f6497d92fa2964532c001115929666b884990002259c482898f198a265252bc07d14a7302c4c4497d86520fb20bdc17b12fa34da504c78f07dd254e4a984e88527166428f8431199a17b434084a9052503b6076817693f7147c41f497d8d7a05ea242c6750d5d0ef637c83bd12fa20340da848493e312bc639403997b22ab401c49d3834e032c4fd83ee82f7274c47989f900aa046c0bd89f113a623cc194882d085e243c1d885250e92130c4b889af0c3a1cd44d481b514121e4c3ea8afd07de0b1c166835711aa294c2aa8cad18ba361c1878449085619d41544a538a3e06d402883b10b76164c28180f9184204a2504c51f00a21cec3c187b114b211421e0ca2913da0f0455949f193a623cc4f889f9866622da4f8c9d312e201544d0817b00a227c448789f90a7626a24fcc9711342331441889b2815702ac09449f193a62f0a4efc2cd1615274e35c88ef13ba05ec4e984c30a4a25b402a811b0db201441948c71105a10f432489a50a3e20fc1af837506ee05544688891131a03bc67e483f836a1be441f49d382f6274c4eec3331165274e4b6805500a226744e989a50a760ca448549d392da01544ce83291216331441889ac9373239c58c49819b0e33824bdc53b11ce1284126831c92bb0d5c1768a1301de0f7c552807d0436205400b47bf90f6221444780510a751c3e176835707be2334446807d198203bc40a8d0c8ab3149403e84c31b6a257418987bf170638021e7cb4b0ab21c3a149c6c50d4a1ab43f78293079d17b62df85ed08a525762bc8a5512a7139c6c380e10805251645888af113a16646554919906223c2462c4c70005220647588d911da21761d8810317fd210631d81d8907f2ad45a98c6e906314c4531482d8a4a34ea40ec52509862864688811090230ca447647bb8b322ad2344c51f0a2e266a2abc259045a30e229dc3b102061eea135c33311d105ee000883f132d04d603e8c0a80e7175c6a740718baa188450885f1047a01be018840280ab01bc02a86d907be08e4518405580de1a2402a833b11650156344806f0db20f7c11c881100e201bc02a81350d121b641ef85350a7626bc197890b18e2134c2da823915ae1ddc4e187510aae05541a1834100e6056e33989c880e72b5c3bd87110eee270c119897f11a22ddc16689f304d60c0c12a817b02b601ca2abc55713920e3c3308b77076e0c0c06183dc9023298c4d6468980e201bc02a86c1026914ee038806f00aa1af409ac8ef06761b641ef86b911e608e409a8e8488d70d5c369413587be1b64014832f113623641d88577047208cc324868911d611ac46d8d650ef61ca473b88e30c7214ec25d813508c511ae226846a8d1328dc0968a3280ab0f7c36c806f0d1214d400088110d7a265c19d86d907be0152408c0010f6f1b044c9468980e20fb600088e8847314f4014406f80e201ba0d6c4c3146e07643168c6480df06b44288ca1035a214442a800110ce14c4292886b10d208e4438832d10ae01bc427858504eb1b044ac886c835b21540d68a31035508e635e8854835b2154122800110ce0f7c29885250a6621ac43488610df60cf436286bd10e206b42568b9d109e203c3cc8bdb10a60e7c3a141ad8b321bec285886310ba204442c82f31b12213c0d7836f035a21bc62d86d3071e214c52986c10f1e2e7c43641ab8d8221b2038c001066a219c19a823910d61bec03888710652215c1d8833310a209d43448a63035621ba13acbe5109e0fb413a8a4910a51a263c785251cea21a211cc33500e221c419988510652215c29885770da60c341cd88530d8e08e464d886c84730ec4226862710dd01c6194833510ae0ec419988510df21a2443586b910da20740388c0d10a6387c3c78a290e5621a429284c31d4101c6317886b0df21b644378239046620b44298597043a282c03886b10f6e04dc5f6482d846627c240ec6f906520cd442b83b106662144077830f109e0ddc2b287890f1e1e444f6880315ae1b2c63d886e902b014c3aac5830ae21d1a344c53114620cd415a4239876214942998238856b1ae443641db93da1e045148d6506821b8c15a864503b61a243aa87f482fb2c445ed403582fa02c401a48079842023a2a8c0bf0aa11fb6005801517a112461888df90921076e0ed8d648f9f09e40a947cd87220e3c43b460f8c1e1f82032c46f00c91eee37d87ba836706cc43d460f905a183a0ffc61d03fd019603c80648f7f149452b47bb8a2a3242192c523064909261c682488f730e4455847b787763a423d9c36d17551e861b78aa8848f0e34123479b872223123c4c6fd100d1e1e6c48e8e895b0eac25647658c3226fa3a9c5751ab91d361ae8d7c8e931be461741b7871a06da373c39f0dcd1d1e1c68e7a8e8b18844dc44a58732129239ac529185d1cae37b8a988e4f0f7c703471f8aee375a38dc5e31a3d1c2e3398d2c8db719ac3a946d785de35ca324cd6d188d11262498e6c84cb0bac5fe413987163902047c1a7019a0492039c033011d00060008073089204e4199826501a21b0c324468584c61aba324c8f11d0a35b412f862484cb1b0c32442199632305c64141398d8617ec03984490c6e178c00086d909a235c421f83330c922fac0688169139a086421684290a72099409c464980e6)) (q (ReplayFast.packedGroup 6 0x22c416a8898878321dc4478d4d0a6236921dec8cd13360e3c1d143b9917604e452443b382220ec41d983b592161b0446c43b3850a044400083a502360ecc45388e312ce0b345bb817b0f4222121d9c28502220e9408d8a8902f60ecc0b3c167036a0c021d9c6c116be22cc44882cd0f410c0644d88ef0c3a0144056417b85e616141c88dcf0daa0d340c68d3f18920c9a0b3c89b11de23b430e8051015a12040d3887882230ec4194838b0b39036e2848a230aa502561768094815b07e44ef40958712284a038c3b3076a0e94218851700a2187403887370eae1e942288453081a025416881b11771025638a87b5096501c61d284310f1627ac684860104521b7c6aa832680b701540bd8071015a016c31b8095000228d44cb409592e226a428f89a1065a0254487405b80e202b44d486fb02f6015408d86d907be22dc06d811102aa0eac02d890f0002265c29284c3190e0f0421e878f17be0cf460688d480b70eac4b880511352147c37d81b50db20f7c62783ef18de1e3c07c8a29065223cc10086e50a4a016a088c11b0db20f7c088800102ce265a088c2f302221754000899709861ada088c6d90002265c292873081b7015403880ad13521bec0bd89a101b6055470783ab1822203c4878799189e27fa06dc001132e26a44d0843b12e2014428f81b501b626cc31185d50c2208a4088890f0762040c69941118baa188c3f082f302222a0c11ec9c50db5044626d86b681b726842cc897100a2147c37d81b51092256c4c384310c3633142f68ccd121e12a425584af0d021a0c343862f05e60ca447980db09061cdc3ab878f0f6204a406789ff0602155a06dc1b5074a31cc2a18b4b0db61f2c35487170ec20b1c5dc40ad80e20004529899680e305ec02a853b14b201c408d86d9065a02b429284c3190e0ccc21e87451516044435e86f911b20ec406d89fe82231af447640ad865a190c01086bd06662364475809587622f3a010c6bd004101c652c853b0df205ec02a811b0db20f7c03880ad02aa0eac1af8111047a130c643843d0c46175419e8c0d077227fc3c78095113a23fc02889fa87730eac48488b1119e02543c78bda847b0d7c4a287e109bd044611e832902221af4471851f11d9044626186bd06be0eac44d88e311da014441f40d9898636d45198a190222043c2a38c5d1b0e100c61d8a44815b046c36c83df01b202b40b3c4c3190e10f42ea8e55067902b606c87e10d7a190c08d80ad13ee0a4c0da86f902ce16646698c89156a203c2b283750efe2c6446c862f0771059e321811b015a27dc1e78292815b190c1de86f907620ed41d9889d11fe23ec41289071212243402881b50159036636c82f301b2130c0b38731898636d4179843d026e28cc50c81110166151c62e8d870d6e176420140d98fc20364344c32900e9036635e80d88c871a24398896a81b3204439880d90c860ca42cc8cd311c6063c47847318d1214544b440d987660ed440881b50df20ef4321859900720ca446f88e311e20144056407194b214ec37c817b00aa149421d807102aa0eac1af823d128a137c31185d50c1a18445d88c250d0217d40f280d90dc6139440787991c3e27fc3988a0b0d7a22ea398cc010621137e1af83ab052627fc55a878f0b3227b44838ad7133d08f61af83ab0d7a08f455a85990c8508f635e881080e31af4292843b00e21cac285811b047a137c4fb472b8c4617545d88c2514c23a8a26fc071047a149414984df0b32334c55a880f06ae0dd41bb877f0f7e2c6446c88bd05da03bc58444df8a4a01c4149823d02360f3e48388eb079e0dd41bb870e879f267c58889fe852725ac4cd8909198a269a11ec50b0a4a0ef421d86f907620ed41d9889d11b223fc47d8825120e24241768051036a02b448686230baa2ec453086b6815b1664218861b079e17b466684ab095e3292038c6bd05e6149421d850b0df2046c1ef82930c46175411e860d0c221a0401f80ad01b220440da8aa90652238c44d88eb0dc616644078ab519121c5c1ab8a8b0aaa1ec433780c300a601c206cc6f9034e0ddc4fe83ee815b0bcc292850b09a21be426f8811036a2aa4194882111ca238c44d88eb00a216645d7880f101a1c5c3ec87b1025216fc06180ad01f212bc5d3873101b2006455787f089bf1be440884df0c870ca447544df8b322ebc26f8c6a8527149437c89f10c860ca4408882311c6226c47588f1036a014430d8599156a0d5c1498a8a8c8727c4292850b16d62aa437c837707de1e3c3c887930f2e200c39d87d917b2204437c8a290dc61b941bb85651c2a1cac36585c1133e25a43218cf3027927c62858525077a1be440881b50652208446f88e3113623ac47880510c3616642188ccd079e17b434184ab13e12aa61948878954b084c5054a99898616844418dca94b314ec529ca5102f525f62c98a188a771b641ef897d040229644be86f902f6015429d815507560d7c00088e9132222b40da83ef0f1e27b45148329120a35943718ad704521a0457a89948a772a64000896711d226444568329120a18bc29d837506ee232c4458c1f14a514ee028853b131e147c0da82ed129225d437c89ff18de1e3c3c9879701f227b439d87b1018626244658aa511160e2472c8311041a08843ff4aa5859a147c0da8051187a1c845fa4a99876200044748a7d8652) (ReplayFast.packedGroup 6 0x1642058cbbb0dfe2c9a025c051129a20ec475899b036a27fc637878f0f261e04514873b06861b9403087b1019e151405880cb0e0604241158b36808b088c321862f0cd62904194835707360e741e086fb13fe0ee43c78051009601144f68e1512c60a3c47f43c19336223c4678909059a1d321dccb6b07de31bc3c787930f2e1e04514873b0fb21b8c4f0812b0d02040c352834313362234254815f0b81088e36c8a510445056e0ad88a7115e145c00088ad077222c45e7889d05e6256451885810ade1364441805e877300041e088ac82b702ac1dc84d1078212b4471896b0df629043c3867906ae22140ad88c6895b0f0432184d100a229044ac87870cf20d5c2aa8b6b0aae1bec476888f095a233a2abcb6b07de1e4c3cb873b0fb204ac2ab80cb111a287c447455791d6287c47644ad8196063e0fa876e82b707d44e940ab87162902038c03900b601540558155031e01c44ed88e280e3063c00080ab02b622bc4568db700e211ae458830199462e720adc18f02b60c04208c6fb08210c0618081b5082323b41f4c6c113490c0618088fd0f1e28a4360899d173a2692180c8eb11da12b40eac4d306b60c020c0c6d9040223a20adc051031e000405581d50aae14c42bb8831081a145c0ad819b034e0fa42e985cd0952164c0c086c1135a186c2188b4108a506064778e8509a61874218841112a1056e00085571062103428b805102b61b044d6861b086211ac061812b0e6e1e2c4f5818109e511ae29887c307ba29d44e486611bcd056e2bb83df11de11ac36981111d06056c1d045578f6e23a20eac051031e2a242988577081a145c0ea819b034e17342c986e5101e1e645ed84d30a861b044688be90c61150e360889089a73a2c43c41d58aee075423583ee881b267436088ea831f063c20688a712d2134c4b586fb182227d2269c57709a609c453544d3865218f447f874d110910360c7840d0c86134c45788b1036a1bec2cc8b9d1912203c2aa879904e222641ad83ee89a7014429d8b6b09a61bec4d2888f06ba044468c88ce8a770e7452344d380a2190c5b5832909a61efc1ae84ad18de040c48444d3911a0d7468c83e6881b063c2da83290aee18f4418827109be01441f281a706ba0f9c2068cc516420b34469440d9216044445e43e7933a044446643e5911a21ec662889283ab15dc298878f0f2628a439d86e50256164c06185cb0f860f7425b842b13921984005418f823607840ea8541031d0d9e37d82d5800226420c7ca630002263c4c889950b32063c5ce41e18002259a0eac001115a264c0288d1911960d6c08881a70c7a222a088c2cd06ce2542055c11109a202ac0ea878703c2229c471896d12d622140fe86fb05a9078608880ab03aa13443c38b6b0c86078437d88b111da26944478b2b00a207f41e7c0cb0edd078608880ab03aa13443c38b6b03c20f3c1f1c6c111650f3e2688787079e1b443698a490cc22ddc16a8934879f01441ab838f07de2ddc3c989d30eb6224460387cc83c307846b386d10da619842b7879485ab0dbc4e941e186ae0c0409c41d5823614c42bb84811392369426384c50ce2198423e8cc70016005440b40ab822213441c583a30c860ca40ea87871ace1b443698b6b0cc215bc38f80130016017c00a8dc90f461bec3c6805102060b3405541d59216227447f89090c3a01440da86fb03aa36141b980ac82232a2408d8329000222b44c7890512ce33144ca81110a82298a088c11b044900e602d805502361b641d583b102aa00e4088863706660f3c16a81d909860784643843d0baa23dc56486b705f610121e7c001143629ec19688ff120e145c1e08909036a1bec2cc878712b237dc43d85551536032c2dd83c30fba07b43b98302878315dc4ac43bd887a321a0f0c4c30a4a0bcc35b85d5087a1cc42bb8a988223015402d83ab02aa046c1ef8111067a00e408883b905e618bc518866b12b219e42c0856f09c213642fc85f1110607846e243b980021b641ef88e9044608021d9cd311a750b560008a7a80730ec401c833314360cb40bdc6c1121500e608d86d907be00e4088817b00020b544b3417b823600e408886d907be05ec37d83e307ca0b5400088e9132622b44c881fd0c3a0144240825d11161d6406589c3060505ee08d803902220ec41d286d907be05ec16ac52509863694363833d05e6207435b8609087905ee36c83df02ce05ec269820082f70d5c46c82f31cfe1b4c2ae8a2e82cf1b641ef81670402000424081d9132622b4445861500a2069c0568e2f1195059e0b383b88073046c36c83df02f60ecc37d80010072259c4b58d890a6215dc4e486c718821a8c2628a770b9601e42d9403982f60ecc08883e70df60ec41d2840d00720b543dc805115120ef41e0851701961dbc0fe83cf16ed00e60bd83b30df6044420683e70dba0ec45af8a891b12137c02884b30a2e1dbc065887b05e600e226fc8b100e314c42bb89c9188219c43308d9a80730144259851700721dbc0658891110e223c0388831112512ce360899c881b00041d888d9113623bc472882111d623a447682f300e224620bdc3b1074a0d5c206811b000205ec25987b906de0d5c0dc44b3823605ec241c3571d1105ee1b6837311b223a40bd8878881b0ec4194859c876704441d983b90d8223441e7c38f1d0d05ee3cd817a85ab))))) (q (q (q (q (ReplayFast.packedGroup 6 0x130c45b852d0e9204f444a80cb0f66235436089af0c6a107414f81371666014c0f689d281b3015401d88b70046009c08d86d901760ca448783b10002265c643842f087202dc4d98c31135d02ee01d8735004d00ee01180270a5a04f402a811b0db20f7c030803b0302130c19e811101760dc46288377151621e403e8d6b0ab21fc419180d181c2396205dc3df00aa046c01d8023004e018436c8181067a02ec67280cf898614b46b58419053e036409b857101c210142ec80150cbe037205dc03b19ca01540308b6b07be046c01d8023004e1b640c0833d098614b43a4813d0c6a0a7c09b855500a60fbc3c888030d7a1b2c4768655156a13742c9837f01e5014e02a811b074a0eac0aa82f316ea163c33684dd069e078c05d80f280770184011802700aa046c36c832900a6321c05b803b06be0dd41bb81550046130c29680e501de10646b58cad0ae21ae4468807d0e8e1f2205bc439098614b420e813701e2038c18789e9080900ee011802700aa046c36c852d00c20ca40298c8708721d2405b803b058102de01180270a5a0184194805500a6130c3a4813d01de10646b58cad0ae239ac0da80b707de2ad43c7859313da140c07c86b90632242a05bc3a507560ec47238b5d16ae1adc328834c807701545b580b710f6224c1d8803a816f1b6435c89a518e226b4485805996221e22029c05306be0554176837706ea04f400088cb111601f46058b091869014e02a8023004e14b403083290e9200044568991120a06d41d8815b07dd00ee3838a08804f008c01d80610302059c0138b4d135d012e03e8b83016e374c4a94027804600ec030818102ce3392012c41d08c211740518059004e0094616403b8046033c59e8023019e14cc025832900aa04f408d843f0212014c01d80d0821326a445b89a11366243c28a82330762040c473831c80a7015408d86f906be0dd41bb81550e1e014c1d881030212075628a89b882132574447405385da046c1ef8909117a21ec0da85150b3203bc04a86d704361fe4029855519d62292068c05501a204244d4403b8c6a1074230845d0076028c25180f100b1033e02a811b019e1be41948001131e22b448283b10206012c66a897b05a906b631f8096827b008c3ae8023027a14cc36386390045060636c83df04020fb20bec5931be905a61998ce482cf14cc576415b956a1e3c2c989d10e0e265209ec05b06ae01541ef8001131e26440c0885d14f9044631583248213268442e890e81a3015473586b90db231c43dd899c819f00044cb406180aa1054011405b9662008a025c0550236008c022c333013d00e61c4838710ed00ce02881108047016c02a811b0db2011406880230a4a00cc1968d31190d00ce292832d0359008e02580d1008a00e402d805500460184321803302aa2904147832d06ae2204084896913361bec067410994820d5c1808909020625640388585111d033e4bc894d1076266c483899f036a27fc59b878f0f2608d411b89ed145211a439d878315661b8c37280cf0d0617fc09e8b1b009a114a019c64309a20cb4520828f12b21e1c1ab85550b0215bc0b4810916d6190c0b383ef0aae1e3c3cb80330fb2056c50f823f1211056e4a6899b120e267c6e485bb0b822cdc3208237027901860118a5101a1008e02580d1008a091401c805b00aa056c0ea8155065a1044321816703b20d640be815907d206d44ff878f0f2627b43c08a291c2a1cec56a834313c2018437280cf0a8a2cdc0ed8ab3046a008a0ecc8eb11da304446c41d58c861344196878702fa05a2084c6fb13362424084888e82fb0ed42068103179e01c4447416990f222041b9848282cf23fc3218969179e25aa0adc0d119520112084c10300e1034602283df00960344000884103010346025804500b61b641ef843b0002060454481690cd6034401889cd04be10a4312842c80e3069c0658a6880970ccc022c045009601c400080ad115901c6025804500e202b62928a3080e3012c02283df00e235c4000818080e3012c022803900b635c43358a4106520e2c1cd830b02aa28440008991120a232c4ca86fb02f9012e022805b00aa046c36c83df009601c4056889b02b60802056c04b00aa011408d8001115a1494531843d065234ea038c529000201c4456404b808a015408d86d907be012c056810902b71494531833d087a2072084c0ad0096011401c805b00aa0f7c0f0815b036a1bec08481550302181436181d4821307840ad86fb02120d5c0b3415b934a1afc4c840ad8096011402a811b0db202b42928a6306520ef2056c04b0072016c02a81e102b605541b381e100a200044c989910c3a06d4056896502230d6c08840ad86ae0e6c05688ca82b70e2c084c6d10cc21b4c524800100a2264c4c8878711962d240da83730221012e02d80450a52012c0388a888097016c02281d90c2a14a453180550236012c19480011a32259c1128995120a232c0288155059a2c0a038c4c31b49012e2618a37188615dc273830d149d011601c805b00aa01c40ad8155008a22bc00088ad14820d5c528846a808b10ec1ef80450002088c321818114820d5c08486fb13fe012c3c78e0b12d10a3e5318cb909c22562084c66b0c5e28c4367871f0163138455e404b94820d5c025830100a219ac31780b10f1e1e4c4f58a290f06309c37189a70d02) (ReplayFast.packedGroup 6 0xccc07281d511610066000801915f60ca40b24035819a1c5c09580cd034e1c5c3a7808f02c2058c045803482cb000400c891109a20e9435d89b7074e24ac0c68afb05da33a41c5837f0296359c0b286d0831b000400c8911074e24ac35d89b7074a2bec176838b0da6359c368856b02cb34fc0b240198d86006208ac6f10dde0bcc0f383ab031a06541c7885f022a00445a741e78de21bbc1798dd507560cb40f3838f064a2d3c305825084ef0a1419383a083c329d433b8a8280cb0d3c0a1834d04ee021c6a0870b0fde12e40328ae080330e9400c83e1053614440f083b10ab621e446d80cd05ee0bcc46c8103147a246a0f0c01905ee0bb417582a905ee0bac17682d5074a05541d381e0862b248c1d3890885ef0b5400c8357074a0eaa154c15506ba0e9c43d41e186ce1bba013c2ed069a22941a78d41004e133c0a186b70b5e07a437a417f8bc21ada013c2ed0629006614d82d5004e14441d286f10b26078447681b5076221e4066801901f2246a00cc3b105360b5401384d109e20aa446c81e1065a226c47681b5074a1bc437783df14e61a3c19286b305ea0bdc17987f111b600641d4817f0ce619c41d08795034b151c369417f874a29cc47888ed10f2158406686f10b262084472851109a21b4436783a11712162c142847f02fe1f2c08f8a89161a238a0bfc7170e9e06940bf43b185360b5401383a50dde134434783270f2a15cc3e243278ce2161c36741e185360b5401382a911b20e94378859303c10c963788325064d078666786ef0a2213445398b31065a1a3c47888e311361e5408f805103c10aa614d82d5004e0e941d388db076223b408186f10b262c1c066887907222a5c2b982a88763040c28886f10b262e443e58717011e120443c43ab8dde1b4c5c483819ace1b44323831886ff0e2c5b3431988fa0c621b8c39b14390d9e1ce87df0da2191c6ed40278652009a192c2c30482079e00881e70d6e15342674027864a009c1b38b6b0a220e9453986f10b2613d448d87cb019a1dfc43d88930666322c43a4367874a0e7436986ef0da215cc34786bf076d009e1d285110de218f42c98027034e033448d402790f60e9c0aa838b004d0c961d281030dde1a3c35f890b148218bc4ac866b06162e242fc8a7516ad0b5635d88f305360ca435d82d5121d0c560758c4c85ab1aec1d3892905da040c425851109e20e942688333116e1bc437785930d021a445c889b30f961f1c66287170e5225c404787650c7222544d783890a1a04da14dc29b074e0b544758329120d0b5616a829b062a0e9454f88ed074e2364411833f07be36cc37886ef0b521a3c3ca84b90ce201e4411875d0446359c36788e31136161c43c83a1129e10cc12f4315874a0e9c1d483148633004c3f6431586522a7c4138909120223ec412875d14e606d40ec86ef0de2339c47f890d0d261a3c2d485ad00a2186c5ab80871ace02241ce839b10f622f40668b05059a1ce439e874b0e22075c1c042d58d7623cc14d83a70652243a154cd670da22dbc3ca429b874a1aec14d82d505510c062b0816085ab1aec1d282d502aa0ca43ae86f10dde0cb447988ed11c616a4348868f1136014447887950c36359c3388a75072204e443c82cd160a253c39e88ef0e2218bc5f885f885530e9435d829b09a20f7c16a815505521bc437785a90b5a1a4c347830105da0a7c06180cd062a0bb4377868f0d261bc4617889509fa0e2445286b7069a0c440f48d3904fd0c0608d88f310461e5404386710972088c19e429f8dde1a3c34886810de216a4176829f066606d418083158716359c36980151b1d0c063ae8971136622dc66582330c36289439b42d5934223ac490838b05da1b4c6b386d116ea19846e442a9921e23641c586f10dde1b4c6b385a90d1e376c2c5429f93520e2c37886ef1ace16a43478dc685372a7c4d088eb12420e2c6b386d10da619842b58dc884bf12e4171848484a3217c2a88db883c31f1c54487250e520782125c6271689088e16c863b0d5d078e3e386bf0e4a1ca448581e18cda07763178c2683b714a464941d9866622720eac5290c92324a0c0c3e5110905ce2a78a6e82b7077c5a740eb81d639e209ec0eb04420c4209bcd41114a1bbc1a684cf169e07a435b41118a9e1bc2084cb4f0ddd039619988ae807300e412589a48007000c12840278da21b4c6b38481004d01b6685806d0e8d01561bb805481bb0a6c16b817281b303441ab8c1f0b2e067c1af8be110f9034645f8375154d033e1ab8e09151618cc337821305be0aa4599849303b902ee5c685f280c3206c43a889b113e143444c405b8ad6256202ac36f11e5009e33083148047003400287fa8003008c013863f012e000201dc10303a9000601d800080a7323438f86d28003014c0008055023624144c783b10206016c16a8cd51371014e1968026809717646ff40258a6618d40124027804e00ee63a8022804f008c3ae8055004e2994030813d05aa060437d83290002263c48283b109420b344b24027827a008c02a811b07be009c296803b109603644798001132e130c19e8053180a0dbc1bd8aab009601f46b5832301a21ff2029c03b0db2008c01380bb01b223cc000899707be015408d833d0222014c0678d3680a700ec36c8023004e02ec06c88f30002265c1ef805502360cf408889a9036a)) (q (ReplayFast.packedGroup 6 0x208447288e31136023400e8487081e0b34165806311de22ec38e8679077900d63ae89d50e72023c07c87d30fc60b1c2b0875d087a13c406681a709a2306c45488b50346076c4598af71b4200d20edc9590cd61abc254848b0b7202ec2c98a2c834722a42b080cd034e185431788b3006a2bda0cfc329010b016c013815909a20f7c08d8085033e068c732862714c61a445398cb30a823484376833d0b5e0b642a38df30d4e1b4c5518cba8347016c0cf8085004e069c00c84d107be046c53186910666150464a845916da0b1c1f5878f0d76068c5398cb30dda0adc2d783db0a8e125a0d1c90f047e26820cfc085031b189c53180fb0d2205941308deb1bda123435985db06310216042818d00b6009c7268cd700320f84725418d80b6021466b8027019a069c00c8333031a18e4363819f0346076c4cf84111219076e02d8cd7004e351468c801908220394466844d1339067e0cf8e2a83472904335830b077217e43e0845b0f320ed20cfce5d019a006471d86bb134222dc081821714be11d20c6c33300b6021466b802709a2046c2a086c7146206340cf84111a32076c47f419f8d762f02042c3df0236067c19e819f0eba10f402d80270032068c0428d1903b625bc47f896d114e113446341db83b622d44d6894f134d076e0d380190d7e242c45988d100a2186c11982cd04a102163ae8d79019a0564268862f14822564335830b077217e42f987c114ea1ac438b858b011e16a404241a38eba38ac701819f00b638ec72e8027019a006435d88b707821d020cfc6c3033d00d665e80350f81067e3ae83331cca18ec21e805b1af2009c0ac84d111b2067c543808b92b2022c2c5419f803216a426483b10a11022e3358a7509161a142fc405b80b6144428e808b0c922cc40cf89688117016c288851d0236192459881db12d1016e02d808b0c92079a045c1a3055a2cc413881a300b6134431783e70cd636fc04543e78c5e0cb40138bcd1c06069c00c8c1b00a21cdc39e873b13d61c943c983eb059a1aec4d9871b184d09c60d1805b0c92067c72541a38652016a0c6c62f004e03340d3801901ca25a44ce8c1b00a2103c39c83e70f7a135c2aa856704e22f0202dc3ed004e134459881a300b60ab4335862f0117273405d405b87be031c07f81a3166216d4045841103b223fc028818d18121afc5ab805b1215104600c83e18206201a045c11b07c2022a112c0ab04490fb673283330d76078a1f0c019120e267c4b48c1b0783297c56b43bd82aa067438a43b992b219ac2fc855515e10ede2f08bfa8313062436740ff953e169437682c5181232d40d1834705ee0f6c07f8193087a142435a84c906310d1e0d185a518122a7c27883d50a5615ac2648553068e1b4a0d1c67103450ed650283ea876303e4403432587220f4417983aa822b0f4408a40278d86009a14dc57f0d9e120419386610536330c0de85a30762333a0c4ca9f0b4a0c940c483b18dda0b141ed429b8afe1b3c24083270cc2330c2d1829a864b169414dca150dd9009e1da829b064a23b428d81b510f2009c00c8327065a134c73f889b07220b3446d83eb0f2e1f641d885550ae61e543478c090dde164c1ec85b90b5e12a43ae8ac711c618bc01988ee876b009c14d8879064e0c941ef8e7f07220ec42b986cd19861a3c60486ef032e272c1ed85af056e1d7426086aa876313443e240db899216a406d43258536009c43c857f0d9e208c19386610f2a168c37686930d3a27042e7429b85360c94194887b16d6009c00c84d1066621d41d8838b17a621f416687751642224c0b2888c87630ccc43a86d10da6359c5248be70b1621dc2a3844d1b221bb21bfc6611b8d0d9e33083b6864b009c19282eb073a1f7c3688d670ae60d8e3308318864b009c154c01905510bde0c483da85ab0e7452042a9873a34f419386d30da20ccc2b9866100be002c1db8013002a1e8c22687db080a325214dc0270c7a0ca40c0c33310ea192408d81db0301009e0138e6484a71b0c47942198b561bc20f3c6271b31067e2948da881ff12ec2d2852681f7298c313869119fe184a063c649192a18ec3488d2114e631a44e3823b154632cc1ed40498a721b1c31f833c804f0ca410c86bb112a079c4d4851b036a243c4c388490032009c49480fb0eba26840818b2118962c6416882cb009216542cd877d0ea21cfc57c80c719a103ee49482451352146c0da84d102360a6c4b88051121e256c4c38849003213444d982330c361dd456b8d33160623543bd877d01fe03ec16382d105960d8c388873f0e4626bc56882e503e61c02013c2190d7622540f389a9036a243c425801909a20e240cf875d1342009c1e9825315720b1c58f42539342040c28d81b5003226cc11984751a661dec3be89ed0e521cbc3c78b9107d6164c12986ed0d0226fa0cfc6bb043209140f389a90a3606d400c84d1023625c40cf829b94c605942a0419f80a222541c482ed121e26cc66282330c36268469980f904a20b3446a807d01d6067c72c87fc84a320041f542198d7627e20f3c33303c722dc487811b089e19240228c9508ca25c20eec971043226ca0c0c245023619240228c95030107562548c5f08a506361228649192a243421885930b4613cc3e381e30d7e1c943948b571216197c0ee416594c6189c3488cff191d058640f84508117) (ReplayFast.packedGroup 6 0x25640bd403186ae0db452388e8800f0064060813f033a16146c4815512b200c41f183a702d606d42da858503661b3c6c483df0c7631d419386610c86330c26280c70966040c58c8b2100c21df416380c30e7e2b34094842b0086001a0b5c3df05360fa2018c019027e16146c48959074e1b3c1ef889b02d623b40da81b311d6040c28a8b1916421df4163873f024a04a431d8c75064e1984061804319862b34262842b018e001e003800900620bf413386b7058617841ed8a728367149426181ad188105ae08d8531009205ac48188e311d623c40818b190a2e10c4591419d8032030409f88ad11d21edc00c863712b20c9c335857301aa0f0c34782630d4d04fe3ef858502890306060890f026f07646a840c1826e04fc545819d116e23cc0608d370032265c06e89a116321df43978c7512e210ec5aa89b3086226f2060c019132e046c1d283a702aa34dc31b8cf701ba030417c82070bb208f2060c7fd098e038417d81470e32220c1aa80c1022d068e1d28c7517261bbc4b885930d2213e421889b2833b067407d86fd036a0fbc3c789ed0d7a2c6444d80dd11d5067e11f88ea833b03ec03a8ce50dfa18dc51a817f0d7a060628a8103074a06d463a8b930dde238c2c986810d2213d447887cb0f16340438b87d10252112c2df417f8d7a23aa09fc13f029f0ccc44c413f93f2006409f81b50dfa0dd41f7878f0f2227b4401814501de2c640a7817f0cb627720bfc6cb0aaa1ae4689414f81de0ccc40d88af0a4a130c65684eb0ae2109c211888305de0bc42014145866622b209fc3a5074e0554199838905da22b41a68a1303be042209bc019004222b445b88b10bca18bc1604021826e00844d44137866604da09ec287068104de65480fb8032399a06ec63b146903661d28b930dde033e2c986811a0100764748ca911d900660008019003a033c47a836d11ae0f7c6c98b38819f000400c801d019e24ac1af89b706ba225c1ab80d8819f006400080cf112e00741b988d706ee346a067c001003200741ab80cf01b307143ef8ddf0da1033e00c800105da00741ab89b706ea235c03e80eb0f56037c4c48e3c818f16ac0a2405580aa226a04dc37706be21f2042c10308e901960ba809b02e1006600e83570032033c042806506de0db40dc4085819e006400e8357018d01960678019003a0d5c04280cf003200741ab86d31ace134408d82ed07560f4c03280450b1611ec2a4854b01b23952032c01d06ae006417683ab019e1b443698d6709a2046c06e80650b1615042a386c70d361bb2032c11b09a20064032822481bb0f441e982ed0da6359c1a3858b08f6152c5fd80d986a607a4524827e819f006400e83570da61b442b980cf06da39f2067c019003a0d5c36985730da2033c0aa835b1cf9033e00e8357003239fc00c83250551019600c801d06ae01941b7836d037200741ab8d67003a0d5c369857306da1b4433986610b3d019600c8065003a0d5c52483331c4d031e5248b80810b21e41b98e8880cb006400e8357066639fa030c10314d1015603e88a5069a35043f8827b196e1e5201cc637144d006e43a801b1131006600e835700721c9c54580550d76212c44a801905e60f445c28c4d00ca083a00cc01907be046c4878085135206d419e88f301a6007402a889515161c9c1ab801909a2091416f863b0d8e142c53480f9020626840d680cf00c21a444c68deb091a2fba030c2df00fa212c21e80610d6a0bec28487fd0b521c2c239406180fa0184551825f018e11ec1db40c785be01f4385874708e62f42042c90f0236012406381dd089d0186378834d09fa09ec0bf40398d7e007401c80610a16146c1134061803a00e400c86bb135226bc3178329121e01843ae89a10206201c4d0884b003a0d5c268889501b214341768137027a2a8c25e808501860c4410687fd028e053c1a986db169e1a92042c10317522be2030c329121e28c431789a9036a212c00e833306ae134408d89710a8201841ae80cd06e6055414f88d5154608744eb4061916e0144194890f0c5e212c00e83570032225406c850d05da23540b2813d059a26cc30d82331a66096c07c875f0e7e04ac06183111cb208345e84039866600e419481e2807316d417f835707be0ddc1ba835f02aa00e45778d710c5e0ca406383f100c206cc0c08205198a0ffa00ec01d000202141948afa811f0a6406e40858002007457d8001003a244400c8085135606d435d89b70666346445c88d7059a0fac3c7879313da1cec3ad8b1913461d744b98b0500a2254444b82d513610216000801d122213445988973066622e404289a3198a26d424c8e3c810b00046b88e3c80c73314471405b83ae096c1188c38804f021c5518cdc803b016c04283291cae1b0c03186390882016c042811b09a2007419486bb004e15841968cd7019a069c00c882111ca237c44d88f3022a055404783eb0f1e1e443c987810e961ef439d830102c6067426b826d05ca04fc2438272811f208c16382cd117619cc36786a70d5e1a3c24584bd0f2a0f5c5c4406380b6021408d84d1003a0ca42a08a3105590076042801d006b079c53180fb0d2213fc19086f2803b0214189805b004e069c00c832d0eba35e40cf8e570d76094c00e83eb0f261b0c39d88e31836226a00ec5610eba03340d380350e961ef4361816309ae))) (q (q (ReplayFast.packedGroup 6 0xc0aa835f113a0e9c00d88af163227b43c78a03116214c43bb875106860d043be873f020620644548007050a069c3a6813b05561db454a809118ee229a022c0ef050a14c459288c514a9006e00e88b700360b02001c01d0192000c02288af00d222cc1e88c750de21bbc45385930d021a4428b88b51b4210c451c4069803a22dc40d80c9000e00e403a404b8f9613ca022c003003a03240038525098636e400d8044808f160c6c7404587a2206c6d980350d8e1bc437782e30b521a3c34d805f0bc2279403482790545006e05680c88007007445b8075003a227440d80c9000e0f7c08d804b115e00e40018875008a22c463a801d115e145445b8377116610ec45381a7113a040c40c88a3000e0a1464a88b51b42006a022c11b008a032400e811b07be001c0018875103600e445988a70a2e032429886c70c2a007445b8377034e040c40c88a3000e0a1453188b5003710c451d80d9008e08dc11a80c080070e1c142815901de000c00d808c80730bb41c3821d131200e404a80e31bfe27143e7404b85da206c29284c30d6e00e454a8525023634ec0b2843c80730bb40258988803b0cb40648ca10a62001c01c8049003900e616f863b04262a9433787450bb21abc6ad80a300f6090c01c408d871a0bec40a40558ae234aa024c6bd1a6d00c63338762803b0cb4064801d02aa037419988f30e4e32a4046401d8092030c06480070032046c19988d911e60374475805510f200c41d2801d016223b200ec5b5003900c647588d907be00c404988ec81632c743c440938aca23ac28a86fd034e328429988e30de229cc2c988f10b7610c405887d080ab208c03e838d00aa0f54551811705ba019c04982a1042220e43f84093871a09ec1a48e0100c9012606484d5009204fc1d28007050a006408d833307a60f5446c882111ca208c0438089011623ac00e8103036a1bf428a8141024a1cdc4f6878b1376024c18e40498192012409fc155194e03746548333011b236447688eb074e06d452e40498192001c14283df0666236441088e501ba23ac02a8879034e0ddc01888ed0dfa145410b85650e6e1ce439d878b0e961e4c4dd81630f120fcc04683ad0ed900c646c811b0bca14c402489030c2a238c01888f080ab208c03e838d114a04fc0ae8055102e0924108806b054e05d41a58acf05410576411807d071a2294700847904f60844035835105420a9c0a18960827f01f41c688a51a29022e29281ad0115032600c88ad132e1af400c826a818b0e9c52d40c18a2e069c081823f0e6e1e3c092812907d60314026876b05a5011e209804702c100863cf8416800f03040108007027e057406488b70652057c0b4c3e31135057e19483df12b237042bb856f00be199436889cf07421bbc378864f0b5e064442f415d865a008209fc0c100420cb406488b7019f0cb4261852518ea00d4518843d188228cc2c0856f06462dfc02f40c980420cb434440c180320084456831314f50086003802110ea22641b980c1116e033c06440ff87160bb41d186d3075615bc1ea85af07021bb2064c89d115e040c0d38019115a31d4453843b0a2e325445a843101621cdc3c787d1024a04a406180c9018a013409f853111621b1407f88b31b4228ec06c8237046a0fac49782c70b36340427c86810f961ab40c184a902be16e209fcc75114e22bc3638a3107ba185426f8a3b0b6a08dc11a892f02f2166c2d78a4b1a01033e00c88ad023601c2060c007004221d444e8019115a046c63a88a700e222bc21d8517192a22d421880b10f1e1f44060853111621bf43c48a3f18d5030651882c08163040c3c5823f147e13e2038cc750a4a28c41d940218042001c00c80b1066601c445d88cb117a32842858525019e2332038c333003201c448288d90c76328407f817a80e301c407d80c106e618ec36385330876142c09f81a70db2103408180cf1042239446f88e311de05a439b87670f1e085c09480c9018a010c026817f07d60b1c164815d11e21a4430986ed0452164c631831c82bb031406481030c2e10c451d8229046a099c384870503da1fd4386859b09f234043e5868b0306195c322815d051905fe46f88e510420e941d683af172629cc391859311e21c0411a882882d3238c081878b033e0e945c98a730b26327c478413f8c6e04de07f86c6819f032c08181a7019d03fe6e0866b12b2348c6cf40c181f6069c00c801d0196030431d85e507d1030631b86c70bca14cc060896b08ae040c14a89a681f7069c00c88e9131e328406581030a16033e030812517261cdc2c98a2080e3046c0d680710a4a022e36386370c5a20b2038c3df0032033c2da81ad12ce23a431d8ca1031a147c6308a8912b2022c2a48b890a8e14241d280f900e1033e06e80ff132102c600c888b066618ec65088790a8619ac4ac80b1126900860038019004206d40678997121e22541998ca111e6142c29280cb134201840818217155a068a067c021019e04dc0b483770dfa06d41998a3101f614940bf86bd03020fbc0cf878e819f001c19986bd10f103064c88525133500c637780cf0de1001e00c8007006204fc19688ad113616144ac83e28063001c0188689116d00c619680078032030409f8007119622ec2c286cf006205ae36088d080631b2438d40078032030409f86c902b200c4003898511b2) (ReplayFast.packedGroup 6 0x216c49880510c3608cc0168933125a1ddc3f1875915ae023412c82af03da0b3c4608b3512260eec5f18942821b21fc5eb8ac10da5034e039805511ba0ca447c8233066a216c36385330a7214b449b893b1272037c43f80d31cd1037e081817f02b1034e56087de811b186c10a407380aa237419488f9066a216c36380730cc21b44367839d010624c409f8cc5176a33ba041c5330a7233ba039c05511ba250419488f9066a216c36380830a4a01ca041c939198a24c429980738d7624da02ac6c7011a01540fe893d02121acc0f681f5118206e403981ad0cde17ec12286c7105e034c06f89310a6614fc210845b0836071409086af086a0b8c3f783d7010604342d5814d0331037e363805503da07f449e81f5118206e420580d30cde142c220861b08621b0c49b85370cf6216c02884510f4a27ac30086810d4e1a9417184c080ab1b1c02a80d38a620aca02ac6c71c6a045c363808d09e2216c2a08119022e24c43638055011a142c047c16f00a2034c0ae4055822e1b1c02a808d92721494159405591c230140eb8aab00fa24c4363802d105e015429e853110b624dc66286bf11f224f43378771043e1fdc1238147036e172404786ae80ab238460281d7155601f41ab86c7005a015429b893701be1afc35982fb127a3a74505405589e201f4498885b0a82331404688f90fee01ac02a81250b06097c0bb81750286074208bc6c70a660aca084c1ed03ea282c4604105866a2374016882f06ae23846028aab03ae01f40e182470fee01ac0bb816d0afa15b40a18435100a1fbc6b740df80520cd446e802d105e0d5c6028aab03ae009c0e08b4704be019c2c4814b02d9009e55180270de206441a740b9814201ec25e8cd8813f2384602402d805a24c431c86c7005a24c42998e4f005a24c42998937013e24f41868a411cd1027e01689310a660772017cc95127d00b608b893d0c5e00b43638109127a13940d181d904062502016c117127a00b40998a30805b24dc016802f114100b60cf8943013e045c49e81df048a048446e885b127624dc28c862f088200b41878307061a04145cb8a4101be02e4059843d0d8e250443f85410dee2c14284873b0b261f54635419f813e045c49e81df048a048446e885b127624dc28c862f088200b40618a310a820c3c183830d020a183c0398a41033e037c21e887f0b1a036c58284350e7219b45d641df926e0ca474d4117822e0ca404f893b0882030c47c86c111ba0cd442d81df127210ec35f893701de21fc10b87371452078c19988a083c700b407187f7066a216c47c809f12760914662893f0c4e298c64785dd09c6250c306830d0da6166434086e11281077e36088dd066a178c22081dd03b720b42928d30833f15542af86d31281027e0cf893d013e0cd408b409f813e24dc0cf8436813f067c49e809f0652045a0ebc8e106f5027e0cf85310c92110447c882d127232a404f419f8c5e067c2f28936833f00bc2688d711272192422088a11d360cd4194885b11f239840cf402f86663a6a016c02f005a075c4a081d903b603c40eec6bf126d076e0eb8941005a00bc08b81d9927a2a8431785f883af1aec49b80f1040507161008942837318bc59941b385de29fa06cc2ed070e1b5c07580d90fed06b62ec8a0a824b20bc21a88050cc60a9417183cc820b38743fb830f0bb2124207dc0fb06a502de014885b122606b449c88f907761ae42928c87098624f405b812512623a8406180ef0e6e04120d6cc1111f1068e08480f101c613944f487f6824b0ccc4508125066a216c0b383290fc224c421e88f9127e331449c8c870986285c51984eb0b5216b4211811305e2220a092c1250666228419488f9066a216c0b387e1126224fc6628d711271027e450885b013e298c498819f998a24fa092c333065220c445088f9066a216c49f809f0c9224c44168124833b0cd44334183897a1ab20c0ccc5131d05fe39b817b93da0c6a0bcc7850efe0c5c1a0822903d505962b78dfa82c70254427408b865a022a0afc1af06e60fca02fc2f310be0f446dc834f03d20e3402f415d8fd61eb42f18aa10c5e309c147893e81a71dcc18180d312b105660668216828300044cc801910e5034e06980cb126e161443f413f8a6e149442d8125998a24e2084c125127a04244a0866b0d9e138c5184125861e045e36088dc82130c3c10141058e8221fa07dc5d7050209fc15e834e81c3149421d40dd88de11ec33f40d981c20232068c0e31669033e122800681930e9c56b40c58442083420340c181a2250446083691225020e04183d9030e3602058c653170e177c4c040a3893e1fcc3454093969e0d52034c01103d205cc1aa405f8212217a003c0190236001c00d8069115a19cc36789c91a46160402f868f18121bbc0cb85af019e01c2048c103018901a600d800701220cb40348e2f05fe19cc31d82df0d9e348c35385810d1e330a048c007003601a4199863b0ce60b7c53c86cf1a461a9c245868f0f2901a600c806911160f7c53d8333149219cc31d832d19420e3c3678a7901f6122c2e3875d0b16130403ac9cb171101a61cf86e71b621b4200ec4db1a49006e00e801b0209011635e88b680370ca4001c01d003622bc45b800302aa0d7c064800707be046c44e83a7163227b43c78a03116201a419e804510e901a6064801d116e)) (q (ReplayFast.packedGroup 6 0x17ec14942638bf60f92125c24b00050986395800284a70a3c00142519586000a124c8310005091e5878002848717ec30f42419732000a11ecbb1000508ee7408002846f398400142359c0a000a117cdf3000508ae6de8002845336640014227981a000a112c5fb18c1087e6478002842f2cf4001421594e6000a109ccb9000508466598002841f325400142078bf610b2102ccbf0005080e5aa80028403309400141eb96f6000a0f3ca110005078e5318002820f041c00141df96da000a0eecad900050766533800283af1f8400141d18476000a0e2c4390005070e2ee8002838318a400141b78bf609020d8c6130005068e308800283431834001419f8d22000a0ccc5fb13c906262fd85e082ff175400141778bf610fa0bac5fb0d3105be2fd843c82af1884001414d8c4e000a08cc1190ffd00fe020803f0bdd04ce1e286ee8263003c002800d066e04c43fb80011099046619881188047110409283130082003c011882d198a20f2098c00f000a003412283370fee001c19d8812825b01444044125826204940078005001a1fdc413832910460cbc0968077010201fc0078023003204dc48b41318656209a096c6c110850496425882706521af441141198d86208a01ec041007a1494519411785ae34d2086c39519bd042e1c286d281ff2a446f740ed8b0a19ac57940c5872a2902057c51f00a20f3a001c0031c7e000c47886c1135a04dc35e89b280070cc449f8125066224fc00089b5015e02c407f800301da26ca001c33510de02bc423810d098e031404a8893066224fc0588001136a00e446989b306ea04b408589a7035e267c21f8329121a046c0018103019e145401282cd022e25ba085c99f066224fc00089b50652243419a8aef10de042c4b78103034e368c08c412d8dfa29444d3410d936603b405782ed066224fc00089b50d6e02c44cf8329121a211c01c85d911a637fc1ba810d134e1bf4518850b0a6e14cc437810b12de040c0da8119859a045e0288b2e821b14c408640b186520cd403840af866a249c08b89b3066224fc1af812d000226d4194890d074e211c437810b015e234c08c89a70a6201c44cf8b1902061ddc3be87510e7e0d041348c7512de368c0288129024e066c0d380c3187e1d4c4498dc30af21a3c33180b082330ca44868331127e21bc00089b50216249c08b89b306be04b41d38a030f1e27b46648130815f0ca44868331127e21bc00089b50216249c08b89b306be04b416680af0266269a057c331127e00044da810b059a0ca4486886f124e045c4d9835f025a0e9c4c18957108a17945988615087a25bc08c8051133e368c58c810316421ddc3bd877d190206840d887510e221cfc115822f0e460d0c5728127015e1c0208bc12d066224fc00089b5124e0ca4486811711a60cd4437810b059a05344d385770c7a0624449874d133d053608b88d3066224fc00089b5025a0cd408582cd10de249c1ad8329121a04ce0da8b21026301c44cf4117825a0e6c36986d11ace15bc08b412d866224fc092c99500320cd443741198a42324a08bc6691b85043644184e909d615a421140ed8d7226b2035c06b01d9042e003886e821318d4432410583520f3a073c4c90a0216842d4853481b304cc096850481a7153c0ab40b7872e290204fc4cb02161412047c6270d221a5a045c59900e7039c3be4067872a292202accf90ddd011e23e80150016004c201840709cd00be00c811b000e26644d1808b117100b60fa8256805300b408c88a10052237419a832910b623e4039893100a20154033893703b624e421d802f0a2e33140818943127e189c5618831127616640478913008e20c449d833510b6036443f81a90252346439d89410faa0532023c8a111f2014428b8cc5127e2b0c047891305da20bc04f887f012a0e245d889e70d621774037803b09da0e94023409f8b32040c28b805103522b8c094408f8206304455986f70efa250439f810d035204a2033c43700ab00a446e83290232228419a885b00e624c431786c700aa24fc03380d3126d019e19a885b114214c4292893b087600bc147872b1286250437b80b680530464450802900ce1b0449e862f0d8e142c361893718ea14dc292893110b6023c49c406783fa24f4317810900aa175449f405f8d22340a014c119114200b4417835711c2075c04f8aab0052019c3628055127e2634082805f086a097c1e6405f905e052c1e6805f00ca250c2b8856d0401041641783cd04be10d40a5854900c9019e03e802d105e1b1c3178639127a1afc49b8105098a131c1e687f700ce1094092410599fa13ac238847b08920492014c2ff02320cf408280290262046445086c51ad2015408b4119866623740b78333023223720aec0cb042d053637b8c6a828f186c6848b3b04b100be49888f9114224e421d8cc5005d04663618937023204de3178136827f19a433e412189fe10ea08bcc8f127d01ce47c82450c721b1c02a850b0a5a14cc29c893f127224dc49d80730f961c5c0ac86c311ba39a40868ac30d1a116456240d3886e015449f84d108822e6473440cd8dee1b8a039c8f9020613dc5c8842f0b32323c4a140558d8e015446e832911f20cd442d80d31262331449c8529127604fc49b80730a16045c3de86bf0d7624f44a08a41021a0c2c2b080cd15e2076208bc8f9066a) (ReplayFast.packedGroup 6 0x30d216fc6f118121bb403b80d50d3a072c24a82de81bb091c06e82ad06560cdc518827f120a0ce44568289051e219c0c0c18112cd091e12386710cc2035416b82ad1b550c9e74a8997048e1a6c33886610dda0ab406a42478da21b3c14f82d701aa1a3c60486ef05820fdc35541dd85be0b5c4cb814b8cde30d206bc6750cc6035204bc2ab0de101f631a832b120a01f404b898e80fb219c0d480d70a2a057408180610e6e0e943c584f50b261664378899880db0a24147843a802f01f41c682ed1816005c03680eb0ffd005e0a58016831b091c0ee823a80b7063402d41ff831a07fa192c18d18710c860c68bf485bb063422342d5831a1c32143c18d16350a060c683be84fb359418d8a4d10b107360fa80c51195061600a8dc482a3214c00c88c081d304c45184011898a0b5416e826909d20a042a9801105de03a4077830d030a05440e6800f04fa3582140c2dd014e0b6a10fc2ab181106360c6828711ca0cc419a83291266218c00c807112e906360c68281131506360c68979050e239424e849b06520cc419a89011266218c08180070466325c27d418d831a0a1c4728281131600d61998035029a0ca421d821e85030a1c4728001066224ca0c6c18d12660a1c0e088e5066a1b1c431853305010636143833111c900d601a818c825b186c096404d8a3e013218ec37511910c562da858e861316d42c543078b6a1622180c5b50a810bee2da84c0839f16d40e742f98b6a16c2172c5b50b5d0b8e2da858c82af17440ab42df8b9e055a16ec5cd02ad0b6e2e5815685b3174c0ab41c98392055a0e5c1cb02ad06f60de8156837f06fc0ab42d78ad6055a16ac56902ad0b4e2908156859f171c0ab42c9897e055a161c4bb02ad0b062e281568567169c0ab42ad8b46055a155c5a502ad0aa625b8156854f15d40ab429f8af6055a14dc57902ad071e0e38156852b170c0ab42938aee055a148c53d02ad0a3e2948156826314c40ab4047808e0f24098428d892a20aa124c24902ad0a2629c8156850f1af414386c312e90a1e4c381370d8225fa140c01912e909c64658c75118d085e51888d081c3085c07086c684db12ac2b185c084cf359c36986691b9908a635c89b6843308a410f4179877605e2032c0f10689000e1e48002802f019400b817082af08640ab88ec84331af410c415784e2086471c8157134a1ae410c41c38386271407f41579462099c2928533087605fc0ab8329066608f41008a6105de1ada133ca310a661494194833304ce22c210cc9a9050224ec10c826d10d6006409b899084db09b4739421984da23b410c8271866a21aa10cc281127626a413688ed1a32233c4d28019132208641c5832902aa0a0449d800104da23b419a886b135214ec5b589ab019e22c448483150eea00cc138428184da0cc4476427f833e1bb210cc9a90da61b446b3856f06fd064e03b8219001d061e37786ed0d4e02a40cb807f056e02041ed41138226064c0c383fc84e71994367426d84da38ca123c53f048d09b613689a884e3085c4b5426d826e0fa2026c04d1651096e148812882a70964144825a81ff004413c807d02a5000e00180fe804f000c013406f800601ba01cc0030071088e001822284d7000c4a9426980062602132c0030841092e00184a2840b000c40b41bb800636ca0c7c0031bfd04c600181ba824b000c1024119800630ea07bc003080503d6001847681e7000c20340a5800611b2043c0030149020600183d680ff000c551407780062a42023c00305b5010600187ee807b000c55d401780062a12007c003010d003600180190ffe005c3fe811b080e1024201847708f200043d58007007a1fc400680410ff236e4389800f0e3e24d42c281b501e613ac28585330f1a01440578b1503da07d43e48e7d0bed010601e80010f56001c122811b07be0c4c19e403d800600043d580070812101c00b87fd0d6e00643ff811b08f2101472a832916ba0994007803f126a1f9c3a682cd1a321e9a00bc6bd0fe20ca400c87ff00021b243d5801b002e14cc01e878c802f000c203811b00321ffc35e87f10d9211b4201847719c213ac60580170b1d00fe2928004807b000c3fc811b08121014038803f0495005e001801717a1008e00187ec802f005c011830701e5008e00184070af214c44a940178ffe03dc07a863d0d761ff2007c003080e10240078acb0fee00643ff88170d6e0c24369400f8006046c3648407081211b423b84790fe21adc36982fd06ae0cac3fb8019000e1ffc0068047102e14cc285853101e61e3400b8d9700a206d40c787a6801b000c23c80c30196374c40b400594021412001c131001a00140078077000631d43c64003801e003400280770f520494189804100fe1ff400187ab026e083c3e48023066a0202001c00f001a001400087f700060ce43fd4003801e003400280010fee01dc01e87e70f52049466280030662020636087f080ff0034007800500fe00043fb83310d7a1fc203fc00d001e001403b803d0fce1ea4092831300821eac1078cc50ff614dc19a8a3119c901de03b808100fe245c0068005001e04643fd833504d104660068005001e01dc040807f122e006408c87f684d31b0c3f8403f998a1f9a001c843007e000a05cc5fb0171017e02f8002811f023c00141e183c2000a01ac035000506360c6800284cf)))) (q (q (q (ReplayFast.packedGroup 6 0x73e0bd8677039d085e1358331046d071e10b88cd051e1b1c466828f1462053431c816f118e2334135844111a2073408d832b105a071a10bc26b042e0cdc44c421784d60f7c0e686b911a20cac5db823b118e0a2410b423b848a13c42208cc503ae04c411d426f82621b1a135c26b04de1ae446a426f84d6178c0e6811b02a2232c098829300a605ec0b588bb061a290c73e426b839a046c0a888cb0262085a0e6c853066a22ec0e682678d86232a11fc6bb11a9073642981cd0c5e234419a82378d8222ea113c56f1b39073e33285eb0b3e15bc55f41cd8a6e1b1a0e4c001019e235a0e3c6bf1195070612186b6837f151c17240bf85a6130c05f41a5839206fc00740f3898e03ca0b8c2850741050e0b881430079058e0b1886682cb0e1443388ab0da619840b2418b826226dc14984410bc6062c5ca86c6831704c41498c4105b20b6c26284c30315067613386d08323066c0ce833510e605040d38897053606420cec1b5066a21ca0c8c39902621b5c035826b098e1eaa002c6b505e200120c0c191030223d436786d10b0a0e5c4a18141047217f20c8c661032106063ef839d191a06020c8c1810fbe23d44ac8b12830315cc15d417b85261b3a0bacb6301b5052e3478c0905660b0a0a2c1c7001d03ae2b987de816b01b41448236808f0e9c06489ef0dfd005e53e80eb02ea263c00b862f020d005e0ba898f0eba259c05a8997029624dc023801711960ccc19a88ad10ce0b34119831d01bb278c04640b5816a26640ba898f029624dc02380eb002e232c33589590da20e74055888b123e03740d787750289037616b82ab01b905d60ce8047029624dc05a899901d6005c4658103000e18bc3638181046606d43ba891f0156265c18e817b0f1d02d617f80b4808f011c0ce414b85fe073206ec29f01b904d613780a281d70cd4075411184ae2cec68440eb94fa00c449b8001002e232c4cc8333115a219c023899301d6259c0288c070eae27ac4f6861917c503ae0188937066622b44c98867008e005c46582cd03f21d744c78329120a2b4c081875713da322a023c031126e00044cc8333115a005c465814d03c60ca410c890500da04443ae80eb131e011c1d28214808f06d4166823f0f1e0c741f5899706ae0dcc02386d30ae6222a088c031126e000401a899881d7067c0e08186817f0aac28040b5800202d200bc2ff016a005c48f8329120a0e9c05f80d7132e0d7c19988ad186a089c518833515ae219c4f681810f1e280a06bc39b0da102fe0a58673132d005e17f8017016b073449b401781d6005c1c386f100fe02d405f89930c5e275a05fc38705da02d4188813511160cd44338331126e0ccc45680170de20f4448283a50dda1a044a4827f14921d944cb87eb0f3207fc3c4896703022a5205ac21d1326082410d87ff002e1bc41e8890500fe1bb43408331126e0ccc45682ed129209fc604833503121d9443386b70fd607fc266896701aa18e412f401785da0e1c05a8d17002e044406b82ad111203545b2807e802f0cc405f81750322005c19a81ce83230cc405a80bf0322035c0ba8889010e1b242a38b7d060d02fe1c38997034a02fa0bac0b5066205d449b859305da0e1c37e819101ae0d4c4448279074a01fc152888b0f120ddc0d785650f221e5c40187d90d9616f432a84a90587010435542a598162dc20c8c0eb126d05d61768387032e0d3a05ac0b502232554075c001133102fe1c380be81af1bac1c382ed069e02d61c3854f05da03fc0c880b500fe1bac1a480d700821aac04e82a4817f265c3688d670cd2035205ac38705da1bc41a6834f04f6044405a80eb114a1ffa05ac6f102e602d405f83110d6e066410a411194ae262405a8172820b044444440478ce23a32018c337115a0cac482810504660ce4433804713320b0c16f850b006214b44c7859902063272018c2df0d8a0b0c0828337115a07340238967062e07b40fa81fd1196264c170803119322ccc3378c190d4e12240ba807b05f50c5e1618105039a0cac4828337115a0ce44338047133204b40ee875f07761cfc48f8c3311161e1c54642c3820a0cdc456832b120a0ce4433818105bd02e6161845d08c602e461b418185120a3c0c042df839a28c43db410583c6073419b810506560a2403682370f6d041e14786c6820b0734547810500ce232a082c1e30a160cac482804713320b7c1dd833910ce04144b38107179e263a082c1cd06c20cdc456833910ce014408287b685bf073417f891f05be265c1c28c4485bf1af40e6424796fa0bea0eec233025a29b418b4047808e073619888e881bb302406a4047866e22b40238967151e0ce443380dd0eba0494195898f120a040c119831b0efa1cfc360815d132602dc4454047866223a43608993039a0d5c520899706ca0df4023888a839b0cdc456833910ce0cc447480510d82264c06e851f151e041619888e9066e22b419c8867039a29040828bbc839702bc44540dd87920d1406e82ad01ae232c193824681bb0f241a286f10dda0b7c03b869d01ba072c0ee4345868a1bc413f807707960f1c19c82e703960b2448288670d5e055c1118639051e0604456434585660aac01e800f131e0b2419586ab0d5e088c482819f0c7222b44b38339198a219a123c3c9050a091c4cb80dd05be0acc01e800f05921ab434780d50cda) (ReplayFast.packedGroup 6 0x446e832b11b2037c11980630c3628c406e88eb0a4a23a4028850b017a18bc20580fd07762de43bd877d0ef21c44392873f1016023422a8b05058e12a443c86ad016e1a0406688f281fb037c518811b009a23d400088dd065623640aa81010bce22ac07e410180c6037c51880dd11d6149402688f500022374195811b11b218bc2f18441040e02ec5f580fd83b223ca06fca3101ba23ac29288e900c611041208e6281bb013447a800111ba0cac08d889b146202f446c8063088213c4662843b0602094c13088f311b61bdc60840bd9462013447a800111ba0cac46c806305220a3c42a88eb047602a619b889a806f1afc02688f502aa000446e86bb11e60e1401b4063809a23d400088dd11c6078403185330a5a0a2442a88e911d6166405e88ef0152236435d8103172223cc3e587170efe0564559887902aa042c5d088aa817b07844718533042502a602688f500022e8a044c33b065e0632031c8e30a7e078201fc32b02ea130c519803f105a054405e88830845013600f8a3119c6013202dc2cb046203745e2404d803e28c409788551942037c44d401f803e215409c8537024900860dc807c803f018c46e813511d61b14285811b028e0064003833d11d2037c0988533039e06d4471861b08620144010801f04b5008602881b50dfa022200fc8dd0dfa06d40038147003223a40e7861b08620144080805b0d02237c02688210042007c2c980a903aa1aba054c04107b21bc200fc0510862186c0da804b0bda1c5c3b084a90f621abc00f82c704b9016e35280a9095202046f185ec80430144218861b036a1bf400c80fd045a18043f587e90ec21cb43ec825900b6114413681f3004103f619280fd0462390a080c8df009a19bc67240fd81fa1c1402d4089811212bc0408a3d0bd9016e08082d50596016a026c0510862186c0da86fd0d9201f4545831d059a1e4c5978b0b0eb61e0c0fb804d00b504d6292852f11d2006442a4063866e226c19c885501be018c292812480c70cac46c833910aa0cdc44d88eb026a14cc03181ce826b0ce442a83371136037c092c6bb11d1037e47982170bc6037c09288e9026231d40bd82270cc2388a092c8f30d7e085a06fc8f3026a238c0f085330a5a23a4475801911ba049419588d90466037c106421791de2fac3178a31026e29044ac88e9003223741fa83fb072e1bc45c486af052a122c184413982720cec44d413991e60ce446e821711de2fac3178a31026e29040de8187052214fc297832f11d20d5c34088e311d6236430d84310466181c3f587e90f321dfc39780c9023e05542c9813907222e4c1668879035e0faa10bc5e3025e14dc5444135828e226c09a82138d7e23a2106c879072e39fa0a3c337019e237209ac11b11e611042f18245039e05bc09a88dd028e08341094147848a073c22082270a4a23ac662832b11b104d612281cf088205bc028861d0a3e046c47986d90bc620840da820d0426089c2b78d230a4a1b4c32a867311d60d5c03e8cc508620b3460381f90eae1d643af875b0d2a051c4f587690e5a1e4c08082310c020a2c02683eb026a0a02109c7950d1e071437785251b4e076a106c581167d04be197812f041a084c67288f2842723d436386ef0d361a3c3678b890f2a1604544412f91de3394479820d11ea1b1c08d850f11360ce446e83a511b2078422081e3042607e403e8daf1c5e19cc1ab8e8311b6272c3678879019204bc3bd89ed035e1ca43c783eb0eca0b1c34082470d55084e0f083a50672237408d850f1136078c6ba88eb088205bc1098ad115a60b3403e8daf1c5e19cc74188db0d9e21e40648555025e30c43be86bf035e111422187d911d225f42dc4213888205bc3ab89ed08ea1afc07c8a3311d10836000833911b904be097869f05821bb2097c14b025e0acc2a386eb00822df43ca412f888205bc1d28157025e141c6ba88ea8297198c0a541fb84be01f20f8c6930d5a0adc37741e1952a238a0ecc89b10aa1aec67288e902ce149420088e2838b1a3c0e28c08837b08440cf86a7007a061a0a2c1bd028907360e68031126d073654980288393107c07884ea838f176475141c58dde065c17240998986148c04c41a785ea29120b5c1a7187902660e281d90132285a0adc6ef02b60d32060c0ef03da083411086951616003407c88390181053e29981090616092a04cc19505f101f604c807d047d026604c88bb029e232c04c88bb039a05ac4668245038e230400088d704e2073c66283291179071e0e3809980fa02620b5c07d11aa149451886b911a1054629284c30656376203ec1c91176073403e811b02a2232c09b816a839f05340708218839301f4460800111ae073c01a8329039a01f446081c91132073c463811b02a2232c45e8cc500e223320e7c1cd00fa046c0a8844104e101f603e81c7866222ea03ec16b066e01f448e88ba80fb073419581cf10ee071c08d81e102ce1b0c03e41e1913222f431781cd0196071c46188c718661cdc39e89ed0e221c940f881d703c2256411a84e1042507c628f80510bc6186c1198ad715a2249404682af03da07c40fd82871a0e2fa45b441cf872e1b443698573046d071e0e388d504d6073c09888cb042e1b441c98e5e842f073c09888cb1766071c38d41cf84d6071c46a86c7066222ec10b88d1039e099a11bc6650961)) (q (ReplayFast.packedGroup 6 0xd4c0aa835d003504fe06b86d30ade091a031c90b00c61b1c4858daf1ab1018e27186d31ab1006e00d86fd056a018c6a3401b921e21c44d08971074e1e7400d413b921e00e601c887081cb2214131884e81470ccc0e74091801a1fea037c35f0121009e09d813103c609ac09d8333066a0cc4013818d0052033419481310146243c0378870814709ac09d8333066a0cc4013835703ba08140aa802902620ca407480e50146351a09dc33100520cd4013818d016f005c00c8466804f0cc419a802700a605d409f8019002d009e0628335004e21c41358275002e0ca44878333019a04c40f1806f985e31d401cc9a1198a25c2013c26b04ea005c0988011004e05541768065007203fc0c780f3016d00461568010804f09d400b813103c6031419a832904d60ccc13a8017026201bc01380a31aae1b1a051c35f019a1b1c1d380c90eee1dec3a8872906820d0c0a58a310db22a546628833110a25b409d874d0eca0b4416586450145052e3178c7510da35d44304027818a09ac13a801700de04c4140802702aa026c51880e58db204c43638615066a0ca40a5816f017e0394434894d1076241c4468969133a08cc1d380c900a207fc3bb8b030fd6180c3a882d105960d041a186450276028a0a5c1311529009e14080c504d609d400b81310d8e0cd41948039152a0bb430a816f017e03940138869129a241c4b4899d04660b240ff814b0fd6180c34086ed02c6071a140c2750492005a13dc1f301e509d6198827504f30cd423341d984f21bbc15c82bf03b109e615e82b703b109d600c8028824b049449e42738d76005a138c6bf002d09b60818ba484d70ca41998335018a00040a088b902621b1c135897310e624440a68071198a268a135c0c5066a099e63a8140818b0cc4014406f82620774062829b01de090435a84c709de01bc18840c5853603bc09884e880fb031403e406b80d601f209fc13f00f9050e142814281bf037c03e40c1850a03020adc28502b509961428cf481af035c03e4191832201f20a5c14b00f9097e1b8807c833b067403e406580ca01f20e1c1c300f903fe07f807c80cf019c03e4185850a0612086c10d00f9045e08b807c835b06b403e40d181a201f20d9c1b300f9096e3aa807c84b338bc03e4039807201f212bca0b00f90946524807c849b129403e424b961201f2123cd7700f9090636b807c847f1ebc03e423b98da01f211bc29d00f90106020807c846b2a0403e422194f201f210ec27b00f9086e334807c842f0e7c03e4213850a0ba2106c2a300f9082e331807c841319d403e42078ce601f2102c38700f9080e104807c83e7086c03e41e1853201f20eec39900f90766150807c80d701ac07786d7182608120eac3a7153904fe1cd80d70da60b5c09f41c7855a37220dcc01711d105260a4832b10b505264a581ab000221cc1ef8a410c5e19ac09b89590652061c3478a07010605241d0418d873601f20bac18d10e6000442d8175159609d442a417582ea19841498867031a21cc000885b0da20e4c3618854831b06e40c68175158e0b3c363418d92b221b436786710cc237a415681c705b604c40c641c78ce219846f482ad0d3a1bb20dcc1b90d9e19c4330869b1bd20ab437641b98526251c433418d8d7e219a0bac2d702e905260a4886d1a3203f20a4c371026e05220bac29f1bd1058e5b2807c82a3087403e40fb90b61bf42b281af000221cc1bb80fb146231d4317850b0a4a2184434843b040610c408288510c3605442e084a902be0fcc3c8879310061b2c32a86a50d021f94300415f858e0b340acc6af02a719bc03e41518c3610c43e887dd0fa61f544f5879910061e0c1f986cb058e19543538c270d02093430341058d7a143a07dc6bb10cd024e1d283a7172605542a7854d038e0bb408280928107219c041895901f6051e361803681f719e41c582ed1ace37a42a4854b038e03ec35b40838d8e11c413985d70cca315c05d83910105050e0a08637066619ac4ac8a41030e0e843478a06827b22144b480cb03521664081891a8273160436740b5816a075a09acc7512e504be4d88001127904a60da81030a2a2cba093c20b00f9049600c886c823721a400c898e8213012401b4101866203f6360803681eb2fcc43882b5048a000443988710dfa215c0b388611462073c31784e1184601f4070804702a90386166800110e6215c12284d1039e01c430d823310d210c40e987570f1e095c0af81ed02c5037e51884e1037103761af83a716b62c443c881e710060a5a066c00710a102f608480e304c900ee01d84c7016f31d467d40a990e2018c48740a59aa62272031c1b5012228aa01dc0a501ea0c5201bc03711de1afc031804d11ea000446e80a9066e226c19c885500a2053419588d903c6142c474813101c2149412888eb0b32040c57181270252030c0cd81a910f2073470088f30dee00ec60883a502aa0e0c0a183fc8153013447a800111ba02dc08d804d11ea000446e832b006e018c22080a911d6076c54440a9809a23d400088dd065623640318cc5015100de02688f50002237419b804d11ea000446e8037016f0ce442a4037913628c402688f50002237419588d90c5e018c06e88eb0a4a23a406f80b7006e08cc30d805107762de40ee87770ef607b43a887111666023403e8153027902de44d804d11ea) (ReplayFast.packedGroup 6 0x1b046f34063807a0a440f18a31065e00ec008804d000600a4031819b034a021c16283d30d56055466186c104121dd44854063874a055c15580538d8201164ce879d121500f61488a310022276c026403b800600a40038011009a00ec02286c10079011643388510262328201dc011007500f619d8291146222ca00fc6c7052205d443840158c5e18ec459401186d6004419a8333065209cc0018029019a073c098807114621ae4005401180220cd41998003005222dc4388019002e073c098816f065228c469d813a80230cd4001802902ea006400b813100a605ec00883050ce20d8a009c2891529000e01e8013003e0b9c1e481930d1e000c325833107f601346b38014803f000c00f803d1419007e00f803d98ea00c4198803b8d86013200fc013033e05bc19c8331009a02c4009819f00060cac47f82330662013419c801f0d0225a401d877b0e521d940318a31060204dc00a401f807a28c4198801f0262024201ec013033e000c19588ff04661a0403180a30eca25a43f5877f00770ce45c5886080271bbc03b83cb007a004c31c818280270cc402686ef00060fd40098a41002b1af44b840138dde0f2c01e8331009a1b04031400380060262005c99d056221b2001c4410d820cac19c833700de018c3178045011e002c33686af0972122c36780030189002e068868f0d8201bc031862f066e0bfc01d83190016004c00a86b301ee17c42fa818502a500ee349844106560cdc03786c100c6023c022862f0672064c06986af014e0b2404e803b0de22e242d486cf018900ee1958337011e05bc19c83f51482031401d80db13b20b8c2a58113016605b2069c04508820cac19b806f0d82018c047816f067219ac062803b151d0346220832b066e01bc3608063011e0114317833905fe04cc353866b0cbe1bb466185a90189023e518808f033e048437640b180760242022c0910d8201bc0318337026e0112037c33706720cac360844107f200f41fd80b100de290402284410de216b4062c6bd027501be03788b28163023c0cf8df10875028e19c80a300c502a6360804c81470c4c038809b8d7e00c2031c06301330cc40264063866e22cc0318339042a0cac037896d18ea0246361803080df242c4368cc5133a01c4538406585fe3392031c063066e22ca031c07706720914032819f029a018c0f58deb06ce26bc198806b8d7a0132032c3c7121609141e28155074a2b5c3bb89c306620fd402680650d7a26bc1288b5f06c20c0a032c245062620dc4368071133a073c6628c7512d9018e047822f0875015623d81c4807f164c025403b8a4a00fa01cc015007100161988029000a06341284005800a005c00c8278804f23e4482801910ad00960928992803721c407d884e801b30440aa4005818a006c0008025136e0014102815503ba225c58b80270aca1bf4000833311721ae44d8815101b90016000801b004a26dc1ef80050a4a268c19a8873066622e419489110a6625cc662843b0322009c37e806f02aa098402c400580360004194891100aa0ccc45c8335004e00944db86fd03220f7c002800d0406090444b85650076055406e80598d7204ba01dc1c3047e0e9402c400d804e000400d8191004a26dc19a80550652001400682690ae21adc0c78c2b0622092c722841f007500160008911066622e443986fd07be0bbc17882ed0f56055407881c906be01bc0ea84eb12e6268c501840b084e147c02880050f2604bc2178783049d003600d800106522444031815500ca003406880ff0f55003603280550036000419a8873004e00940a88203001a09a4071825b0075018e000801b004a26dc1af8055066622e419a8873004e1bf40c883df00de07544d18a030f1e1e4c4f6873b019202644b987b101860c441258e4480ab006c000833510e6009c01289b70dfa064435a84c50986037c4d18155065201bc4884025831a00040ce801b80360bbc1788335012200940c680d70da6359c2b7821b0015009600d82ef05e21ad419a809103e603c417680250d8e13ac182802b03b208ec3508cb10081009600d82ef05e20cd404882ed05d61acc05180270a4a14cc01280f5019e02a42b88583038a002a012c5330a4a006c17782f1066a02440f980f105d60bb405183df004e20d4213802b004a0ccc0ec805500d6093417b80d30de1009600d82eb05da028c013835703ba018a00dc01b138a009405183350162130c19980df0652026c63a80a9804e01540a882568137077407780a880ab0154066809b0275037e102806501fe03ca058c01b0d6d015602a8154815306cc13d83108073004c0058090804b063406b86d31ace15bc10d83188037028c00d802501ae097c11a8242804b0ca40518027003600e40ee80b102ee08140aa8357066a1ac41ef806302a20ccc01280cd01ca04ec37e856501ba03ec48388ff014a186c21880a901be14543c7879309d213b44f587830d8a179c61340a98dfa06bc3c483f3074a1bc42c9862f1462142c0af84a90bd9018e0aa833518ea0ccc02ac0cd00aa018c37e813a80c703940548b5b1a8d01563c789ed0192352201cc01b066a1ac4051802704960ca4188819908f6015432686ed032e01c4172401b866a0ca4038818f061a04fc19a8333019a0ca40f485d901de038c051802700c631d4072801b1726016401c401b82e6))) (q (q (ReplayFast.packedGroup 6 0x1aa00dc023003621c4082801b004621c4428806b000600a40088023003621c437e801f10c20384002401b803601c4011801f0022000c01480cf039e033409d86fd004a0014176809507120c740ad878f074a27b435c802711fe02144b44027859a06d428f80510c3603040054025800600a4011801f019e0334035813a803701c4011801f0022000c014801b019e073c06680e502760094002806a804b0c743c789ed004a23fc48a8968804b1bf41bb8565063a1e4440186cb0cba19643c789ed15aa1e5c3ec87930eb60b340da851f011a343c5078233046223ec63c890680370044001802310e2006c15a4023804605540128137005e0e2c02681ab000600a40118155004e009409b801f006a089c29284c508f600bc1c5804d06ae096400881b5019e073c5af800700720f441798db900a61bc201cc0e5015e276a01ac0030052009401e80350ce200e201ec02302aa0094008868f038a340c038402f800600a401286d30da2359c2b786610071009e1c8878700321d0a012c003004e009413880a8804f000c014801f00d2008c0aa825900221b64518862f01562904180804d06ae0e442788083005e06d400c81f50395008e00f8011000600a419f802702920064011803d002e05bc01f8a310c5e2564520866b0602061c0dd868f0086035413b81fa808727641918b88807f0064019c0171511008e0138023065200ca011c01f065a073c0b7813709861494282822718820c7c191810f0b022dfc0114033804e0cb40018029029203340268137003e004402a803513b6147c0018029040e0b340e78137003e276c30d81f500a209743b086c1133a10c401983a5007e1bc201acd23027200e2019c20713b61b0430d8051133a10c40434027867e007c0018029004e04dc038843b0066013401a803b833e053410a8211039e06c40e883da806b00d400381aa806b1b04005896c8067009c0388137003e004400180290666001401a853b019a0b3407281af0eea23fc42b890b11f6241c30d851f00a207e460387d7006604443af83a9045a1cfc3908c3d0649009e00880030052009c1d3803d00760ccc002801706b600640668be500ad00ee0018029067e00ec43380cf067900f600f8011000600a40a681e3037a09fc18086610ce216a401c403b8006013419e80030052007c008863b0076081c12882210d9e085c245830900ea0bea01dc019028601da00fc003005231d400f84bd096a2c0401d8081007a013419e80cf00b900f60218c751602000c00f84bd005212d401e803b0102009c008875d00aa00e41d286390d8e11641998005002e03ac066820f06b6006402bccf113e5010e580801f096a12f4001802902aa01fc01d403d800600a463a8b01008a09cc63a803c80772dfc37786f100721a4c2d5800e803f2c04001802918ea007c0228a8f0d7606e200fc01f0c7231d4008800300522b1c36381f10a1614fc0078211044a00ec002820704a2088402686af0d9e0d5c0f08217019a0cf40408149171206d400c8039169229d414680cb08be00940218b148077007c31c81f1001e1b1c29f800300522b1c63a803b0d5e084c19980cf00ba013201dc211000600a43358671004a00e42d586f1074a0f64013844d000e033443386c30a1d007e63a801f00762a22022c8710032265a01dcc75152a14fc001801f04e2009200fc01f00222a5429680550a7e01e431c8c75000600a401d822b04461abc3528225019a010422f841b0072011400b83290032009c049805710e21bf45888e1e80af1b3c0558074808b000c026833d151e1b4408a86cf0ae605c201dcc750cd600f43358a95000600a429f8c75016d007e54a8003005214b400880550a7e18e463a80570142077c35686af007619b40a9866b0072007c0af8045067a009c00b8093003221c437e8b1118cd0116194803d951e013201dc0570a7e31d400180250076000c138833c80770ca4054401f80f201ec6f0805701990046009800300520044026803b048a00f419e806d02de018c1d283d102aa007c518806f0c2a0114012886d12da02fc028899d0862145c0438049040e05ea043c35903ea0b3412e87570eb21d6c3c589c30f262f741f5811d09ed01be363801f8022000c01d8245007a0cf4036806301020b241e8815507b20e9402680290d8a04c4147811b00d2186c043806f0fd6007c360804102b20092037c07700d2023c340806e811f1bb40c382ad0cbe00e2043c03b00da000c014803d026201a430d828f02361b14008804d048a0cf403183d102aa02041d281fb003e1fac0378681030e19b403bc6c10049007e16681f506b21e643b9876107d62f7435e825d0246007a037c61b16e501b601d8245029a078c036821880c7025c0228b7f007a0044026800300521bbc37886930b260ab401c806302620a540128959151d01a6430801912cd018e154803d007600440268003146221b4012896d133a014428b82a70862012c16c87170336051409580cb1121014e0348188808b0044054403d80220134360804516fe00ec14881e3007a186c518832f121608cc04b86ef0de2267434086930b260ab42188607034a379c3f482a90e5e0b6408f82a71325011601d8011009a000c19782911462078c01e83a502de014c03186c1043e0112029c3a501ce014a031c2911462004402680630552) (ReplayFast.packedGroup 6 0xc744b987970a3e01443ec8b2f025203e44d184c30a4a32b40be8502802b000c00680290002060400a89b680230034014800300020604114400d866200dc018800d002213441ef81cd009100461958331006e003401880ed1a9600c400680ed066200dc0018e2d006202b40088331006e003407686bd1341004601880ad066e001c0b3843b001a03b4317801106620cac0058599002e04ec0bf80190402068c0d0823d02aa00240f2868104ca0eec0bc880f0dd100360188011066e0cac00580070006006c0b380ad08760074427887b112e0394446825303ae225413086f700190076018801b000e059c0088331006e0cac005801d10ae23fc35e800f00fa243a00ec031003602b4003816700220cc401b832b0016007400f802312d2003c03e80c4803f006c00e8031015a0cdc0b3843b0c5e004419880370656002c001817f03ae08042858009001e04f44b9401d806202b4003816709a2004419880370656002c0018873003e094c00e401f90d22184119808b04fa0594062401b8062007c63a801a8047040c0ae8a5f1915006e01880070656004419880370016006c42b88ff0d7a003c4878237021a2a6a00dc031000e0cac0098011066200dc0058003020221b44d8899d12da032c35e851500a2003c136801b135d007e1988543006d004e3ae81da80230cc401b83370656002c00380031172214444e8011114e147c009862f002e22dc3358a4111561b3c1fd839702aa1abc35388750776122c0d480cb05f6018403d88af16a202b405d401984c2075a008c01300222bb2009c3370069004619880370a660242005c013005e004400c862f0656008c083800b000a00dc00380270d7a009200cc0110016019c00281088023002c0028037000600a4000801f1625002e0038003005600b40058029025e00040a0818b0269002e0178033001618e4008875d02ed002e19880370056276c005832b0056001c00c890b120e076c04d40198072002c019802f00560cc401b8b5f0032001c0018233025a1d5c4f6803b14561ccc4d1827d0526042a01dc33102de0cac003882d151100e6017802b006b0cc40b4400b805e00ac198803707c600cc0158331006e276c2788331006e0cac00386c1001500ce124803180620cc40a3402d8056000c016803706620162017c007000618ec19b802904de0502016c0650057001c3178107003e00a41958337004605dc00880270662005401240278c5e007c0148a410cd625641fd86af059e28c2012c13b116d008e13780b4803f001c00180e902810046003800300210066003817510e2000c43980010052005e19880158d7a00da008c2890171003e0fa81a906f202ba003c003000e18bc19c82390d8d001e19c8003025e0cd407e4003800e000c19a804c80071b0c0014009824e06b2001c007003e000c01480170a6e0cbc19a8a310d8e078c026861502de008c00a890b12da00640aa80c9001e2674012800916fd003e3bd872904662ba2004c007002e0cbc00c80031396008c00f853703c605bc19a804d1462004426180d9013e28642d6802519f61bac007847100120adc17d82fd03821aaa00cc017000e14dc0f186c700460054518832f121608cc19a804d003e25b40b786150022000c014802715ae1dec388802d07aa00bc4ce84c301b200947228cfb09d600ac00c804104160874106402f8ef61ca421880731686181a016c017000e14dc0f186c700460054518832f12160cd4026802715ae007c4b6816f0022000c5bf86f1004a164c039899c804f005c003853703c61b1c011801514620cbc4858233066a013400f896d02de18540088003074a2e4c5bf86ef0b261a04012899d0a2610c430387e90e5e129a012c537098603640738cad09d6123c6f34023800e0cd4054401b84b2055200bc0070676005c544801b02aa000c01488ad003e259c0038a3101120cbc2978905131e0e9c3ce401b800600a40dc88ad003e259c003803314620224197852f0c3624144c782330862074c3ab801b04b20066166802c800f008c003801900372a3c0dc4019800600a400c800710ce000c01480230d760112003c01f0006001c00d8071087600ec013804d0036008c03880250039009e00d8071000e0554011801f0022000c0148333000a073c1ad80cd02760b3437e804711fe215c47d8907014a147c30d81b5063a016c2188b2f16161e4c0f781f70f06013c192401b8652008c026801b003b1af4438401b865a000c014804d019a001c0aa802300361af40018029065a073c36082cd03ea00440da8c4f003e25c44d7851f00a2186c5188b0b04ba14943ab875f13421e2c396843108a616dc253401b865a000c014804d019a073c0038023003e004400d8a310c5e054c28585250d7a25c44d08051003a1ec439b873d13d61c94613401d802228c429280550c5e054c00e811709a2030c065889512ee13b42118427018e046435b81a70082003c2f482830d5e0274106401b809a008c02440078046006c003832900920132003c011000600a4013801b07a21bc42c9805f065a008c00f8a310c5e0ca42858525000e013401782cd03ea1af44b889a100a2186c218825d0ec2012a017c3d100be142c0da86f11a061a4c0a9801d034e06dc6ea80f9032a06fc5cd84ed08161af44b889a100a2186c2188160804f006c01188710652)) (q (ReplayFast.packedGroup 3 0x3dc358816f0c36114421889a30a4a043c2824013800e003400182670051003e001800d005200040088897000e21cc0028037001605040078134800b000c00680290002004444b800b000e21cc0da8141000a0ca41668911002a26dc09b8c75002604bc4b989a303f2147c08187d6802b00041948911000a0dcc4af85650dfa0c743c888030d96195432d812f002a25cc0a7830f0179005637e8373063a1e4c3ad873b0f1e27b43cb82cd036a147c028872102d62cbc19082dd075a09540f782868023002c00680290006001c0008873036a05040c089b70dfa004409780150666001419480ef11720b341ba8911029e) (ReplayFast.packedGroup 2 0x680290002000c00288b9066600dc00381410d7a1b044db8137025d0016001800d0052000400888970016001c43981b5028209140028037067a0dbc007801312e6147c6198051015e1cf40f681fd0e4a04bc0a980090042095c0f3840b084e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1724058 : (runProg 6 (evenMask 217) (s1724058,get4 s1724058 0) p1724058).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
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
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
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
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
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
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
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
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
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
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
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
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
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
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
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
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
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
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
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
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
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
  intro h58 h92 h120 h122 h123 h124 h125 h128
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u60 := (R u124 Z3052 124)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1724058 := ⟨⟨⟨⟨⟨⟨(R u1 Z17 1),Z3873,(R u1 Z17 1),(R u1 Z17 1)⟩,Z882,(R u37 (R u1 Z1672 1) 37),(R (R Z2615 u49 49) u59 59)⟩,⟨⟨(R u71 Z328 71),Z3966,(R u71 Z328 71),(R u71 Z328 71)⟩,(R Z1074 u69 69),(R u37 Z1906 37),Z2806⟩,⟨⟨Z500,Z4039,Z500,Z500⟩,Z1305,(R Z2217 u123 123),Z3319⟩,⟨⟨(R u7 Z720 7),Z4121,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1528,Z2372,Z3589⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3903,(R u1 Z45 1),(R u1 Z45 1)⟩,Z910,Z1754,(R u120 Z2674 120)⟩,⟨⟨(R u71 Z366 71),Z3984,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1123,(R u101 (R u71 Z1988 71) 101),(R u120 Z2892 120)⟩,⟨⟨Z555,Z4057,Z555,Z555⟩,(R u92 Z1372 92),Z2250,Z3382⟩,⟨⟨Z764,Z4145,Z764,Z764⟩,Z1547,Z2409,Z3645⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3927,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z966,Z1818,Z2700⟩,⟨⟨Z436,Z4002,Z436,Z436⟩,(R u71 Z1172 71),Z2059,(R u58 (R u57 Z2955 57) 58)⟩,⟨⟨(R Z621 u5 5),Z4077,(R Z621 u5 5),(R Z621 u5 5)⟩,(R (R Z1469 u25 25) u61 61),Z2271,Z3439⟩,⟨Z795,Z1581,Z2461,Z3715⟩⟩,⟨⟨⟨Z264,Z3948,Z264,Z264⟩,(R u92 Z1001 92),Z1868,(R u120 Z2781 120)⟩,⟨⟨Z473,Z4021,Z473,Z473⟩,(R u120 Z1223 120),Z2154,(R (R Z3232 u59 59) u61 61)⟩,⟨⟨Z675,Z4102,Z675,Z675⟩,Z1505,Z2342,Z3515⟩,⟨(R u65 Z847 65),Z1609,Z2537,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3881,(R u65 Z22 65),(R u65 Z22 65)⟩,Z895,(R u101 (R u65 Z1704 65) 101),Z2623⟩,⟨⟨Z334,Z3970,Z334,Z334⟩,Z1087,(R u101 Z1932 101),(R Z2829 u56 56)⟩,⟨⟨Z519,Z4043,Z519,Z519⟩,Z1320,(R Z2222 u123 123),Z3327⟩,⟨⟨(R u71 Z739 71),Z4129,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1532,Z2376,Z3602⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3907,(R u65 Z65 65),(R u65 Z65 65)⟩,Z917,Z1760,(R u120 Z2679 120)⟩,⟨⟨(R u71 Z370 71),Z3988,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1128,Z2011,(R u120 Z2908 120)⟩,⟨⟨(R Z571 u28 28),Z4063,(R Z571 u28 28),(R Z571 u28 28)⟩,(R u124 (R u92 Z1424 92) 124),(R u124 Z2255 124),Z3388⟩,⟨⟨Z771,Z4151,Z771,Z771⟩,Z1555,Z2420,Z3656⟩⟩,⟨⟨⟨Z157,Z3935,Z157,Z157⟩,Z973,Z1831,(R u101 Z2732 101)⟩,⟨⟨Z451,Z4007,Z451,Z451⟩,Z1184,(R u121 Z2102 121),Z3158⟩,⟨⟨Z632,Z4085,Z632,Z632⟩,Z1487,(R u101 Z2307 101),Z3449⟩,⟨Z802,Z1588,Z2479,Z3722⟩⟩,⟨⟨⟨Z289,Z3952,Z289,Z289⟩,Z1023,(R u37 Z1885 37),Z2788⟩,⟨⟨Z482,Z4025,Z482,Z482⟩,Z1229,(R Z2166 u122 122),(R (R Z3237 u59 59) u61 61)⟩,⟨⟨Z689,Z4106,Z689,Z689⟩,Z1509,Z2356,Z3528⟩,⟨(R u65 Z856 65),Z1626,Z2577,Z3791⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3895,(R u65 Z31 65),(R u65 Z31 65)⟩,Z902,Z1727,(R Z2644 u123 123)⟩,⟨⟨(R u7 Z340 7),Z3974,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1103,(R u101 Z1937 101),(R u120 Z2837 120)⟩,⟨⟨Z538,Z4049,Z538,Z538⟩,(R Z1339 u122 122),Z2227,Z3335⟩,⟨⟨(R u71 Z746 71),Z4133,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1536,Z2381,Z3615⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3914,(R u65 Z71 65),(R u65 Z71 65)⟩,Z924,Z1773,(R u120 Z2685 120)⟩,⟨⟨(R u1 Z398 1),Z3992,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u7 Z1139 7),(R Z2034 u56 56),(R u121 Z2942 121)⟩,⟨⟨(R u92 Z586 92),Z4067,(R u92 Z586 92),(R u92 Z586 92)⟩,(R u124 (R u92 Z1433 92) 124),(R u124 Z2261 124),Z3415⟩,⟨⟨Z775,Z4157,Z775,Z775⟩,Z1560,Z2432,Z3665⟩⟩,⟨⟨⟨Z161,Z3940,Z161,Z161⟩,Z982,Z1842,(R u101 Z2745 101)⟩,⟨⟨Z455,Z4011,Z455,Z455⟩,Z1199,Z2117,(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨⟨(R Z646 u69 69),Z4090,(R Z646 u69 69),(R Z646 u69 69)⟩,(R Z1497 u125 125),(R u101 Z2320 101),Z3467⟩,⟨Z809,Z1592,(R Z2486 u128 128),Z3758⟩⟩,⟨⟨⟨(R u7 Z303 7),Z3958,(R u7 Z303 7),(R u7 Z303 7)⟩,Z1034,(R u101 Z1892 101),(R u120 Z2793 120)⟩,⟨⟨Z486,Z4029,Z486,Z486⟩,(R u121 Z1271 121),Z2170,(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨⟨Z701,Z4112,Z701,Z701⟩,Z1513,Z2362,Z3566⟩,⟨Z866,(R Z1631 u28 28),(R Z2588 u122 122),Z3823⟩⟩⟩,⟨⟨⟨⟨Z35,Z3899,Z35,Z35⟩,Z906,Z1749,Z2651⟩,⟨⟨(R u71 Z361 71),Z3980,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1113,(R u37 (R u7 Z1962 7) 37),Z2858⟩,⟨⟨Z545,Z4053,Z545,Z545⟩,(R (R (R Z1364 u25 25) u28 28) u59 59),Z2234,Z3341⟩,⟨⟨Z754,Z4139,Z754,Z754⟩,Z1543,Z2388,Z3619⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3922,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z940,Z1799,(R u124 (R u120 Z2690 120) 124)⟩,⟨⟨(R u65 Z422 65),Z3998,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u71 Z1165 71),(R u120 Z2053 120),(R u58 (R u57 Z2951 57) 58)⟩,⟨⟨Z599,Z4071,Z599,Z599⟩,(R u124 (R u92 Z1439 92) 124),(R u124 Z2266 124),Z3433⟩,⟨Z780,Z1565,Z2457,Z3696⟩⟩,⟨⟨⟨Z188,Z3944,Z188,Z188⟩,(R Z994 u28 28),Z1849,Z2762⟩,⟨⟨Z465,Z4017,Z465,Z465⟩,(R u120 Z1215 120),Z2144,Z3211⟩,⟨⟨Z652,Z4094,Z652,Z652⟩,Z1501,Z2332,Z3509⟩,⟨(R u1 Z817 1),Z1598,(R u121 Z2523 121),Z3762⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3962,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1054,(R u101 Z1899 101),Z2797⟩,⟨⟨Z493,Z4035,Z493,Z493⟩,(R u121 Z1279 121),(R Z2195 u59 59),Z3268⟩,⟨⟨Z705,Z4116,Z705,Z705⟩,Z1517,Z2368,Z3575⟩,⟨Z877,(R u92 Z1637 92),(R Z2593 u122 122),Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3874,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z891,(R u101 (R u65 Z1692 65) 101),(R (R Z2616 u49 49) u59 59)⟩,⟨⟨(R u71 Z330 71),Z3967,(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z1075 u69 69),(R u37 Z1907 37),Z2817⟩,⟨⟨Z503,Z4040,Z503,Z503⟩,(R (R Z1309 u25 25) u28 28),(R Z2219 u123 123),Z3321⟩,⟨⟨Z728,Z4122,Z728,Z728⟩,Z1529,Z2373,Z3591⟩⟩,⟨⟨⟨Z61,Z3904,Z61,Z61⟩,Z911,Z1755,(R u124 Z2675 124)⟩,⟨⟨(R u71 Z367 71),Z3985,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1125,(R u101 (R u71 Z1997 71) 101),(R u120 Z2897 120)⟩,⟨⟨Z557,Z4058,Z557,Z557⟩,(R u92 Z1373 92),Z2251,Z3384⟩,⟨⟨Z768,Z4146,Z768,Z768⟩,Z1550,Z2411,Z3651⟩⟩,⟨⟨⟨Z141,Z3928,Z141,Z141⟩,Z969,Z1825,(R u37 Z2703 37)⟩,⟨⟨Z440,Z4003,Z440,Z440⟩,(R u71 Z1174 71),(R u121 Z2093 121),(R u58 (R u57 Z2956 57) 58)⟩,⟨⟨Z628,Z4078,Z628,Z628⟩,(R (R Z1470 u25 25) u61 61),Z2276,Z3443⟩,⟨Z797,Z1582,Z2462,Z3716⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3949,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u92 Z1007 92),Z1869,(R u120 Z2783 120)⟩,⟨⟨Z476,Z4022,Z476,Z476⟩,(R u120 Z1224 120),Z2156,(R (R Z3233 u59 59) u61 61)⟩,⟨⟨Z678,Z4103,Z678,Z678⟩,Z1506,Z2343,Z3519⟩,⟨(R u65 Z849 65),Z1610,Z2541,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3883,(R u65 Z23 65),(R u65 Z23 65)⟩,Z897,Z1712,Z2633⟩,⟨⟨(R u7 Z335 7),Z3971,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1098,(R u101 Z1933 101),(R Z2830 u56 56)⟩,⟨⟨Z523,Z4044,Z523,Z523⟩,(R u92 Z1325 92),Z2223,Z3328⟩,⟨⟨(R u71 Z740 71),Z4130,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1533,Z2377,Z3610⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3908,(R u65 Z68 65),(R u65 Z68 65)⟩,Z919,Z1761,(R u124 Z2681 124)⟩,⟨⟨Z386,Z3989,Z386,Z386⟩,(R u7 Z1132 7),Z2022,(R (R u120 Z2909 120) u128 128)⟩,⟨⟨(R Z572 u28 28),Z4064,(R Z572 u28 28),(R Z572 u28 28)⟩,(R u124 (R u92 Z1427 92) 124),Z2256,Z3390⟩,⟨⟨Z772,Z4152,Z772,Z772⟩,Z1557,Z2424,Z3658⟩⟩,⟨⟨⟨Z158,Z3936,Z158,Z158⟩,Z974,Z1837,(R u101 Z2736 101)⟩,⟨⟨Z452,Z4008,Z452,Z452⟩,Z1187,(R u121 Z2106 121),(R Z3182 u61 61)⟩,⟨⟨Z635,Z4086,Z635,Z635⟩,Z1490,(R u101 Z2311 101),Z3452⟩,⟨Z804,Z1589,(R Z2482 u128 128),Z3724⟩⟩,⟨⟨⟨Z290,Z3953,Z290,Z290⟩,Z1025,(R u37 (R Z1888 u5 5) 37),(R u120 Z2790 120)⟩,⟨⟨Z483,Z4026,Z483,Z483⟩,(R u121 Z1265 121),(R Z2167 u122 122),Z3257⟩,⟨⟨Z690,Z4107,Z690,Z690⟩,Z1510,Z2358,Z3546⟩,⟨Z859,(R Z1627 u28 28),Z2579,Z3792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3896,(R u65 Z32 65),(R u65 Z32 65)⟩,Z903,Z1728,(R Z2645 u123 123)⟩,⟨⟨(R u7 Z341 7),Z3975,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1106,(R u101 Z1938 101),(R u120 Z2841 120)⟩,⟨⟨Z540,Z4050,Z540,Z540⟩,Z1341,Z2228,Z3337⟩,⟨⟨(R u71 Z748 71),Z4134,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1539,Z2382,Z3616⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3915,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z926,Z1787,(R u120 Z2686 120)⟩,⟨⟨(R u65 Z415 65),Z3993,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u7 Z1145 7),(R Z2035 u56 56),(R u121 Z2943 121)⟩,⟨⟨(R u92 Z588 92),Z4068,(R u92 Z588 92),(R u92 Z588 92)⟩,(R u124 (R u92 Z1435 92) 124),(R u124 Z2263 124),Z3424⟩,⟨⟨Z776,Z4160,Z776,Z776⟩,Z1562,Z2434,Z3670⟩⟩,⟨⟨⟨Z164,Z3941,Z164,Z164⟩,Z989,Z1843,(R Z2748 u125 125)⟩,⟨⟨Z456,Z4012,Z456,Z456⟩,(R Z1205 u56 56),Z2135,(R (R (R Z3207 u122 122) u125 125) u128 128)⟩,⟨⟨(R Z647 u69 69),Z4091,(R Z647 u69 69),(R Z647 u69 69)⟩,(R Z1498 u125 125),(R Z2325 u125 125),Z3469⟩,⟨Z810,Z1594,(R Z2487 u128 128),Z3759⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3959,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1038,(R u101 Z1895 101),(R u120 Z2794 120)⟩,⟨⟨Z487,Z4032,Z487,Z487⟩,(R u121 Z1274 121),(R (R Z2191 u41 41) u59 59),(R (R Z3262 u123 123) u128 128)⟩,⟨⟨Z702,Z4113,Z702,Z702⟩,Z1514,Z2365,Z3570⟩,⟨Z868,(R Z1632 u28 28),(R Z2589 u122 122),Z3824⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3900,(R u1 Z39 1),(R u1 Z39 1)⟩,Z907,Z1750,Z2657⟩,⟨⟨(R u71 Z362 71),Z3981,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1114,(R u37 (R u7 Z1971 7) 37),(R u120 Z2886 120)⟩,⟨⟨Z546,Z4054,Z546,Z546⟩,(R (R (R Z1365 u25 25) u28 28) u59 59),Z2236,Z3359⟩,⟨⟨Z758,Z4140,Z758,Z758⟩,Z1544,Z2389,Z3620⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3923,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z950,Z1813,(R u124 (R u120 Z2691 120) 124)⟩,⟨⟨(R u65 Z424 65),Z3999,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u71 Z1167 71),(R u120 Z2054 120),(R u58 (R u57 Z2952 57) 58)⟩,⟨⟨Z602,Z4072,Z602,Z602⟩,(R u124 (R u92 Z1440 92) 124),Z2267,Z3434⟩,⟨Z787,Z1566,Z2458,Z3707⟩⟩,⟨⟨⟨Z190,Z3945,Z190,Z190⟩,(R Z995 u28 28),Z1855,Z2771⟩,⟨⟨Z467,Z4018,Z467,Z467⟩,(R u120 Z1217 120),Z2145,Z3219⟩,⟨⟨Z653,Z4099,Z653,Z653⟩,Z1502,Z2333,Z3510⟩,⟨(R u1 Z823 1),Z1600,(R u121 Z2525 121),Z3763⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3963,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1058,(R u101 Z1901 101),Z2798⟩,⟨⟨Z496,Z4036,Z496,Z496⟩,(R u121 Z1280 121),(R (R Z2196 u41 41) u59 59),Z3274⟩,⟨⟨(R u7 Z707 7),Z4117,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1518,Z2369,Z3577⟩,⟨Z878,(R u92 Z1643 92),Z2594,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3875,(R u65 Z19 65),(R u65 Z19 65)⟩,Z892,(R u101 (R u65 Z1698 65) 101),(R (R Z2618 u49 49) u59 59)⟩,⟨⟨(R u71 Z332 71),Z3968,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1076,(R u37 Z1909 37),Z2821⟩,⟨⟨Z509,Z4041,Z509,Z509⟩,(R u92 Z1315 92),(R Z2220 u123 123),Z3322⟩,⟨⟨(R u71 Z733 71),Z4123,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1530,Z2374,Z3596⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3905,(R u65 Z63 65),(R u65 Z63 65)⟩,Z913,Z1756,Z2677⟩,⟨⟨(R u71 Z368 71),Z3986,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1126,(R u101 (R u71 Z1999 71) 101),(R (R u120 Z2906 120) u128 128)⟩,⟨⟨(R Z569 u28 28),Z4059,(R Z569 u28 28),(R Z569 u28 28)⟩,(R u92 Z1375 92),(R u124 Z2252 124),Z3385⟩,⟨⟨Z769,Z4147,Z769,Z769⟩,Z1553,Z2414,Z3652⟩⟩,⟨⟨⟨Z155,Z3929,Z155,Z155⟩,Z970,Z1827,(R u37 Z2716 37)⟩,⟨⟨Z441,Z4004,Z441,Z441⟩,(R u71 Z1175 71),(R u121 Z2096 121),(R u124 (R u92 Z3098 92) 124)⟩,⟨⟨Z629,Z4079,Z629,Z629⟩,(R (R Z1473 u25 25) u61 61),(R u37 Z2291 37),Z3445⟩,⟨Z798,Z1583,Z2463,Z3719⟩⟩,⟨⟨⟨Z285,Z3950,Z285,Z285⟩,(R u92 Z1010 92),(R u37 Z1874 37),Z2784⟩,⟨⟨Z479,Z4023,Z479,Z479⟩,(R u120 Z1227 120),Z2158,(R (R Z3234 u59 59) u61 61)⟩,⟨⟨Z682,Z4104,Z682,Z682⟩,Z1507,Z2345,Z3524⟩,⟨(R u65 Z851 65),Z1615,(R Z2564 u49 49),Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3885,(R u65 Z25 65),(R u65 Z25 65)⟩,Z899,Z1724,(R Z2641 u123 123)⟩,⟨⟨(R u7 Z337 7),Z3972,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1101,(R u101 Z1934 101),(R u120 Z2833 120)⟩,⟨⟨Z531,Z4045,Z531,Z531⟩,(R u92 Z1326 92),Z2224,Z3330⟩,⟨⟨(R u71 Z742 71),Z4131,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1534,Z2378,Z3613⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3909,(R u65 Z69 65),(R u65 Z69 65)⟩,Z921,Z1763,(R u124 Z2682 124)⟩,⟨⟨(R u1 Z389 1),Z3990,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u7 Z1135 7),Z2026,(R (R u120 Z2910 120) u128 128)⟩,⟨⟨(R u92 Z575 92),Z4065,(R u92 Z575 92),(R u92 Z575 92)⟩,(R u124 (R u92 Z1429 92) 124),(R u124 Z2257 124),Z3395⟩,⟨⟨Z773,Z4153,Z773,Z773⟩,Z1558,Z2427,Z3660⟩⟩,⟨⟨⟨Z159,Z3938,Z159,Z159⟩,Z976,Z1839,(R u101 Z2738 101)⟩,⟨⟨Z453,Z4009,Z453,Z453⟩,Z1193,(R u121 Z2109 121),Z3204⟩,⟨⟨Z638,Z4087,Z638,Z638⟩,(R Z1495 u125 125),(R u101 Z2313 101),Z3454⟩,⟨Z805,Z1590,(R Z2484 u128 128),Z3753⟩⟩,⟨⟨⟨Z293,Z3954,Z293,Z293⟩,Z1028,(R u101 Z1890 101),(R u120 Z2791 120)⟩,⟨⟨Z484,Z4027,Z484,Z484⟩,(R u121 Z1268 121),(R Z2168 u122 122),(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨⟨Z699,Z4108,Z699,Z699⟩,Z1511,Z2359,Z3550⟩,⟨Z864,(R Z1628 u28 28),Z2583,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3897,(R u65 Z33 65),(R u65 Z33 65)⟩,Z904,Z1735,Z2647⟩,⟨⟨(R u7 Z344 7),Z3978,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1107,(R u101 Z1939 101),Z2843⟩,⟨⟨Z541,Z4051,Z541,Z541⟩,Z1358,Z2230,Z3338⟩,⟨⟨(R u71 Z749 71),Z4135,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1541,Z2383,Z3617⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3916,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z932,Z1788,(R u124 Z2687 124)⟩,⟨⟨(R u65 Z418 65),Z3994,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u7 Z1148 7),(R u120 Z2049 120),(R u121 Z2944 121)⟩,⟨⟨(R u92 Z589 92),Z4069,(R u92 Z589 92),(R u92 Z589 92)⟩,(R u124 (R u92 Z1436 92) 124),Z2264,Z3427⟩,⟨⟨Z777,Z4161,Z777,Z777⟩,Z1563,Z2435,Z3689⟩⟩,⟨⟨⟨Z185,Z3942,Z185,Z185⟩,(R Z991 u28 28),Z1844,Z2753⟩,⟨⟨Z458,Z4015,Z458,Z458⟩,Z1209,(R u58 Z2136 58),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R Z649 u69 69),Z4092,(R Z649 u69 69),(R Z649 u69 69)⟩,(R Z1499 u125 125),Z2329,Z3506⟩,⟨Z811,Z1595,(R u121 Z2516 121),Z3760⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3960,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R Z1046 u5 5),(R u101 Z1896 101),(R u120 Z2795 120)⟩,⟨⟨Z488,Z4033,Z488,Z488⟩,(R u121 Z1276 121),(R (R Z2193 u41 41) u59 59),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z703,Z4114,Z703,Z703⟩,Z1515,Z2366,Z3572⟩,⟨Z875,(R u92 Z1633 92),(R Z2591 u122 122),Z3825⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3901,(R u1 Z42 1),(R u1 Z42 1)⟩,Z908,Z1752,Z2663⟩,⟨⟨(R u71 Z364 71),Z3982,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1118,(R u37 (R u7 Z1973 7) 37),(R u120 Z2888 120)⟩,⟨⟨Z547,Z4055,Z547,Z547⟩,(R (R Z1366 u28 28) u59 59),Z2238,Z3372⟩,⟨⟨Z759,Z4141,Z759,Z759⟩,Z1545,Z2392,Z3632⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3924,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z958,Z1814,(R u120 Z2692 120)⟩,⟨⟨(R u65 Z427 65),Z4000,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u71 Z1169 71),(R u120 Z2056 120),(R u58 (R u57 Z2953 57) 58)⟩,⟨⟨Z605,Z4073,Z605,Z605⟩,(R u92 Z1441 92),(R u124 Z2268 124),Z3436⟩,⟨Z788,Z1569,Z2459,Z3708⟩⟩,⟨⟨⟨Z247,Z3946,Z247,Z247⟩,(R Z996 u28 28),Z1865,Z2773⟩,⟨⟨Z470,Z4019,Z470,Z470⟩,Z1220,Z2147,Z3221⟩,⟨⟨Z657,Z4100,Z657,Z657⟩,Z1503,Z2340,Z3512⟩,⟨(R u65 Z840 65),Z1604,(R u121 Z2529 121),Z3764⟩⟩,⟨⟨⟨(R u71 Z322 71),Z3964,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1060,(R u101 (R Z1904 u69 69) 101),Z2799⟩,⟨⟨Z497,Z4037,Z497,Z497⟩,Z1282,Z2197,Z3280⟩,⟨⟨(R u7 Z716 7),Z4118,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1519,Z2370,Z3578⟩,⟨Z879,(R Z1656 u128 128),Z2601,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3880,(R u65 Z21 65),(R u65 Z21 65)⟩,Z894,(R u101 (R u65 Z1703 65) 101),(R Z2619 u59 59)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3969,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1077,(R u37 Z1912 37),Z2824⟩,⟨⟨Z512,Z4042,Z512,Z512⟩,(R u92 Z1317 92),(R Z2221 u123 123),Z3323⟩,⟨⟨(R u71 Z736 71),Z4128,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1531,Z2375,Z3599⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3906,(R u65 Z64 65),(R u65 Z64 65)⟩,Z914,Z1758,(R u124 (R u120 Z2678 120) 124)⟩,⟨⟨(R u71 Z369 71),Z3987,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1127,(R u101 (R u71 Z2000 71) 101),(R (R u120 Z2907 120) u128 128)⟩,⟨⟨(R Z570 u28 28),Z4060,(R Z570 u28 28),(R Z570 u28 28)⟩,(R Z1393 u123 123),Z2254,Z3386⟩,⟨⟨Z770,Z4148,Z770,Z770⟩,Z1554,Z2418,Z3654⟩⟩,⟨⟨⟨Z156,Z3930,Z156,Z156⟩,Z971,Z1830,(R u101 Z2729 101)⟩,⟨⟨Z444,Z4005,Z444,Z444⟩,Z1182,(R u121 Z2100 121),(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128)⟩,⟨⟨Z631,Z4080,Z631,Z631⟩,Z1476,(R u101 Z2304 101),Z3446⟩,⟨Z799,Z1586,Z2472,Z3721⟩⟩,⟨⟨⟨Z287,Z3951,Z287,Z287⟩,Z1019,(R u37 Z1883 37),Z2786⟩,⟨⟨Z481,Z4024,Z481,Z481⟩,(R u120 Z1228 120),(R Z2164 u122 122),(R Z3236 u59 59)⟩,⟨⟨Z688,Z4105,Z688,Z688⟩,Z1508,Z2348,Z3527⟩,⟨(R u65 Z853 65),Z1616,Z2573,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3886,(R u65 Z26 65),(R u65 Z26 65)⟩,Z901,Z1726,(R Z2642 u123 123)⟩,⟨⟨(R u7 Z339 7),Z3973,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1102,(R u101 Z1936 101),(R u120 Z2834 120)⟩,⟨⟨Z535,Z4048,Z535,Z535⟩,(R u92 Z1328 92),Z2225,Z3333⟩,⟨⟨(R u71 Z745 71),Z4132,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1535,Z2379,Z3614⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3910,(R u65 Z70 65),(R u65 Z70 65)⟩,Z922,Z1765,(R u124 (R u120 Z2684 120) 124)⟩,⟨⟨(R u1 Z392 1),Z3991,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u7 Z1137 7),Z2029,(R (R u120 Z2911 120) u128 128)⟩,⟨⟨(R u92 Z578 92),Z4066,(R u92 Z578 92),(R u92 Z578 92)⟩,(R u124 (R u92 Z1430 92) 124),(R u124 Z2259 124),Z3397⟩,⟨⟨Z774,Z4156,Z774,Z774⟩,Z1559,Z2430,Z3663⟩⟩,⟨⟨⟨Z160,Z3939,Z160,Z160⟩,Z977,Z1840,(R u101 Z2742 101)⟩,⟨⟨Z454,Z4010,Z454,Z454⟩,Z1194,Z2112,(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨⟨Z644,Z4088,Z644,Z644⟩,(R Z1496 u125 125),(R u101 Z2317 101),Z3458⟩,⟨Z807,Z1591,(R Z2485 u128 128),Z3756⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3955,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1032,(R u101 Z1891 101),(R u120 Z2792 120)⟩,⟨⟨Z485,Z4028,Z485,Z485⟩,(R u121 Z1270 121),(R Z2169 u122 122),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨Z700,Z4109,Z700,Z700⟩,Z1512,Z2361,Z3564⟩,⟨Z865,(R Z1629 u28 28),Z2586,Z3820⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3898,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z905,Z1737,Z2650⟩,⟨⟨Z360,Z3979,Z360,Z360⟩,Z1109,Z1957,Z2850⟩,⟨⟨Z544,Z4052,Z544,Z544⟩,(R (R (R Z1363 u25 25) u28 28) u59 59),Z2232,Z3339⟩,⟨⟨(R u71 Z751 71),Z4138,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1542,Z2385,Z3618⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3920,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z935,Z1791,(R u124 Z2688 124)⟩,⟨⟨(R u65 Z421 65),Z3997,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u71 Z1163 71),(R u120 Z2051 120),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z594,Z4070,Z594,Z594⟩,(R u124 (R u92 Z1438 92) 124),(R u124 Z2265 124),Z3432⟩,⟨⟨Z778,Z4167,Z778,Z778⟩,Z1564,Z2443,Z3690⟩⟩,⟨⟨⟨Z186,Z3943,Z186,Z186⟩,(R Z992 u28 28),Z1845,Z2760⟩,⟨⟨Z459,Z4016,Z459,Z459⟩,(R u120 Z1212 120),(R Z2139 u41 41),(R (R Z3210 u122 122) u128 128)⟩,⟨⟨(R Z651 u69 69),Z4093,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1500,Z2330,Z3508⟩,⟨(R u1 Z814 1),Z1597,(R u121 Z2519 121),Z3761⟩⟩,⟨⟨⟨(R u71 Z319 71),Z3961,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1051,(R u101 Z1898 101),Z2796⟩,⟨⟨Z490,Z4034,Z490,Z490⟩,(R u121 Z1277 121),(R (R Z2194 u41 41) u59 59),Z3267⟩,⟨⟨Z704,Z4115,Z704,Z704⟩,Z1516,Z2367,Z3574⟩,⟨Z876,Z1634,(R Z2592 u122 122),Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3902,(R u1 Z43 1),(R u1 Z43 1)⟩,Z909,Z1753,(R (R Z2668 u56 56) u60 60)⟩,⟨⟨(R u71 Z365 71),Z3983,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1121,(R u37 (R u7 Z1974 7) 37),(R u120 Z2891 120)⟩,⟨⟨Z548,Z4056,Z548,Z548⟩,(R u92 Z1370 92),Z2241,Z3373⟩,⟨⟨Z761,Z4142,Z761,Z761⟩,Z1546,Z2408,Z3635⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3926,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z964,Z1817,(R u124 Z2693 124)⟩,⟨⟨(R u65 Z431 65),Z4001,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u71 Z1171 71),(R u120 Z2057 120),(R u58 (R u57 Z2954 57) 58)⟩,⟨⟨Z609,Z4074,Z609,Z609⟩,Z1447,(R u124 Z2269 124),Z3437⟩,⟨Z791,Z1579,Z2460,Z3710⟩⟩,⟨⟨⟨Z261,Z3947,Z261,Z261⟩,(R u92 Z998 92),Z1867,(R u120 Z2780 120)⟩,⟨⟨Z472,Z4020,Z472,Z472⟩,(R u120 Z1221 120),Z2150,Z3231⟩,⟨⟨Z659,Z4101,Z659,Z659⟩,Z1504,Z2341,Z3514⟩,⟨(R u65 Z843 65),Z1606,(R u121 Z2532 121),Z3776⟩⟩,⟨⟨⟨(R u71 Z327 71),Z3965,(R u71 Z327 71),(R u71 Z327 71)⟩,(R Z1072 u69 69),Z1905,Z2804⟩,⟨⟨Z499,Z4038,Z499,Z499⟩,Z1288,Z2201,Z3317⟩,⟨⟨(R u7 Z719 7),Z4120,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1525,Z2371,Z3579⟩,⟨Z880,(R u37 (R u1 Z1666 1) 37),Z2613,Z3868⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1724058 ok1724058)
