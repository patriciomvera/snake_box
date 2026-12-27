import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s2051553 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 131952670539816) (lf 155653) (lf 155653)) (lf 2885984291) (lf 69823216705567) (lf 62129454243913)) (node (lf 1302673) (lf 8560118009301034123400) (lf 13423386756) (lf 62129856946225)) (node (lf 100615985488019) (lf 35737416622125) (lf 132506252353737) (lf 141303352131776)) (node (lf 8117288054694580748428) (lf 31339772715033) (lf 123160135155868) (lf 3211591))) (node (node (node (lf 9463472261) (lf 123157516910646) (lf 9463472261) (lf 9463472261)) (lf 1315075283132653572) (lf 105015911309471) (lf 1925227)) (node (lf 10805715085) (lf 1053944579064422562) (lf 57729259970569) (lf 9445818464107210014896)) (node (lf 252219172996677640) (lf 106114751783085) (lf 1761367) (lf 3178765)) (node (lf 3468267126628559306774) (lf 106115288604825) (lf 140202833862875) (lf 3277151))) (node (node (node (lf 40134926016521) (lf 131954281152576) (lf 40134926016521) (lf 40134926016521)) (lf 10847144907794660253730) (lf 35738356162593) (lf 7584194637)) (node (lf 84672462880915) (lf 103915460059301) (lf 1794253) (lf 8523833451)) (node (lf 7969822190145161576584) (lf 8855234388183685070992) (lf 123709622395033) (lf 3326235)) (node (lf 53330676293663) (lf 4362575931) (lf 141302345490653) (lf 3219847))) (node (node (node (lf 1155085) (lf 1966192) (lf 1155085) (lf 1155085)) (lf 26940786663433) (lf 141300197728433) (lf 69826438324271)) (node (lf 1237015) (lf 4228243495) (lf 15906480325) (lf 69827176546366)) (node (lf 120409073868947) (lf 34638307581975) (lf 6510321755) (lf 3326251)) (node (lf 106113677910169) (lf 106115557073053) (lf 7181459491) (lf 109961632350236)))) (node (node (node (node (lf 1204357) (lf 105564659515436) (lf 1204357) (lf 1204357)) (lf 3422871587) (lf 96114251527134608588390430) (lf 57731273269289)) (node (lf 1187857) (lf 32438613270563) (lf 179226167279687) (lf 508967238281003056)) (node (lf 963857191877664914) (lf 35737416605737) (lf 712787) (lf 3219847)) (node (lf 8117414157133615890572) (lf 4362543145) (lf 53332690034775) (lf 3162443))) (node (node (node (lf 10000375941) (lf 139650191573046) (lf 10000375941) (lf 10000375941)) (lf 11611218085) (lf 140200551833775) (lf 7449960547)) (node (lf 11879456905) (lf 59927477723179) (lf 128107132035271) (lf 9445818463007429755056)) (node (lf 119307817394327) (lf 132504104607919) (lf 51682885648406) (lf 3244303)) (node (lf 10671579287) (lf 33539064487979) (lf 1008928926708973726) (lf 3309923))) (node (node (node (lf 84122371432581) (lf 1638472) (lf 84122371432581) (lf 84122371432581)) (lf 100616656707747) (lf 292768064666468384) (lf 132507057873069)) (node (lf 15944596496389) (lf 6936768500368374268044) (lf 1679437) (lf 8255135803)) (node (lf 32437539397651) (lf 3691405347) (lf 1794139) (lf 3326241)) (node (lf 35736342732817) (lf 4362575917) (lf 141302345474265) (lf 100065759117336))) (node (node (node (lf 95118293082253) (lf 139654083887216) (lf 95118293082253) (lf 95118293082253)) (lf 3837138962656239321096) (lf 141300197695649) (lf 13503584177088541540398)) (node (lf 30238650343447) (lf 11879702699) (lf 1712209) (lf 140754603065566)) (node (lf 1286173) (lf 279253966913847318) (lf 6241869853) (lf 3195187)) (node (lf 106113677893785) (lf 35738356244527) (lf 61029808365639) (lf 126454307012636)))) (node (node (node (node (lf 1409359877) (lf 1409068) (lf 1409359877) (lf 1409359877)) (lf 11208532131) (lf 106115691405471) (lf 7047028777)) (node (lf 2214731785) (lf 10994736881380318609451) (lf 14362935495) (lf 141303419363565)) (node (lf 13745439023113) (lf 62126769446957) (lf 5839151123) (lf 3285391)) (node (lf 4228128799) (lf 12416639145) (lf 69825498701855) (lf 3293515))) (node (node (node (lf 13221798021) (lf 1523770) (lf 13221798021) (lf 13221798021)) (lf 774711505958748292) (lf 9371810785588751483038) (lf 4501501009324950700074)) (node (lf 1204243) (lf 59927477723173) (lf 8560262142083443769540) (lf 811091)) (node (lf 119307280490633) (lf 106114751766673) (lf 999917878962077846) (lf 3195157)) (node (lf 14966579351) (lf 4501275802401721630746) (lf 53332690051153) (lf 3309933))) (node (node (node (lf 110511187370117) (lf 123159664394326) (lf 110511187370117) (lf 110511187370117)) (lf 100617059360931) (lf 106115691421873) (lf 1957999)) (node (lf 86321931657363) (lf 8707709976289488437388) (lf 6241755205) (lf 8188166204)) (node (lf 10404368998033204142098) (lf 11289668611578869858322) (lf 6376087579) (lf 3162407)) (node (lf 53330676293657) (lf 12953559227) (lf 9445746397716005191888) (lf 1245208))) (node (node (lf 112710479093893) (lf 97318121824421) (lf 9445602264933595480224) (lf 140203907735783)) (node (lf 10256632915856673923090) (lf 11745452199) (lf 62128917192777) (lf 140203706269886)) (node (lf 3394345040695296950284) (lf 104465954168998) (lf 6510321741) (lf 3211583)) (node (lf 123708011454621) (lf 35738356211743) (lf 468430992672604198) (lf 100066832859176)))) (node (node (node (node (lf 2483134469) (lf 102266795671606) (lf 2483134469) (lf 2483134469)) (lf 1351717) (lf 140200686117047) (lf 132506789159081)) (node (lf 5436088337) (lf 102816082649251) (lf 44535120453701) (lf 132507057856689)) (node (lf 144128933447761928) (lf 62126769446929) (lf 6174687300) (lf 3178761)) (node (lf 6375596059) (lf 101717107875993) (lf 12913153249393756520478) (lf 3244369))) (node (node (node (lf 22541666164741) (lf 117660629778496) (lf 22541666164741) (lf 22541666164741)) (lf 30239724216359) (lf 35738356260921) (lf 130857723322538)) (node (lf 3025491222364862709779) (lf 3984712917445207425036) (lf 8560262142083443753096) (lf 1040507)) (node (lf 6789122479188201341064) (lf 132504104607913) (lf 122060220711062) (lf 3326231)) (node (lf 18144022470681) (lf 104466222637210) (lf 53332622835744) (lf 3309935))) (node (node (node (lf 110512261243017) (lf 1835104) (lf 110512261243017) (lf 110512261243017)) (lf 1035923583082487970) (lf 141300197744825) (lf 69826572574823)) (node (lf 10537345173) (lf 4228259887) (lf 14027432133) (lf 2089087)) (node (lf 102814874558611) (lf 1499191) (lf 14832853147) (lf 3309863)) (node (lf 87046201075363972919820304) (lf 12685107357) (lf 9445746397715736690848) (lf 94568469331996))) (node (node (lf 253969) (lf 128104447402121) (lf 4899512325) (lf 1080995317913796782)) (node (lf 118207768879251) (lf 16040452263) (lf 12396716465226405969936) (lf 141303419248833)) (node (lf 121506572230805) (lf 104465886920854) (lf 6241755165) (lf 3195205)) (node (lf 123708011454609) (lf 34638576148527) (lf 127558852591782) (lf 117659019165736))))) (node (node (node (node (node (lf 286725) (lf 139649252048936) (lf 286725) (lf 286725)) (lf 3422855203) (lf 69823216672815) (lf 62129454243881)) (node (lf 1433745) (lf 8560118009301034107016) (lf 13691822212) (lf 62129856716849)) (node (lf 118209782145171) (lf 35737416622121) (lf 132505178546321) (lf 3162371)) (node (lf 8117414157133615939732) (lf 3825655849) (lf 121510666272924) (lf 3227975))) (node (node (node (lf 10000343173) (lf 1490998) (lf 10000343173) (lf 10000343173)) (lf 95119098552483) (lf 140200551866551) (lf 7449976939)) (node (lf 11879456909) (lf 1417261) (lf 57729796874249) (lf 8892402629997261095088)) (node (lf 84122774184073) (lf 132503030849709) (lf 47834326425623) (lf 3326221)) (node (lf 10805829787) (lf 864792845495894168) (lf 140202833862871) (lf 3318163))) (node (node (node (lf 40134926082057) (lf 139650862661696) (lf 40134926082057) (lf 40134926082057)) (lf 10847144912193109426215) (lf 35738221944865) (lf 7584194605)) (node (lf 1220629) (lf 130303739125925) (lf 1925325) (lf 8523833435)) (node (lf 7969822190145161560200) (lf 8855301943827497287824) (lf 123159866687688) (lf 3178785)) (node (lf 18143888220177) (lf 4094124077) (lf 123710025212065) (lf 85772107743256))) (node (node (node (lf 9887797112474236461060) (lf 2080894) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 26940786647049) (lf 141300197728417) (lf 69826438291503)) (node (lf 17044108140563) (lf 7449468967) (lf 15906611405) (lf 69827176415294)) (node (lf 981871590655615122) (lf 279253966913945638) (lf 53332555816989) (lf 3178801)) (node (lf 123705863954585) (lf 12684992669) (lf 1594332549051342882) (lf 117658213859356)))) (node (node (node (node (lf 1335429) (lf 109962706092076) (lf 1335429) (lf 1335429)) (lf 6644097059) (lf 96114251522628260181950494) (lf 7584161865)) (node (lf 1140957193) (lf 32438747488291) (lf 179227241021511) (lf 508967238012370992)) (node (lf 963870386419851410) (lf 26941055115281) (lf 745555) (lf 3227907)) (node (lf 1302559) (lf 4362543129) (lf 69825498701915) (lf 3195211))) (node (node (node (lf 11074117765) (lf 105565599039546) (lf 11074117765) (lf 11074117765)) (lf 95119098552453) (lf 140200551833759) (lf 8255299691)) (node (lf 11879587985) (lf 33538393350181) (lf 128107668906183) (lf 1007715)) (node (lf 119307280507017) (lf 106114751766697) (lf 47834259308566) (lf 3260687)) (node (lf 12819095707) (lf 4501284810151336230954) (lf 1144037465621479582) (lf 3342691))) (node (node (node (lf 92918464454789) (lf 126457259802696) (lf 92918464454789) (lf 92918464454789)) (lf 127004935774371) (lf 292768064398032928) (lf 132507057627309)) (node (lf 1946361877) (lf 8707709976289488486564) (lf 5436448837) (lf 8255283293)) (node (lf 50031738724379) (lf 3691405331) (lf 6376104027) (lf 3178789)) (node (lf 53330676293661) (lf 4362575901) (lf 123709890961569) (lf 102264782405656))) (node (node (lf 112710479126669) (lf 3837174991453258285064) (lf 7121298999747529801888) (lf 13503584176538450182190)) (node (lf 47832447000599) (lf 11879702695) (lf 53331750395977) (lf 140754603065534)) (node (lf 51129505521691) (lf 105015777091751) (lf 6510321741) (lf 3309875)) (node (lf 123705863938201) (lf 35738356244511) (lf 61029808136231) (lf 131951865233436)))) (node (node (node (node (lf 2483101701) (lf 126455380754476) (lf 2483101701) (lf 2483101701)) (lf 11476967587) (lf 140200686117051) (lf 132506789404873)) (node (lf 3288473609) (lf 102816082665643) (lf 15436677319) (lf 132507192107217)) (node (lf 18143619768329) (lf 35737416572945) (lf 6241804357) (lf 3293443)) (node (lf 6375612447) (lf 12416639129) (lf 69825364451415) (lf 3342667))) (node (node (node (lf 7231862348606289805445) (lf 126456320278586) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1368103) (lf 9371810785588483047582) (lf 16040960235)) (node (lf 1543675923) (lf 59926403915789) (lf 8560226109437932765320) (lf 811059)) (node (lf 119309428007061) (lf 132504104607917) (lf 122060287959190) (lf 3211543)) (node (lf 14966841503) (lf 4501284809600976371738) (lf 53332690051105) (lf 3211631))) (node (node (node (lf 92919001391241) (lf 1753174) (lf 92919001391241) (lf 92919001391241)) (lf 127005875298467) (lf 141300197744829) (lf 62129856929895)) (node (lf 10268876947) (lf 1433647) (lf 7315497029) (lf 8188035132)) (node (lf 10404369013426501148690) (lf 1515685) (lf 6107586587) (lf 3211559)) (node (lf 53330676293649) (lf 106115557187757) (lf 8302034753247350751392) (lf 131951596797976))) (node (node (lf 112711552835717) (lf 92919941079177) (lf 9445602264933327044768) (lf 132507192058031)) (node (lf 10256777031044749778962) (lf 12819226795) (lf 53331750363153) (lf 141304358904033)) (node (lf 88521223397525) (lf 104465954168982) (lf 6510321693) (lf 3277119)) (node (lf 106113677861009) (lf 69823350956087) (lf 495453140528185382) (lf 102265856147496)))) (node (node (node (node (lf 2483200005) (lf 105565330604086) (lf 2483200005) (lf 2483200005)) (lf 24741763391523) (lf 140200686117039) (lf 131957033582792)) (node (lf 5436219409) (lf 129205167055019) (lf 40136939708425) (lf 132507057660081)) (node (lf 252219172996694036) (lf 91882494582086001678942224) (lf 6174687252) (lf 3211529)) (node (lf 4228112407) (lf 12953526441) (lf 12913288357932669026334) (lf 3342673))) (node (node (node (lf 40133852209157) (lf 123158187999296) (lf 40133852209157) (lf 40133852209157)) (lf 56628540153895) (lf 35738356260913) (lf 1941613)) (node (lf 10134659219) (lf 3984766962290204688396) (lf 745549) (lf 1007723)) (node (lf 7969714099905612644488) (lf 132503030800529) (lf 123709622509769) (lf 3195163)) (node (lf 35736342749213) (lf 855787295844155546) (lf 53332488618016) (lf 3342703))) (node (node (node (lf 900803498022609028) (lf 126458870415456) (lf 900803498022609028) (lf 900803498022609028)) (lf 1035927981531660455) (lf 141300197744817) (lf 62129856897071)) (node (lf 10268876933) (lf 7449485359) (lf 14832771277) (lf 69827243663423)) (node (lf 120409073885339) (lf 34638441930775) (lf 14967070875) (lf 3326247)) (node (lf 88521357631641) (lf 103916399599773) (lf 9445746396616225063072) (lf 100066027552796))) (node (node (lf 385041) (lf 6789194545579406164104) (lf 1459208065542299652) (lf 1144045712696983726)) (node (lf 100615985504407) (lf 16040583343) (lf 132506252353741) (lf 141304291786976)) (node (lf 121508719730843) (lf 1515577) (lf 123709890977949) (lf 3227973)) (node (lf 8265006124671624741008) (lf 34638576148511) (lf 130857387475110) (lf 123156577386536))))) (node (node (node (node (node (lf 286739) (lf 100067101294636) (lf 286739) (lf 286739)) (lf 6644080675) (lf 69823216672799) (lf 7047274569)) (node (lf 1433759) (lf 1400875) (lf 1630279) (lf 62129722499121)) (node (lf 118209782210711) (lf 62125695688745) (lf 132506252353681) (lf 3187075)) (node (lf 8117414157133615939724) (lf 3825655833) (lf 123160135041180) (lf 3260743))) (node (node (node (lf 11074084997) (lf 126456051843126) (lf 11074084997) (lf 11074084997)) (lf 11342749859) (lf 140200551866543) (lf 7315742819)) (node (lf 14026940557) (lf 59926672416811) (lf 468418346611163144) (lf 9445818464107209818288)) (node (lf 119307280507029) (lf 106114751783081) (lf 52232641372183) (lf 3162383)) (node (lf 10805829783) (lf 1531963) (lf 123710025162911) (lf 3342687))) (node (node (node (lf 9740205143287027277828) (lf 117661166649416) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 10847144912193109418018) (lf 292768064666533936) (lf 7315497005)) (node (lf 15944596496403) (lf 97318390243469) (lf 1925339) (lf 8523833403)) (node (lf 1269787) (lf 8855301943827363070096) (lf 119311374549144) (lf 3211553)) (node (lf 35736342732825) (lf 4094124061) (lf 123710025113761) (lf 92369177608216))) (node (node (node (lf 86321394720901) (lf 131956831289446) (lf 86321394720901) (lf 86321394720901)) (lf 2066251531580122365960) (lf 106115288670369) (lf 13503521126143666995246)) (node (lf 30238247673875) (lf 7449600047) (lf 14832738445) (lf 69826371108926)) (node (lf 981886983952629915) (lf 279253966913945622) (lf 761947) (lf 3211569)) (node (lf 123708011454623) (lf 1564735) (lf 1892455) (lf 123155772080156)))) (node (node (node (node (lf 1335443) (lf 117659287601196) (lf 1335443) (lf 1335443)) (lf 6644129827) (lf 106115691405495) (lf 7584161833)) (node (lf 2214731789) (lf 58827831861283) (lf 179227241136199) (lf 508966138500743216)) (node (lf 1253401) (lf 62125695672361) (lf 679955) (lf 3252619)) (node (lf 2214846491) (lf 3825541145) (lf 69825498701911) (lf 3244363))) (node (node (node (lf 11074183301) (lf 117660227125306) (lf 11074183301) (lf 11074183301)) (lf 11342749829) (lf 9371810785588751548590) (lf 7449960491)) (node (lf 14027202705) (lf 59926672416805) (lf 128106595147913) (lf 1007699)) (node (lf 119309428007063) (lf 97318390276241) (lf 51682885550102) (lf 3293455)) (node (lf 14966579355) (lf 4501284810151336230938) (lf 1144036915530088606) (lf 3195245))) (node (node (node (lf 110510650499205) (lf 131954818023496) (lf 110510650499205) (lf 110510650499205)) (lf 100617059377319) (lf 292766964886405152) (lf 131957302051020)) (node (lf 1677893637) (lf 8707709976289488486540) (lf 6241787981) (lf 7315628093)) (node (lf 50031738740763) (lf 3959840803) (lf 6241869907) (lf 3309861)) (node (lf 35736342700049) (lf 4094009373) (lf 141302345474257) (lf 105563317338136))) (node (node (lf 112711552868493) (lf 3837174995301750325256) (lf 9445602264933595545776) (lf 132507192090855)) (node (lf 47832446984211) (lf 12819243183) (lf 62128917192781) (lf 140754602934462)) (node (lf 33537319477269) (lf 105015642742935) (lf 794717) (lf 3195197)) (node (lf 106113677893777) (lf 69823350956091) (lf 495453140528414790) (lf 139648446742556)))) (node (node (node (node (lf 4630585349) (lf 131952938975276) (lf 4630585349) (lf 4630585349)) (lf 11476983971) (lf 106115691372719) (lf 132506789404841)) (node (lf 5435957257) (lf 102815948431523) (lf 15436792007) (lf 132507192107185)) (node (lf 18143619751945) (lf 62126769446953) (lf 6241804309) (lf 3326211)) (node (lf 2080595991) (lf 106115288719529) (lf 69825364451359) (lf 3178833))) (node (node (node (lf 1122313) (lf 139650460008506) (lf 1122313) (lf 1122313)) (lf 25841275035683) (lf 9371806279240076607646) (lf 15906726059)) (node (lf 5570207763) (lf 2213825486369090469900) (lf 8560262138234951729288) (lf 679987)) (node (lf 119309428072601) (lf 132503030833297) (lf 118761685827734) (lf 3227927)) (node (lf 8191210140627843104918) (lf 105015911211163) (lf 53332622934096) (lf 3244399))) (node (node (node (lf 110511187435657) (lf 131955757547606) (lf 110511187435657) (lf 110511187435657)) (lf 127005875364007) (lf 106115691389105) (lf 69826572574827)) (node (lf 10537312403) (lf 3288719403) (lf 7315628109) (lf 67077457805372)) (node (lf 87421711769747) (lf 1515669) (lf 4501428942933745877018) (lf 3227943)) (node (lf 87045020344130017658339344) (lf 106115557187741) (lf 9445746397716005191840) (lf 139648178307096))) (node (node (lf 112711552966797) (lf 97318121824393) (lf 9445602263833815416992) (lf 140203907735727)) (node (lf 10256777044239291965458) (lf 16040452267) (lf 62128917192721) (lf 141304358904001)) (node (lf 88521223397517) (lf 101167352037526) (lf 761933) (lf 3350935)) (node (lf 123705863905425) (lf 69823350956079) (lf 130857454854342) (lf 105564391079976)))) (node (node (node (node (lf 4630683653) (lf 109963377180726) (lf 4630683653) (lf 4630683653)) (lf 24741763391493) (lf 140200686117023) (lf 128108541313192)) (node (lf 2951695242168969035784) (lf 129205167022243) (lf 44535120453641) (lf 141303419314385)) (node (lf 252215324504653832) (lf 91882494649641645491191824) (lf 5503483924) (lf 3227913)) (node (lf 6375596055) (lf 12953526425) (lf 12913288357382577635358) (lf 3162463))) (node (node (node (lf 40134925950981) (lf 1572928) (lf 40134925950981) (lf 40134925950981)) (lf 56628540137507) (lf 35738356260897) (lf 7584194667)) (node (lf 10403094675) (lf 3984766960640735870988) (lf 876635) (lf 1007707)) (node (lf 7969822190145161576596) (lf 132504104607889) (lf 123709622509721) (lf 3244315)) (node (lf 35736342749209) (lf 103366643761306) (lf 123710025212121) (lf 3252619))) (node (node (node (lf 900812294115631236) (lf 139653010145376) (lf 900812294115631236) (lf 900812294115631236)) (lf 1384489) (lf 141300197744801) (lf 69826572574767)) (node (lf 10537312389) (lf 4228243499) (lf 15906513101) (lf 69826438225983)) (node (lf 102815008776339) (lf 34638307680279) (lf 1810525) (lf 3244331)) (node (lf 106113677910173) (lf 12953559213) (lf 7181492323) (lf 102265050841116))) (node (node (lf 385055) (lf 8560118009301034123428) (lf 112713432342661) (lf 1974385)) (node (lf 118208171548823) (lf 1450033) (lf 123709085556881) (lf 141304291786944)) (node (lf 88521223348365) (lf 35737953558569) (lf 123709890863261) (lf 3293509)) (node (lf 1335331) (lf 69823216705591) (lf 1908841) (lf 1376296))))) (node (node (node (node (node (lf 141839281831940) (lf 102266124582956) (lf 141839281831940) (lf 141839281831940)) (lf 2886000675) (lf 96114251527134608856825886) (lf 7047274537)) (node (lf 11678236816) (lf 32438747504683) (lf 56630687899719) (lf 508967238281003088)) (node (lf 819742003801809042) (lf 62126769446959) (lf 1008921229187940496) (lf 3195139)) (node (lf 8117414155484147122316) (lf 35737953443865) (lf 1826911) (lf 3342663))) (node (node (node (lf 13221568645) (lf 131953610063926) (lf 13221568645) (lf 13221568645)) (lf 11611185315) (lf 140200551866527) (lf 7315742763)) (node (lf 10805715081) (lf 59926403964965) (lf 468418346611146760) (lf 9445818464106941382832)) (node (lf 88520954929289) (lf 132503030849705) (lf 51682885648454) (lf 3211535)) (node (lf 12819112095) (lf 34638710399003) (lf 140202833862815) (lf 3228003))) (node (node (node (lf 9740205152083120300036) (lf 123158724870216) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 96218610196643) (lf 292768064666533920) (lf 13429734148749316948012)) (node (lf 1677893651) (lf 130303739076749) (lf 15705260236) (lf 8255266875)) (node (lf 32437673631771) (lf 3959873587) (lf 123159866572952) (lf 3277089)) (node (lf 53328528777241) (lf 35738221912093) (lf 123709890961617) (lf 94568200896536))) (node (node (node (lf 95117487743109) (lf 139653412798566) (lf 95117487743109) (lf 95117487743109)) (lf 3837174995301750325284) (lf 141300197695665) (lf 13503584177088541573166)) (node (lf 47830433718291) (lf 4058562945784431853606) (lf 8707854109071898083468) (lf 140203773386943)) (node (lf 981886983952621714) (lf 252231819058266134) (lf 6241869853) (lf 3309873)) (node (lf 88521223381137) (lf 35738356244535) (lf 61029942616135) (lf 1277980)))) (node (node (node (node (lf 10872832132) (lf 123156845821996) (lf 10872832132) (lf 10872832132)) (lf 3615787041520735256611) (lf 106115691405487) (lf 62129453998121)) (node (lf 5435957261) (lf 10994736874783114616866) (lf 127008023060679) (lf 132507192107241)) (node (lf 18143619768341) (lf 35737416605713) (lf 6107619411) (lf 3260675)) (node (lf 2214846487) (lf 12953526455) (lf 53332690001951) (lf 3260747))) (node (node (node (lf 13221666949) (lf 123157785346106) (lf 13221666949) (lf 13221666949)) (lf 11611185285) (lf 9371810785588751548574) (lf 7181459499)) (node (lf 7674638256168252833928) (lf 59927477755949) (lf 128107668971721) (lf 1007667)) (node (lf 88520954912905) (lf 132503030833321) (lf 122060287959238) (lf 3326223)) (node (lf 12819095703) (lf 4501284810151336165402) (lf 1843297) (lf 3244397))) (node (node (node (lf 92919001325701) (lf 139651399532616) (lf 92919001325701) (lf 92919001325701)) (lf 127005875314855) (lf 106115691421881) (lf 130307833036972)) (node (lf 10182728842672787832836) (lf 8707709974640019669132) (lf 7315529805) (lf 8188166236)) (node (lf 50031738707987) (lf 3959840787) (lf 6241869851) (lf 3326245)) (node (lf 53328528744465) (lf 11658630518499585654812) (lf 123709890896033) (lf 109961363914776))) (node (node (lf 95118293049477) (lf 3837174995301750308872) (lf 9445602264933595545760) (lf 140203907735787)) (node (lf 47832447049751) (lf 16040468655) (lf 53331750395921) (lf 1153061708313116862)) (node (lf 51131384602653) (lf 855785096552431766) (lf 6510321693) (lf 3162431)) (node (lf 123705863938193) (lf 35738356211759) (lf 495453140528414758) (lf 94569274638376)))) (node (node (node (node (lf 1409392645) (lf 139649520484396) (lf 1409392645) (lf 1409392645)) (lf 93469629776035) (lf 106115691372703) (lf 128108608430249)) (node (lf 3288604689) (lf 129205167038635) (lf 1646665) (lf 141303419363505)) (node (lf 31338296188949) (lf 62125695639569) (lf 5570600981) (lf 3350935)) (node (lf 4228112411) (lf 106115288719513) (lf 69825364418591) (lf 3211601))) (node (node (node (lf 22541129293829) (lf 109964048269376) (lf 22541129293829) (lf 22541129293829)) (lf 30239321546787) (lf 1581121) (lf 16040943787)) (node (lf 1812127763) (lf 3984766962290204688420) (lf 8560262142083443769480) (lf 67076786634802)) (node (lf 119309428007049) (lf 106114751733905) (lf 999917878962077846) (lf 3277079)) (node (lf 1318945) (lf 104466222637226) (lf 53332622934048) (lf 3285391))) (node (node (node (lf 110512261177481) (lf 139652339056726) (lf 110512261177481) (lf 110512261177481)) (lf 819750800968704162) (lf 106115691389089) (lf 62129856929839)) (node (lf 86321931657349) (lf 3288719399) (lf 7315496973) (lf 7248511036)) (node (lf 102815008792731) (lf 103366442385556) (lf 14967087323) (lf 3260711)) (node (lf 87046200935750735069642768) (lf 12685107373) (lf 9445746397716005126304) (lf 92369446043676))) (node (node (lf 918828891648401540) (lf 101716168335497) (lf 1613893) (lf 140203773485287)) (node (lf 100615582834835) (lf 12819226791) (lf 12396644407632368042000) (lf 141304358772929)) (node (lf 121506840682651) (lf 855785096552431766) (lf 761885) (lf 3178821)) (node (lf 123708011454617) (lf 69823350956063) (lf 130857454854310) (lf 109962437656616)))) (node (node (node (node (lf 4630814725) (lf 117659958689846) (lf 4630814725) (lf 4630814725)) (lf 1315075282931302404) (lf 105015911309487) (lf 131957033337000)) (node (lf 9731940489) (lf 1053937981860438178) (lf 44535120437257) (lf 9445818464107210014928)) (node (lf 252219172996694024) (lf 97318524526761) (lf 6174572564) (lf 3326217)) (node (lf 6375858207) (lf 12416524441) (lf 123710025195735) (lf 3211615))) (node (node (node (lf 22541666230281) (lf 126456722931776) (lf 22541666230281) (lf 22541666230281)) (lf 56628540203047) (lf 35738356228129) (lf 7315742765)) (node (lf 10403111059) (lf 97318390292645) (lf 181426532859980) (lf 1007675)) (node (lf 7969822186296669536392) (lf 8855301943827497320616) (lf 119311441666201) (lf 3277083)) (node (lf 53328528793625) (lf 1548349) (lf 123710025212113) (lf 3187075))) (node (node (node (lf 900812294652502148) (lf 1884262) (lf 900812294652502148) (lf 900812294652502148)) (lf 22542605918217) (lf 141300197728441) (lf 69826438324327)) (node (lf 702645114753925252) (lf 7449468971) (lf 14832738501) (lf 69827176546398)) (node (lf 120409073901723) (lf 30239992635415) (lf 6510321755) (lf 3309867)) (node (lf 123705863954589) (lf 12953559197) (lf 6913024035) (lf 105563585773596))) (node (node (lf 148437157003280) (lf 8560118005452542083208) (lf 13691846853) (lf 62129856946257)) (node (lf 118209782161559) (lf 26941189365801) (lf 132505178579089) (lf 141304291655872)) (node (lf 6936696433977169445004) (lf 4362543159) (lf 123160135155916) (lf 3342661)) (node (lf 2617548835) (lf 69823216705583) (lf 7584161895) (lf 126455112319016))))))
set_option maxRecDepth 524288 in
private def p2051553 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ef439a47838f7a1e0a394c7c10e511e763e088f28e0f1f0438347918f821eb23bcc7c10ef11db63e0876c8e631f0439847258f7e1c923b7c7bf0edd1d463df87508ed71efc3ce45e38f52178a3b4c7a70bc51cb63d585e2897f1e4425f43518ed60d42394c76906a101fe396807e8e4b1c9403f47138e5201fa003c713000d1c3e38780068e2b1c540034709870a1c224c1c3db1305273e18a89ce93670e644d9491d8dee247247fc3db11fd24d61c68934925b0f2449648fd868e23f2501c4230de1264617a8990924f05e44934a0192d61b4a4ffc50901d614a2395c72b00fd2436003890d0e651c1e383800693fb1ae44f949fb847609aa4fcc60d10c127de343868d0caa0c5c45349f58b0e1bc24f9c56d0d9d22f605588bc93e3040c1b94323866a0c8c04349ef82a20ec24f6c0070bc61c543ba87aa8e170a541db442f82a2001c385873c885b10bc042842c8f1712fc332878b0f821eca4f5c10506e527a607f853093cf24dc09e49e580b2050a4f1c3db13c30a5c1db49df8cde1baa4eec6b90d9d276e26d84e30d4927660b183b893af165c2c988a693ab18ec35247438e8601fa24cc5b50932149a0eac07f03aa1d0e39287bf0e85274e358851a8a6f123c29b47898f1212fa4e8c7050eed273e18283171247101c491807e8e571edc39549cd8a4a17c24e5c4f5062e1a2a4e4c4e30afd20be41788350b1a20b24e3c06902fd271632586a493870f944c28411106927061f28470937f225c3ee49bd8c2619c4353458382d2160a4ddc3a108e926e646c8087064211c24dbc0e106cd26d6061813c93670dcc1b880fb11a526c607b8138935f0f944d6c6510dc126ae0d780869353137c26d84b09137194444d49a7882e1054043484b9096184430287fe90971fdc303884a916f0cdc45b49a5885210ac04349a381fe05024d0c053015d267e36986ad0a312676284852a9337190c4304999898a15fa4cbc4f10d19161601a826a8b0316142608580932b1ae436949938b0e14ca4c8c637053d263e11182950591263614a8216931705640c1498980ae0a024c3c50f0b12149a4c2c6b90dc5260e47c88ff03ce0622381c7bf0e06001a3bdc7bd0ef52606075811c92ff039408e471d8f7a1c724bec6710be922e61ca88b892f71afc4bcc5730da525de1cd83568f271e4c25f497589e6129245dc37506e60bdc45d4973861211324b8c3df06ad25be2ee85df10fd25b62b6851a92d71ab428d496981d2039444049678b0e14e24b2c0eb06c9258e1988321010d1d8e3b1807e92c3194435247278e4e01fa4afc1ad02cd257603f87950f7e1c924adc24f06e12566284851a92af0e24226495589e216ea4a9c10306e91e363c684be92a30714223494f8a1214624a6c0ff0a69252e0e8811a926f02fc49b494981fe0dca4a3c3e506e125160218120928707a40c4494181fe0e641b9493f80ea0622093c12704f524f612483708f1f08741374711897e1c443c7493b80ea0b42384c34701ca03a400387070e121c9c03f893984720fe41b149378352059a49ac0430239224e0f188929267183c27884a4926303fc1ba492f84760d8a496c64310f924ae11d860904d524a620683b8924f02f42ac8162924b01fc20589238e561edc3b949218156021a48fc0fd0a65247633886a7122a10742d386ee923703ec043491987e61112193c327010d245e24785f4922b0cf419480869227140c043491181560bbc043478988f61e243df87768e0b1c143c484be921f19642c686e4921b1f04383490b892a185c24849098d721b42483c0930122112a482c1ad0ab616aa481c5090a51240635786e291ff01a447c48fd87fa0d9247dc6af0da523e647788f7810e055c21083b891df0a4c47748f5891e14e2479c78b097d23c61eb83b891df107c1db48ed8792203a475c37f089918be31783b291d31094213808691cf168c37648e587fa210a471c29507791046207841091c3163437148df8346233e1dc83bd034e233a18fc31f010d091e1238299042d2376211837291b70f941b948d98836107404348d78ada16ea46ac40d06e5234e126808691a30a5416548cf85e6021a466c229065e0a0a465c42b06e52326127827e918f19d404347858f6e1e12462c6bf0da5230e35686d2918309241ba44118822021a45cc24d117122fe124836e917b0bb445dc1a7010d22e620a836e916f0c9404344d988260ee225ac4b7096a136424148b58a121472459c56f0a3d1cee3e0873a91630cac114839b04f522be28084b6915b0e741cf87f491570ce435347578f6e1d5a454c3fd0dc5196e32d8653114f01fc25f87270f821e2a452c37106ea06bc08448a38ade22860e585b6913f0e1c2254107835202fc083489d838a113244dc5870dbd226611d85ee912f15f42bd84c6912b15dc369489383ea021a448c5770a35223e03f80470e4a1efc38c488d8bde1acc1b3488b80d20b42397c7870e2f01fc38b872e911315cc2db42a185a20b3410982a0910f074422348858a0a175a441c39b08d92206003807f0e0e1f04393470d800e1c2e386870a90ff001c25f870b0f7a1e3243ec6bf0da11d8e39287bf0ec521ee0f781df010d21e6112822d001d21de30a824f050121d6359836290e708fc32d85ee90e303bc2c783f110df14a435a83648ac7158c2c485b690db217c435c5ff10c1) (ReplayFast.packedGroup 6 0xfc08e49f7907a27dc071c6bf0d9e159457880e295631afc1c68af10cfa16bc2b686fb0e021b3c31e87e710221e6406180c7019a0624030806914f2236454b838f10460d1c384823715620d9c342810f11ad1c261c6834715ae0fec3868708952f25c4162846a8f3328ec3cc81bf152d2bc62ba86578c821b3a05cc6bf078a0f0c05c863d0d9a147c28d86b50a1614341c687930e0a1d243bb8657154b00fc18b811d159e2bbc54a8aa48caf0e3432b81d915de063c49a40b9871a1afc367856515e6195c578868d01721e745678797008613da579c31701321a32578c65715d31a2405c8ae90c5a0d34560c191031a0eca32bc38d060a29f42008191031e047413083690cae208254bc51f14ca229c3828305152e1ddc5774aa58e1a1c0c383875d0e96087c51c8305062e1c9c1478aa493a3146c575850b13a11e6653289d115d5195e37b882881c70e34090803f007225143cc80e3097e1e7438287b90f021e5c3bb84f708f61a1c346851d116a0c1413086b1091217c433540e3871a048401f811b128a038c1a685e1051a18c432b8aa50e4a1e5427b868d04c609841074aa5833606541d940e3871a048401f803902362514071830515022b040cd81950e061ddc3ca847b09ee147434386b515492bbe54a847a93ef1afc367856d0aca15d442c86f710c629d453f8a7d013227da576c3fd06c52bae4a281210a3e00e423d4799871a29d44a28121080200fc4ae89f681730e34346868901322ba40c7818d126a047427b80390f321c341a7850d01712ba60ec8a7d0e8a195c3ce40e38d1a1a2427b87990f2e1e54386879d01c6195c3924a9f87820c541c686bf153e11340e68a870da21b4c320863d15cf15944534ae58a761752571c8b501e92b861f289a70dc6161c4424a31868e0ff41b18239046e1b143718a8311fa039451889690e4e1cac01c873b0f4204840a881c7151d2b7e1c78a6f88ea29bc2374add868e2b5c1f283f908e21c4c17e8ab10e192b6e56c870d0f1f00e43c74ad9843608dc1334ad786c6287c1b24ad58e96087a569c419071e11ba26bc1cd0e250ad610d8289056e0ad426b806282cf169c2d0808700d2059a568c70d159f09bc0ff826c959b071c08d4acb80ea139a384c347071a1c4c384823906cd2b2632b8688958f08641374ac587f60d92561c0b707612b0606380e302352afe20c837292bb257427b4abd80d2236255dc30b04dd2ae601f81c302412ade28085d6956b03841b94ab3880a100c3934ab1846e0d241b3811104d92abe0cd811a955b00fc0e68120948f1a3452384f50e4d004e133801304d92aae06a8aa981ba003a553c7070e1a1c9c32b878c954b18b41d94aa38abe16da550c5df0be12a7e1c683eb037a2a6a103c4cd0996147a100c201040e099a54ec77b08f52a6e18a844a8c5f18bc35b4a9989a6147a54bc305008613c413682e30d152a5601c801f04dd08d611a820504cd2a4e276856b0b69134628d84d10a392a463a9879f151e0912518c3fd125e28c22b3c16f0a351556285814b0ace2a0c2aa4a8f8d8a0ff44b286e3151b2a0c2cc4a8b85fa099a544c1bd07d6111a543c30307d21112200c6c514fe100408d4a85837a067408d4a838a16152c28d4a79839e29e253dc50b0abe162c2aa490d8a12143448680f48aa3154453d44018d8a06742004a818e4a1c9c3bb87070a1a146c28e84d108f529fe0c881930dc529f63a181d894f702dc2174a79807e0c5c27a809c94ef1b142c88400948f1a3434484ed148d29d636283ff14e719743704a71845e0d5a537c417122929b61f286e094d70f942354a698cb21b7a533c4e90b712996285855f0a35298e1ba845906f1100620086e294c311d4237841712c5297e11980e106f1294e2848a5294bb0fd41fb871294b713e4382879494b31b141f688e094af038408e4a5583a207143f24a53819615bc28d4a5185ee0962527c6c511c129362af856b0f25292e1f68444949313a42eb4a478caa1e72522c6590dc1290e3898783091529061478a3f82a20eca51ec58b0b22229a51dc03f039e048251cc0430c1e09ba51bc3810242046c01f8968946b143407280b89467143428d4a318d8a1b841d982df0c5a28be03f87b90cc928b606e8188945713b44534a29890a14c2513c62d144b001c3af828e82cf06240c280d502cd288e1fe8347070223f450f83629267010c4994a218dc219442fd4a1f8472287a50ac3f91429287e11b8968943b11e428f4a1b861a1a3250cc96904720bfc1364a17846e086c135472f8e5e12321a0c081068128561a38a1384720d8a085c1a9017e042a508c3db00d20b22507c5050de6176a506c307141718f44534277827609dc09e4a0987b6222a503c6b9130a111c22286d30326152c2cc8097140b1c5c3d248f9881a0f4c1cb846b12c603ec1b948f386661be423847c193c2131a3dfc3d3076a116c16647bd80aa140c05747a98f520ee21ddc15708420eea3dbc423076d1eb602580ae8f570f4c19083310822021c0ab83ba8f53058400747a78b1a26123d1c649098d1dd61ed88f88e2b1dd438a47618eea1d823adc7750eb51d3e3ba874e8e931dd43a447418eea1d0239cc7750e711c8e3ba87228e3f1dd438f44bf8f4612fa03fc7a300fd001e3d180068efb1e8c3be470f8f6e1c3a3b4c7bd0ed11d563de87548e6b)) (q (ReplayFast.packedGroup 6 0x99c13583ff05fa24dc2388a6d0edd0ffe16d878a87532c341a38b23114d09161c6824500f601e401f879d097e1c4408e81210e661d7c3a6873f012e2b3c137826d051e087c0008a9502a2147445a86b501ea0d841d94245886e0ffc1c68ad3048a0d1c49c88a6848b059c16988a6800b0efc1c680050186031c06685150ea201ec03c803f0c5e1acc1a3834d07521dbc38180070c621d2c3ac865f043e0914135462f8d6e1784381870d0e961cf410f815104de18bc17e89c08edf218c4308167083627423a8c38d1652144e1698ae3161a059a002c3bf071a001403d8079011200fc08e81210132025c136828d08120d1c547836101ca1e7c51f86e088130e34136826f159e10242538513152a087c3a587510e0609141a785dd0d6d10261c6840900022a5428e88b50d6203d439b87850eae1224122865f0bd9102610f890d0e9a14743be847a851b0e341378acf086e0a3454a88b510c6216442988d911cd0a3610f874b0ede1c0c1a7850d01ca02dc204862e800b0e3421b800515a60a341698a1502cf2b2441488270fb62014410816711e6221446c4b0d868e0fe456b4ad3871a2a045698af3868e03a45624a81871a24d40c789448cd30d1c591428d871a10dc53e8717024225143c3877f0f7600e423d8ad3150222d411b85e1051a12242f886690c612b4e56488270fb620144148821103a23cc20d8167156d2b261c78ad308ea205c199886881c70e3435f86cf0aea159436883c507860efc21b8ac901c6031c06687930e2a2c343c98715069a1c4439f8a77114e0544182828b0d120b941d94a7781862c9a071c38d0d7e1b3c2ba85650ada1b441e280e314ee1e743828af30f021d143cb87b30eee076403e8193031e240c49a811d091213dc01c86870d1a11ec33582610a3a2b9635885f095930e3435f86cf0da20f141e183bf15ca030c06380cd0a2a2b245948b2f807e0c5c596cacf165709bc56ac70315a92ca65748b27902226e63f3818b13712c8e1fd8ad693730624034838d162226e44118863068e0ff456b4ac9860a2b22574c7270e0e0d342f086b695cb0e3435f86cf0aea15942b686d1078a0efc21b80e315e62ba417e830508e211d453e83e5071e064c0c78401126a0474481826106d220a4410881f15ca20723a4c6bf16460ebe58e86d2851319bc37441978f1a0ebc06380cd0e1a0d3414483b1032e0eaa1d7c793071a1ce40c78191031a04741d783ad00720a241a78714856b1e4c3a487230f1a1c5c0ec82ff0e72031c06682b50e191ce61c681210236251439c4b2584ce08cc1b84a9f8c462a7a591cb1f107a1b341c68b03150e2a242ba85650aee1b3435f88a70e261cac31286270e7e2c8c06380cd0e1a05441a683b096470e34389872b0e7e27bc28e86b7069a0d3c386815100722a541d7844102412c862b6885893df1ad428689ee963f1afc3688b1d878220f2572c5a315c92c6e2b6899496330d841364a738f3a2acc53988a6962f0c0c1fa8444817302e44184b1584a617da05cc0b90fa12c1e1a38b06961f1c9c03f87070ece0c745674b0d807e0c5c5674a778d7e1b3c2b2856d15e20ffc57980e2817302e453b4b05868e24ba53bc6bf158629dc58286d295ff0ff43704a7794ee2bfa583c3fd076529de35f8b07077e0f0c3668b0d161e0334061838d086e2c2443086f510c629dc1d387b1099e16ec0e781151446274422c8357043209ac13782e3162701fc3b3831c874f1afc2c58a7b074e2612588ca9703112c3e28d851f0a16134c3d8c4bf0f62191a586cb0707860efc35f862316112c2e37c88589613218437a88630dc20f941fe89d190220ccc4e8846a960f1afc3678b058ada2bfe42c86f910c128fe316873b147d2b0e57f883c94630d3c56143ff8f3a1e7c3c98749071a100445381d907fe251409086e3007216643c488b4800b0e342008ae314620012571c3ff0cc319843704005871a29f43938713128a046c09087790e6a00e4540847b000a2b8a57fc38d0d7e0f0454386d10da615b426a856515fe2a244538b0386262c060e6844c95ff1afc3118a9f15f12bf640b83e30fd92bee3f583e310292be64308af790b21bcc4314a9f87da1b8205cca9f01712a5e034838f134e2a5a558c1bf01d2047a4fbc6550dc1080623589eb12c502e635f8af101721b4436986430c7a15dc2b685650402030c06380cd107a1f9c408885915221e4c0c481830e2a1bdc0a2834d10c627dc1d64a9187be0f743ec473980720e343c987050e721ddc23d851d116a1ad4286893701ea066c53ac195075924de01f803915ae0fec1fc88a68a932aac3f24201871a20f442c87930f3a1bdc3a7886314ea1004453803f062e0484567826f04da026410f868b152a196428e86b5152102e635f83bf07860f1455880b90186031c0668af70c7a20f43f3881110b206240c186f7028a218c4fb86e30dc219fc34082010b0e15242c9893710a614cc29c853b090a212457ac0430949080635f838d15e21e4c57a87150d6a08041d94af7819a031c06186bf0d9e159428a8af595621afc578883d0fce204442c818903061bdc0a2886313ee1b8432a87930e2a0d3435b820d076527de1f283fd152e27461c7882281730f1435f838d15e220f44fb863d0d9a21644e889590a361bdc05c850b0a1a218c1ac879314ea29fc39c871701ea) (q (ReplayFast.packedGroup 6 0x197432a86c3114e291c48e84d50b69277e1b883e50dc925be360896e93a3142429349c592020d8a4dcc3f5060e112a4b7c6c3114d24e60708530926f1ac42f6491d89ea28aa177c6a90d3e0bbc33d490d8d6a2b5a44fc1d1113d23ce26788a6913b0894007489b87e2222e0e084468e1f0d9c1b1870f03361cdc07948298a1214342f887af8e0e1e04244477f85e21dfa3ccc15907711dfe10a829e864f0cec193477d8f061e3225cc50109711dbe01c80c902411d7635786e08ea30e5c4d3837106e6095448d474d87260dd23a4c50f0a2221fa39fc34906961c1a27fc33509fe271239ec6f30846277a39cc3df0fb91c2635c870387e61b8a37cc33307c211c2334c58d0dbd196e19983dd08e918c617c82568c5f0eb405b851787560eb431381510e821e4a289c5650da501ee1ee807a89772aa43ed442f862a2272204c4f5039e235a200c6290d6d0fe6346868909ea13b432d43af8ada14242c6896d0a52043c2db434f868e0ff4497420d87f60fe4389400590621f44002820d07be01f43f342b58aee2652145c7170c8a18fc2b28792800b001414587d10d7e1834303861110c20d3c15a83af1092216456f8501156e208c2ed85870a7627fc42943af8ada1afc40883a987861b4a15ac5fd066611c41f2884910be0ad442c8501156e247435385870802218a15ac85f13e618ec35086510ce20ad21a7c60d10c20e3437a86f9069e21642b6881110c60e9e1e18994869f1be42fe88590ada0ccc15186f510c626544ee83c50c761f9c1d3834f0ca2188c35187b109d2134c2dd851f021e030c47e8b1110450d3e35f8b0885171f44106c00505160d3c10686bf075d08363068861163a15b42b28575163e18ec35f86110bfa08341d48837108620ec2808ab711361a7a200c6510dbd0ea61c686bf16062a1c54483a90c7e229a1d4c8a7153e205a106c63b0c0e1844106434f800a1834561434d8d7e0a362b686d285171844303860d163a1afc15186d30da215b42b285750c76218441e8ac3041a1ec454f8862841b17f4424885f10b21404338869e832f15dc500418d8662222a0b3c043090a1292071c069031102e61d18356800b0014418407b88de11d419888d8800b00143e84079831e06742db406187d606342234005871a02e43a4800500c2038c0cb807d0d7e1b4c1df83c3019a031c0b3820d0516208c03c83470976142c35b834d0c8e00fc3d7870d046e0a3203cc0cd018e1ec426985190d6a0d3403d8079007e2cb417e847107ca0d8c11b870d0e7a1d74520434d96462b72145c86106b22b244e88ae110b1083635f807d018e033436983bf0786059c06188610516191c3d887af0a160e9c3bd85191592218c23d820d00860d1c35b870d04160a36102826a8517033406384cf0b7606fc0e781150186218421b8b0f15ba2cb416d828b0699059e0618861097a188c313816705161ad41a6828d00f200fc59682fd08e20f941b183b3046e10ba1a6c9d1041a0f9415ac6e110c50a363348adc841b1f6c4e8820d1009065e06680c700fa10dc35f86cd0ada15942ba8515051a18fc1c6878d032e00fc1858ad0832f065c15a428d95221ec40b3c6230c4a0a2c35b83471045038e1c68005086e1afc07186d30a36147c1df83c30a16143426987b10c460a2c411816700f601e4044803f14760474090809704da0a341b086e082cf059c01c8a95003e047413580e905ae2c4a145c38f159229b423741678cd22c34587871700861dfc23d40e380fa001421b86bf0d9a15b42b2857502ce18fc1c6878d0e72038c04b803f159e09bc08e82a7043a28c43864167871a0a2c3d886230c4a189c122816700f6022401f811d0242026404b828d15fe10220b3ca91071a10dc1a680390242076453e874505a62b8c39d816702a20d1c1d8434d95220e342898ae90e4e1cec4f7428b95220e342008ad2848b0d3c11ac50d0d6d083655e8188829b0b8c16d826680fb1afc1e2889480c30e3435f863d0c86190403e80c7019a09140308b2f0186032c06680c7046a142c28c8a91071a0534384828a829b0d3435b820b041a0814135826700860bf4182847b08e21ddc1f28725029a0eca145ca91071a1c0c383874b0eee087c23d8a3905fa0c1423a8727071e26e44024235819603340638235129e146435a838d15221c4439f879d0f2e1d14399878d086e29dc38683a9114e07640a880f5060a0a2c08f83b300860b9427b868a846b032c06380cd0a2e08d2030c0c30c86032c54880cd018e20443f38b110312208c0308a791522030c1c689b915b9091635f838d00fa190c06580cd018e190431e85650a2a1e3411a803f062e2b4211aca910f1a0e343868a77069a229c35b8305046901f632086430c7a10dc1c686bf048a1b4c3cc851b0a3e0f1435a850b0a1a1c1403e8777154901f628f838d0f3a12fc38287450ebe1ddc57581d900fa2a04560847b00060a3a122c38d0c82190c31e84370d7e1b342bb856d0aca12fc38880e30ebe1d3439f807b00f200fc18b8acf04de0a3c10f89ef152a1472071c79d0e72038c3a2851d03b21ad40c8818d831a0eb2071c79d0e8a0e3439c80e3007207640c7811c81c71e7438287390e8a1ddc0ec8a8108f500161c686bf0da21b3c1df83c3078a15b42b2857501c6001412280c7019a14543c6870d069a1adc4b7820b040a) (ReplayFast.packedGroup 6 0x14b25cfc573079a2652576c23b06d1263e1158b9e931b08ac01482d092ef08a44bb49758a4617c2471c2a30c9d22f605983668f6f0c3c45347ab8f3a0c0418787268c730d2c072836687770d1c576434396d62de4043431f858e002c043815700ed0b362b686d685931fd41bf87f0858f088c47487fd04461e8c471422387b60a54163834304460eec16682c907ca1c2a166c3230c960b32164c3db052a088c3db88610592218a167c56d16610b2635c8a4510bd088e1a183db052a0b1c3d589750c7222f41648223063e0b3c0ab8baa8c730a544c782cd0c9618e24bac3db0e151eae12e82c987b60a5416382270592085c175825a86870f6c14a82c7131a0b1c14a83db044e0b243d583431079238e4ba883c8687238c263864910c20f6c1638295077a055c18f83430ff918e611383e5052a085c599825b0f6e18e21a1c7a311c6131c1ed82c7052a0ef40ab831f0e16192430184370c760a541ed83bd02ae0f9411382c9042e0d0c59980ab015a022412d87b706d61bf41ab8927062a0e24225868d0d122ebc2eb8587130a218a5d7c621175e1ae44ee86e30cba29fc266854b114d2ebe42e85af0ada26640c480c316610d0e164821705d60d0a553c04304d91e8e5d7897511d20f6c4718295058e208c11382c9059e085c3d182eb068602244308295044e085c11983db059e18ec16482fd06fa07f41db83e517621abc1a589f906d2112c00986cf15e21a240c78565154d2ec614a83b707ca089c10b823306fa0d8a5d7c29504a6089c10b4bad81c2046a5d5c4e30309263611382ce92eb0f6c14a82c70f56089c16442c787b60b1c38548e98496263218fc98f065a0c7a31cc80110062d4c3ff44a9895217dc24a42c7852a238c1ed807500d2131c20888e9077a06ac3ba843316660bec16386388c071ff442f860310c1010602089749333130c4cc48e387b6056c4714a33818e28ca5d4c67f0cba16ec2da81cf14792e9e361858b0dbe19fc2da44dd8d4e13743504ba587ca26125d1c56d0a3d2e861e1828c973f01bc1684b9d8dc60b9436f4b9b839e2e6601f811e972f01fc3dc429b881e0a6c1db4b9588ea11bc19e88d8972715f42634b9182b60ee25c7c065031126ae23a846f05da02a44d5498b81a60f640f5898a971b1cac39b80f49717218c5c4c3f310452e1e2b886d6970b010c08f42f396d60dc410b82f308612e0e1cb83728e871d0c0eb4b2d920224ba4c6c223131919b614b86490cda18e2587c3a1146b014c09c4345818e28d219fc33f01060d124f7c58d13dd283618c8a0c954b0e1c5524adb87022c3a414c6b110512b5e1c08ada952f0e0456b450f8a1e2cb2140c615050128fe1ee8a968d930f8451f45558d92155254dc38915351e8e32587a292f70f144bd493b8c9624ea289c6bd0a252c0e1c38b02955b0e1c5564a35869628d258cc6f5163129ee3618a7a831b0f840c648df8102237a5c0c21504b12bae01f803915d52dfe14983b696fb155c2d64acd852e0ef2217c0eb15990b0e1f38b0485831c5c3d2859a857f0e1c217417780ce0024018802505820afc16183b9015e139c0bb8162968f103c1de8213053d1ea60b0800d001213143d48b47077918063008487126f24dc2954b7b881a0dc24f5c9a713d6021a5bcc24d083e0dc25bbc10906e52dd61df846a96e7040c29c4b7189e6074c2dd4b6f87b605640c34b6d8b1a2384356852696d70dd40d7837096d31ae436f4b678fce03745a64b6588ea11b420d84e496c715dc36a4b618fc60f844064b5f838e15cc2dd4b5d849a10a41b84b5b8d7e1b525acc24f06e92d5e3218908821302fc0844b5587ea198c3704b538d7229125a8c56d0b1a1ae436785b50cfe19a208bc58d022d2d3e4c886f09123032c4484b4d801e2d2e06a87e6822f1424584811712d92d261ea84e508d52d1e179829e9633106c58c4b4595661c9c2c886e29683269c5a04b4387c60d5a5a0c08702020dca59fc05905052cf602b8282821306a40844b3b8bee12ac2fd4b398b421bb259bc66d0bf5120e1298374804f009c241427f84fa02a413f4b358d7225e20d1c1a312412cce17982f7042d2c3e5878366966325ac3674b2f8dea10642364ad187420cdc19289a7010e0dde07d83768ad315a45684b2d8b121262464c39911912ca61cc80fb02810a061cc824f0502050c09f81a5064d2c9e16c85bb0b6e026c0cf8712937b0b6c16b85ee89cb07b4272493b865e24ea272c1dd010d01de0c1817f09ca01da489c9bd163e244a591c5a30de61ba258fc6710dd206cc3754ae595ca149a58ec92f04761acc2f748cb81f6232a58cc6750dd52c4635d863f0da1230e2b688c312d9220611c823711012c3e12f811c921b0e044864b0d83a22c262b685b695d71cfc3934ae9823a2b8e06380cd0e0d2b861c08b19023d2b7639f836695a71584568c6bd0da52b2636986d109aa2b0e2b0878c95831114226889b07de074c4534abd8626074c2264aa98b1e16244534a3f83da07744d38a3e954b09b4581844d088a0b840de8924953f18f454f4a0d860e28344538a9f8d761b4254ac65d0caa229a547c1c711112a2611985f281e302cc0784a818aba1b4a53bc6ab0d9d29b62c6858f124929061e48444947f258c2364a3989e216e2518ca450d5617b2515c683123a1b0437049ef88961b9447081c103a6)))) (q (q (ReplayFast.packedGroup 6 0x2bf44c983930bca008407f8535090a124c210874d06e60bdc21881b30a65108607f80c30fea181c2f2837518620dcc11982510842021c5f9814103ce1f7c2b789d30be12bf64c98393004229b441c858d14da20e448180e114b1264e57e83930042264c06c888911b5264e07f837307ca1ae44c986e295fb0e4c0108a6d0bca222458d83bf07920d5c406822f044e30c4551c0f7001d29b607f8a59827e04f405388ba92cf026c2dc49058b162a8a010c02110c51ece3d9866691a70cb404348898b1a30d22b3c0d30447036c460800e8043008442c4125888e111404b83010e85008641e82230042038407f80f7024a0e640c08567105f21e43f183570ade20ba0c0c39910f20d5c1ec8180804322241118021186a163402c839911a6236e60787e291a703646038138911300842a148678c0a2122010c2230732008429f83730926259c5d248438a4e1ab435886e317ba17c20edc04f01ae200c09c81db010d200e02981e702711c66469836e844700841118803108621741c4835911b6215c2a18509092e15b44b6894f0186007438c87ed03960f2c4bd8889088e113416c831314d91c6643388030c0e0e241c9810d120a1b4c36b86bf0d761af426988350e0a0f646048c2f0e320d5c60183e5120e0112482c393077e0f041e48357106a205c6048a7491b700841118803108621741c4839301fe24141b983bf07ca111c22281cb06122bf2111c2231076043435c856d11b61b4c41c858d0a1205b62db816d18592946528874c8447088c42c48db80422414417c3bf1329088e111858d0726240c07088db0f4d088e58d83bf07260084482856d07820f2c1e48c27105e1f8c40680d90446302452c8356920b0e4c07f853f0e9a0dcc24982f7170214e448281b3077a10c261acb1b0ada309a619c32305a130c61ba8a5106e530be1db837105e22e02616cb9d0b6e30ae2da8a7f01320752614c445088e0c4c3a148f38ada23ca613c985087a16da52dc0910e850bee46482fa921f121c3f044d18a12163448788e10dca1b04361866309a2112c5ea8a5b0606121c3c544d18382074c4b7872b09a21cdc0784c2385e20eda52dc44b17aa16e41898a5a93df0c5430689ee938f05644e3808691e70fdc2c68959120616dc07881d30e6a2972464c379042a0eda17dc379076e0bc412c40218042093c3a680f710f2093c3a6812b01fe232212ac2fb1215008641e802104aa1f9415a885c8ac70f2c44a425584aa0084611880310ae1fb40e583890ac60f2c2b98889089a1b4c36b85bb0b1e0c4c18186bb11e5308e12a802118460384612cb1b0796159c3f14c23804209541c9837307ca17942a18b1b092e0f2c3f18c058ada304a4b9c38912e50956010839301fe0dcc1f2825510ba200c3f6838903960f2c223425581fe1d3412a8393090614fc0108c0518431f9415ac3cb056930161c980ff06e630142188bb31636069c60fc3bf06ad30161c980ff06e60f943a68233176630141ab82190ffa0e245f4826b006a04e40db844718330f2c3f34c05877e301459a87d6980b0e241df83d7088a111c18481cb0fb12ece0698b3b81b6003a010c83d10b2218c59d802107262ecc60283e507da0dcc417882d01c2240a602c6b9130a20bc1e0828c9767094c06c839307b20d5c6048c1901c2159c58d8a59801e0f24117880c8303214c52c883080432cec12982550726301406c80ff0a7e0dcc09c8c19176610c41df8081035601740108181183715744ca4c198726301406c813907b223dc6048049001d2cee1c9874d06e203fc1f28c191676217260cc74d01fe03842f28c191006215c1c485430a1226742b6849712da12144a7848b003a1e1c38f8c1b106a30761e0834c98371d3407b839316d60dc406c810d07b2107c1ab80870bf202242fe8045180530661c9837107ca1d3407f8b3b8a86305c3288b3a982f1ae43704bd39072163412789470d5a2f4c2944947849e251c470488b87ee222a60ac58d13a1304e2c688e116da253c2da86c10d86122c265877c97670dd41b9813904aa2eca23cc4790a3130460e085b6976710c404081ab1765232646486170a85069e04081a70272009402e4c0f8d7230361e5828c9817093c30a85f8980b04a46024c0981ee300247bc8f704aa107c1bc4c07826a30160f388ba980708641378309102e29d6113862f845e003a259ca750c5d0bce1c8824f044a0bca018c025006212ca452c00d114930060ac80c097ff055c0434bfd8732093c1b74bfb8e5e1292568c24f15a12fe626f857e97ef07cc0f0808697eb0fbc1838444800f001c3dc4bf380aa021a5f8c62307fd242e2fd890b0bed182e305886097df056c2634bed88460de2305c60b10912fae29d85d897d318444244be789f216d25f2c6711645229612988a497c70c54226497d8c2625f25f0c19b023d2f7e0708bdd84662f6e1f2836e84af084412b4bd98ce217da5ebc261023d2f562db84cd0b712f4e070837497a30dfc1f38444979f1e0c2444bcd812a1a2a5e5c38512c92f2638a8786978f126c2f64bc5890e149a5e1c6410dad2f0606e806f030d2efe18a8444977b19045ddc5790dad2ee60768706976f22041b34bb58c861b4215fc3cb057d2d1e5a383b8976705fc010805c976307a423545678b1a240a0b6c16d0acd2ebe06c89709757085412b452d81c2) (ReplayFast.packedGroup 6 0x2aaa27ac3f707e607441c589b90b6e16ec51989550b1a13d452e873501ea047c08d8011111d081e38b8a3d0f362f9a023c51f0b76048404a8207093e13e4023871f8e3e1e6a423cb110f6d0cd63ba83351411210e01c81208ec71d8c18d456b8ad613b42dd41d383a61b8241dc6c30b161b8a412c3e508762c9223ec89b08f91eae06c8b4288fb1eac56040218042218a078c0f1133904ce23e803281e31e042454021826620ec010882101e20dfc35c83f3021a0ad43f286e1073e03644128919088e025c16d8a7f0e8520961df86e511d910ce32c8a30826b0dfc2234133826a03c401081331079095614a870b077a2ccc0d5843282670ad4412825506fe04cc46d839f01b22c6c1ab83c904522032412c81b0d72209460687da904b0e7c06c835704520df4402470381860d5a372c22906ad095612a839f04520d5c210c0d90fcd095612a87d906fb1ae41e4828c84ab0e7c06c8357045a089458d83c9106e0954007413387e6163409989c485c7164460841d3889616ec16d842082670fcc2c6870306fa21c460a86e503a6121c171882502651cc60e9844b013616ea1bec3f30b1a301460a86e5120217ac1b1416d86fa0fcc39840f181e22162067c37d07e6181c0b680ce907f18242438ae482c70edc0b183bc8e0716341bf83f30e061abc35686c10d860d8c43885270dca16e417185eb09df2474332878b0f7613bc38b48378782201a419c659149520be54a896f0dc1209637286e30cba2a4c4b7481d8a12143407941638356058a3aec0db14e11cc652286af125d1c260ac8acd098d16ce11d86070be62234242893881e303c441e448385ae0b6c23cc75d06c5108604d807f14561d9c18d433b844e2342078c0f108421c242c6885281e31ff4010812d084203c4086852106760fcc384858708f2120c42f44798a420cec5f48479109114de009804488f316442c383f30a4211e41b480e10a65120e247853701c21cc223cc239046e11e42d985b108960c4c1308bfa88f32dc4241872706ca1cfc35a84788e630da41b282330d5e2882210c02110450b2604a85ba84ab034412a40f1859220ec0788c20859320f40788c0f0fcd03c642c802101e20b24096c3890706206a078c12d004203c43fa84210a862c6c1df83c1079203643f987ef06ae0954163862e88431fc41f984970a7e1fe42108c0481e320f40108b89025a0084078425581f23002078c0f10a7e125c086885304aa3012078c543104603c41df8447130a16cc4ca40f181b20d5c0868be90a4203c442f87f7102208bc113800f01b20d5c11780f90e622c6a40ccbc909151ffe35c8af11529120e5b880790e4e1c4c2418735000203ca096c12d10b11fde1848a408c6317e42fa82110c6110c604c874282db08ec3038b2d15da21d44e640cf87e608ec4978b2d15da2c741a4834b033a198c07987330e6e033c383412d825a20f209bc09712cd04b609687fc826b0efc58d412d80422e2c0b685e500420dec411812d077e10c44ca8b17088e111444585b3062a04ca096c12d163504ce38186e50d8228ba096c12d026e04d409983530e9a1fa4398c73107821e8c41847e980de06240bf80330ab22fe23a6c3c910211cc60078c010db70f0441844838e0e1cfc28683650166146a0b6c37b004205b4290858d0a86125c24187ff107e20941f98703182627bc35786c10d8615ac372836304721e2a241c4831079134635b86db0bdd120e010837b02da1084086848307e623ca241c37b021a0952210c58d0fe20fcc38186af06c630542f586e484ab16344708b6d12021ab449784d10a5105b642f837b004205b412a88370a7e20e212ac10d04aa14fc40f87f90677181c1f980f084ab20743fb83f3109603c20b6c37b02d906061f983ed103105b641e87fd00422e2c010810d0c12208c078c23b125e2bb458e834b1202198c2c880f30e661cdc39f80cf8e560c4c009404f8a12121c29585270a3614640ce80b3003a03c406787310e650086431804f107605b41cc80210302120c5e94181809e20ec0b68399004220fc19d8059106e124c3f4894d1071013e0b6839900421d34029804f0906093c4d98b6b04aa021a027c16d0e9a014c1cc8021009e034c07b88bb0279013e010816d0e9a0164249894d10b20164029804f105e26cc1f283990302003c1248343149e20ca0c0c58d07321084451894703021f82417c04f0732003c4608123030220ba3a6c16d00420cec42c8399049e120c3a680e11086214a19dc847004205b41cc899313a6125419d885910a621b45a8886490db16341cc886110da19644ef8233149717bc3558a6886770e6430c833b096a08b414149d38732088e07f822314d9251e06c88a30fc1211e249802102da0e644c9894d128e216c4238851090e26740708223027d251e010816d092625344a3499381a603dc09f433b87320c9c19d80fb11762ca24a3c85f0732214c3f488488843181424384209087163429486ad128d1fa630284870b1a1086296884285ef0c54525416d90b20bdc0108421107e120c41c858d021a142435c856d02da2c6a241c39301fe120c536442188420bdc1c980d301b2036c3f48993184a0384241c48317651fa660787e8932703fc241800e88630e2455e442180420e4c536888910a50bde42c899315fa0bdc41c80c301b21f7c2b7895885ef)) (q (ReplayFast.packedGroup 6 0x1e6414982970bda0bda3a1c3bf04ba0e441b983b901c202fc08d86270e051cde35c877915e20fdc1fa89950aca1b3237ec3d704520e441ab893d16cd1b3654f88a7141a2c02346c16d0d1a1f42255c6b9095514361e088370fba0e7c286468d856a0954301c39f0e6d12ae4ca8af10aca11142238a7f141912a62be893e82db05b443042f7801e01bc44f42bf91161b8a0b6c7fd05ee05b436c84370dfa03d415f86b90ef22bc418a860d01ea2a6c37086e3088a06dc0de81cd0caa19742c3868d0d9a19fc45384d713ae142c541877b0e5e146408a84a515dd0afe12a82bf0db20f941f684a9077e217c3f38811171620c43d189e316ce2e44263857d00ea23bc43d818889530fdc1fa86b915e22c0c4ca8a9f15cd0bde3fe83150d7205b43bc856305ee1ae43bc8563062a27e436c84370dfa03d42d786030dc21b8c22586510cba161c0db8a7f10be1d0c483826d046617ec2fb861f0956123c25485d88d1b2774346855d1491180e1e086d90fa220c45c583e5077e0e4c27a821910490bde12a8919132a1114411855d07da1f443f38811106203644c1416d85ee180c43087fd02da208a301c60310c1227e43d88888c071ae42f286030ef203d42d7865911e60efc1e087fd10620c5452283e507ea0fdc21e82fb15e21a2c070889f023d23ce35c87790ffa1b445df899517c618f432083f507ee1594470c1cd114d0bde17b87fd019e208a17bc2f710c21f441c986b907820efc2f28831185e0f9452242f790c21de43e8825510221ff417b883111c20ad44ca87e70aba260a470c0d90d72234636985770fcd1d4e32a8a950f3a03a43a988d106c90b8e0de82e291a30da41a482408e532c0c58b87270e52080c104826a919f0ed40bf48bf83261d0a26bc1bd09ad22be0ac87090305228e1198264913f00fc021895c911f01a446747098af615f4384488b962e111c0c98c289113131c421c57d03110556321880a820304040aa80c08f0b18641938b3d010d1de61c5802e8cbf14f42488c0a827f150402c865f027e03fc24a402f805e1d561bf88228acf0dfc3e4422380a6050a017c7d1005e088c1bd875701ea112435c885f049e26b448544498a7a03fc2b38a6c84471f44017837b16a61d5c22485e501ea21242a080591326218432f82230929197e30c88ae8893179424b84930eae1ae43e88359005e0dec07a8605130a1b845aa85630b0e197c3aa87e703d603644298509090e14ac02780e10aea04e401a84a513ae1cdc1878099079211223abc3890ff91d5629e89e88e6f1f9c408850d84521eaa12ac3c916ad04b62848bc4824713144ec402f97121f441f2837b09460e2401783710422003c11687fc805f0dec1f283ed0fa2048c096838906ae13d412a80d9005e1fca25cc6430fd5048e1f6883107b209543f3402f86f60f9406d80d3001e092445f80fb024609ec193802e84ab1ae421c8894805f10e45ab87ea8047008c01784b882a7154c2868152825b04b435c843907da095440383e3112a1f7212ac6b908720f5c1ec88950fb104b61f983ed07ca0dec36c84370fa21cdc0968181100a1fc4114825517660d5a39bc37b09461cdc1ab84f501b6003c1b8838904921fca39bc37b09460e24313c87914ea1fba27ac4a306ae036c1b883b7042a003a251c0f706e50bbe270803285c7073439341d381c2300207ac8590ada1ae4177837b05c6074407a888f03a60dec2b686b903a21b8c4ee86e1113e1cc42dd86230606133c51e40f585c60bbc07a8219086e1b6401083ed16360efc1e483cb0946189c1f983e50ada10dc1db83b90dfe0e8c40287db09ea0a5c0ad88271276131a37fc3910ff9128e21b86d900420bbc1718b1b077e0f2c1f6837b04ba0e8c418825d07ee0fd41f281d10ada0ee40a289dd094629ec06388890b76228c26788d101122e6c07082fb11ee1f9a313c7f307220602251c3f707ea0fcc2b688891476252c5198b8c85df15b435c80f50432128c17181d105de221c44783bf06ae030c09081d304c6227a177c21903a215b436c843707ca0fcc4ca83bf07920f2c1ab80c30c4e0ee405e82ef0bd9189e1f28181156a046a2f6c4bb04aa2012251c38b05c710dc36c82e281eb1b6421b80f486fb1f9c40882c716990de6066884281eb03d41c582e380421f4207ac0210dfe0b8c1bc837d07da0fcc07a888a85df0dcc070894a81eb15b435c825d163627cc613888909ea1b740e885bb099e13a44828a330c760fd41fb83f30f6218843128627094602545b88121023e033407a87330e6e1de457187570f0a11ec24485190d6a083c12185e50bda17f41778860894728cc0e883f507ee0fcc52e87250e4e1cd43aa879501ea13e408f894b093e128c24e8ae30a3217b435a8243041d222e3e387c90f960ad4114839107ae1f0c425835686f30df412e87d103a2222a171c02105c60de43e848db8086184413743798ffa15b435c81d107ea0fdc1f983e5163627cc21d83af146624142dd84cf1146234401f8b9b04ca03841198379104523461fa83f707e6297438b87350f3603d45c284f8914718f448e42e380421f44171888f8792221a171c1d105c6222e35c856d03a71b8c2c581d285c71ae42b686e30dc2227c181831303a227cc3118a3d099e16ea0e9c2e303a521c65b5832704f521b61c88ab490cb1f5c3f7884b858e) (q (ReplayFast.packedGroup 6 0x82637988e684071bf441140cf819e030c22483a507ca000c21b810d089a24941ac8513040609741d1835704320edc1428221133e1b5c2698208844311241db8285043215d4104c727019a031c4538ae30e7e22042f0820e8407144c0afc763141a03d62ba8bc2819f030c1f28437021a022406780f50626113207ac4490fae1fbc3cc87750c4e02e2067c003089a0bf418c8093023e144c04480f502be267c36b84d3019d057e04480f50aea033a07ac0c308920f9435d86d10da618ec31285150d6e0d740af8810819f033406383a50f3a1e4c3b887610e2a102c148836106921e4c38a874f04ba1ec436886ab0442083a001c0cf071603d425a80cf0716000c07ac447037a111404b86b9132a242437085650aea0b6c31188a6800703d4001416d91c22c443db844c80070ad400183f307ca05b40678449121218ec408832f06762d9c0efc229065e057c1ab8a0907221f6a0afc22906ae0b2c1c888f105262ffc3ed4003800603d60af81cd07ea0fdc06780f482ef15d4453415f87ea0fdc067838b089a0c3c07ac99505162422001c2b507ca057c0db80cf132a15d42ae89090d72112448580030186031c06681150a2a05dc22083f509ae0b8c3c880f482ef1f5c3f78b9113c6062403a84c681eb0e2c32386250e1a1adc104820304c9000e07a83a5056a0fcc0af80cf132a15d42b289090d7205dc1fa83f70b5e229c395807f0c4a188c3d086df151a142445a86b70ffa0fd41c584d70ef6000c49a811d01cf005423d400387ea135c3bd83f707e60e2c08980e70e520d44308800308f505de0448b030fae1fc43ba87ee82bf033c1c580f502da0ad422682fd121218ec36c881107ca0cec5c5844913c21f9c5c88799098e003c1db8775066a13ec0bb40cf8796033c36d405780ae02ba067c0cf0e9901ce0338073010e057c26340cf8fce05b4067864b0c922fbc31d89dd0aba204a067c16d057e03d438482c7077e077c1df80f507da037403780cf027d0fb607a870907d90afe163816d077e0afc409c2c7077e03d4409800f0cbb03545b7888f113d0fb6163800e857f055c0ac818083bf055c0c0c00f027f01bc1178c32819f077c0bf404f879220da017c39f0c32224a011c3ed01ea0ad401187fd0fa2013c1e486028047008c41180cf10be03d43e882b50fce07ac4858861005e0fb406c813f10220f8c02783c110620b1c336889f001e01bc44b8188827f16bc1e484470cba0492027c5af057d008e3e8890b07da013c01187fd0a1a0602011c2b50fa20d6407a83930046013c0b68393027d0afe35c802f12160afc0c043ed87da03d2027c393009d224e02c88cc87db0fcc1f68831056a05b441187d10726008c027813f827e217a3f9c82d07b21f8a3bcc3931291197e1b18365047e08f44b445178aea1ec2224c3d907ae1f6220fc909132a13542a58bf08687191431f879285e701a44678a10850313ec3258aca84ff135428b413f886e1b6409f87fd0cbe093c1408053068504fe06c80d301b61f5c0078615049e0bcc112827f0685013e3e882b50d7203d42d78779027e013c418413f856a03d42d787790fce03640f583d906ae08644ae881107920c243fb8973162e0f941fb8a5b11460dc2027c3ed07820afa011c7d1009e107c07a816d0d720ad42f2813f0a1a112424a802301ea16bc3bc8b551092214c09688bf096b0fb4418413f92161fcc1f683c10301013e3e8841f02da0ad407a85e50ffa112424a802310921f9c06c83d910a60d5c027822d044a15744c5800e804704fc2a08619004612d220fc94d0796097436d83bf0bca03d41e48c2f083e224c3f3881101b21eac4aec2c7113e18ba4a6c6b9056a1de407a85af129a20c41f682be929b1de415a825d0bca03d42d787e7057e0f641f28c2e928f0244137493f8722256a49dc39116b124e61c88372923b14ec249490b8cfa05b2480c103180119760c78a7f0d5e0d920ccc65d047211e20cac199032a24041b248bf888e111404b88be908f0c044234177898205da25ac059096914361e4850c91ef0e245f148478792211a479c655175105de04081768b670e0c2d94387870e28ea457c403142514361e5850c8cbf150432f4449872611221edc3db138d069e0d781a6913f0f6c45744f5872613d2445c6f517291c261ed870889470e4c25148258726264a19dc3d70675204e1f18bc0900f07cc58747a387ba25da3a9c39d175d1cde1788baa8d1b183413645978d121a2c26784f6820b041404344ab8392113217bc73f06c90956149887a83031ae4370877901ea16bc0c0844505b6281a0c0c9950aca15d435c8779130a1b8422284470b2e0b6c42380970ec505b6430877903021a3435c86e109560efc4c28af10caa197417b8737018609540b6825d0f4620dc114835707221d4a3d1c16d0ef2060412a868d0d7229144c28af10dc2195432e82f70e6e030c3d1825d0ea71de435c898515e21b8432a865d05ee1cdc0668a4510461d4c2b285950d9e1c9c340873f0896043c1b247a384ba0e443d182290c4e204c12789d712a620323d1c3570e870f5c4084737950a2a0c45342f7839a0c64225418182da0f941f682b504aa0bdc0c087dd100e0e441f185ed84520d5c49e8aaa85ef05b4346877904aa0ad41f983e501ea1b6421b8737077e10f43a188050fb608a41638b91076e) (ReplayFast.packedGroup 6 0xedc1dc803b0b5e0f241e5843d086e017c3ec870b052e0a4c00487db1612161c50186ed0e0219c4348869700da003c05e80bf03be0bea036c22f00e60b42004c3f107de0f9400c83bf076e0f2c1e4805f0fb20a4c01d85af0b020ee42b6843d086e04fc004815d02c21f0404384c900da022438b879b161216ec2c384e90de21bb4380867d0d2213e42738497090104fe1f283bf076e0f2c1e487d905260a5c38583b90b5e10f421b800f045e01cc58485870de21bb438086910d2e0b42099c0c309760d545d688dc819f013409940a78c9604fa02fc019077e0f9402f803b0b5e10f421b8b0900eb161c38583b902ae1e6437886ed0e021a440c0405f8e9a006201dc01907920f2c1df83e500060edc01d885d102e1fb4385829705262e443cc800f098e21ec03a403b87ca00641e5803b0fce21641df879917220edc1e483cb0006043402f870b052e0a4c053877500d202a643d8b910515029e43d822080bf0efc1db83b9100a017c290810917da0bc443d820880bf20141df8b91076e0ee421b80a9101a017c2d182f5140500ee00c83cb0fce04341f28019077e0ee41db83c9086e2e443cc8157007605cc0ba80cf01d605dc38582970526029c00c83bf07ca00ec08683c9019e03ac0bb8255076d05de1e483bf0772033c0ab83b711da07bc4818587169e0a6404340cf877e0ee40ba817302ae1e645c883b7086e02a43858297052621ec053c00f098e07ec0d1822f014e0bbc50440a991da20342d186f105ea21ea01dc3e500320efc1db8439087a0fbc1f8803b01520a4c07585090772055c0a2800312060d1408d80cd019e022404340cf8e561c4c39387a10e1a1cfc2cd81770d7a1ada054c0eb077e0ee40a283b71206161c1a2811b018603345a781fd05320c7c38680890e2500ee1df83b902ae1e645c8810d06b205141db83c9079610dc1a2803b0e160a5c14980a90a92003c043822f0fd20d5c02583a281530efc15a403b91da20342d186f105ea18dc4c884c703fa15f4043808909fa1c4c39385d30e1a2b8c29d81210076202a00cc3e50006033c0db81c503a2006422483b7056e0f9400180cf036e07140e8801908920ee422081cd037a0e940868265124a0b4c17280a90a4204243f38449076e2e443cc82090e160a5c110877511ba01a41aa818917262162104c3b902ae1e641db880f04122012054c1b7038a07440018449076e07341d28437021a02a452a87d90fb61f8c14b85a311ce280c37987eb0cf2144c54f80f5127e1e743eb87970c1a2a940218596815311241db83b917221e6402f870b052e08843ba8069053e15240078189045e27243f480a914110a7e2248b910f321c2c1db829704421dd4034828b801e131c06e88428443208426384bb0951017e0ab880f04422034402867d0b461bc404382910c6e26441b884c700160e442be84fd00d60cfc2e980af0a76017a132c019019e10fc0e881cd037a0f9400183ef0a26099416089fe84cb000c0e281d1039a06f414587e708920edc14b8b9104ca132426342658a26229c54f82648517144c001822100c703d43664019819e11040e881cd037a07141d283e50006018c2898b1105760a2c49282d305ba0064142c3d90fcd00660018863021a14841dc8109076e0aec5888513054607440e681c5050a29543ed879311921c8c14f80190e7a12e2142c10d0a420ee408483b7054606dc3cc8157050a208404388c906210a161dc81570f3204342908109076e0a8c0db8823041323241894063819e11040e881cd037a07141d283e500060afc14282090c86249416e851316220aec03142858006218c1f283b7050a0afc067844103a207340de81c5036e000c1718a550fc6239c37982ad0fd50b8e1f283b707720a8c1d2810d0f32055c171881f10a2042449288c905a60c4e4c8800f010e280c37580dd00ca17040c442e387ca0b8c42c4311853e15240078999171d0b8e5c883b7050a168c47386f10de618dc26384c90a262c443c987231336006215fc0cf039a06f41f7851316220af645382bb8aea082a15bc85d102e1fb4385829717221e6415ac4c7001e01d62be807514590ab63218513162203d4031c7050e42006615d82b70032018a067c38b019d0a4631b877e819f0a44067428b80060fc44ff82438b36083e3ce879e8417191436b417784160d9a067c28b089a033c0018311061e0c240bb83a50a262c4415a86d30dae1aac32282ad054a24944cf819b023e046c51984bf0f1a004410787590f721dec23d82430cce12845e342b5874a0f94492819b033e240c08d85750ada144c06180c7019a2c441518209076e1e3438681fd13220ad436888631336216437986ea856b1b2c382872100c60ad2104c3a507b21fcc3f687eb04121f9215ac3b7050a0af410c83570dfe208a0bbc3f10a262c440bb899f0dae134c4234177861e05da067c0cf0523158c3568890819f0e2c067828b85b211320afc58713fd033e0678aaf019e0e94001815f155a2494461815f11ee033c1f28003023603ac132415f819e0e94001815f08161dcc395844d012604820afc8eb0242144c049815e841f144c47d820f10fd080e28986d30dae267c35d84d30e21033e1f280cf07e2066c0cf8003089a240c584820304ca0c543fe426590a6218c57c88e710b1080e10188108443205c4078815101a))))) (q (q (q (ReplayFast.packedGroup 6 0x10643bc40418ae605d201ec041114e1c9c2758707007a1292104c47508da07cc2084017802e02cc386420386ce0d8c0cd80f2826b2fd45de820307e204d2101ca9f0ad22ef44538a0d095507ee18b826c83df1b1457f41df8aee1b3a0e9c6bf0d6d073607585090a5627fc1b38965046e08ec11c819f1486122c01f8ae90f0107160668a1c837b182455341af87b21f7a0c3c76d079d060618b8305114d05d632183cd0dad05b60c88a5a827f103c5bf41358ad2111422381bb141904ce14e83b682331304262864e8207142408185930f1a21fc3c180ed091614aa081c5091206149c076881881df14a429380ef1485038e1f180e2809f013c40483c31055033e36986bf106102f605e87f5071a1f3205ec38b07121f1205cc6bf0da20eac030844505aa0a943b140b584220dc2010c1f517ee0082054c4870c0a17c2053c38f06e102860c88be080eb2e5c3334073816a1ada02fc3ef06022902004c78d0d7a2b22001c0030012218a02bc3910dc900261c5800880970a840348086808f0d1c5e540098012306402b400980121b6c02b40098152002421b8057077e033c023804b0b0e2c3442c404b8846280c37687010d220cd43388353185d011e211816900ae0efc05381d100ae0efc211879906b205a41c88073127a04cc1ab40098152033c023804b084a109c41182c7054605a402b83bf001210dc086805f017208bc03a81d10ada112c39885bb001e056406080e106d2252c08f80cd04c202f203ac2c70ff6003c0e983db06d206dc5eb844a80bf0024061854910ca25b41c381d106f22432025c2c702d2015c1df8437021a1e6403a85490269011e06780a900be208c21384250452097416382a302d2015c1df8009020602840e8856d08961cc42dd82fd008e033405e80e1010e01a45048a110c760ed44f980c10d5a14640078477009502862138425010e02241968a09142218ec31a83b5014215742718b310d9e193406686af0cbe0d8c42d82330ce218542fb41038012030c2a481d1008e112a02fc057077e01d41db8297052623c40ab8b910f320b1c0b48549001e131c043806f0096138402f407580ae0efc21b8075161902a602b83bf0206033c163816d023223bc21189e311fe015c1df84230151046602b83bf02da0b1c1518437021a046409ac62f017104660b480dd06f9040e067822900ae0efc4258103084a109c043887b065a0bca081c0cf1096015c1df88f1076e2e440ab8293052e015c1df808710f601a444440cf8e9a015a05ec36906ca0bdc16b86af0eca27cc342831a808f15b42dd851f1662048400a8685008d02860c380a1030501ce12e83c90c4d017e1638799076e0ee4007829302ae234c4c7404b809608ac019405780ae0e2c02f4063806a046202fc175017a216402f81af030206f40db80bd019e000c08686f30206240c4e8810f090a25642ae807310be25f42a28a0f00c501ce0d78181021a000c02f80bd036e06f437981031206043c03981348207144c2c3859b02061e842ae820280e7033c21186f30012111417e805f030206f40db867d021a2564039855d02e6040c00286e7027e26f42fe86a70a0a018a09ac6f3001206bc2228181037a19f428480cf0dda161c48180e106e601cc0b981350c0e1bfa067c0bd0012000c0c081bd039a111428981af019e208a0d7c05f10a504d637686eb0b0e19442948a5f0bdd017e0ba813500be168c5f281df0de6239c2118b230cea168c1448105038a06040db88850aba23144df405f80be05d60048447088a144c0de81cd10c22a7c07a8307114d017e09a800917ca071402f4135817a216202fc6f31646239c33a805f02ea06dc43d81350fb5017e33a85a30de6124c29c81af010e017c3f341df83be14e20e2c1c50301077e48e85328303002422341778a1222420bac6f30a02168c5f54063934a018a0b9c5130d56177436985170da105b60ac87090cb905860ce859a827f00242238445037a0734039876282072adc2a285d4819f03ac4ff83690b360b5c50240bd8012221a02fc87b110a15ec02f866f098d01ce15d8513108d01b6285851a80bf21ec2be88848013002402bc00310c5002600483e500ae017c1f483eb00da01ca053c391127a08a42a4835680e71afc1e08b210da501b605381cd038a06dc03686bf078204340398513153e03d445340738fd61c5c28986d30da215741a18005102a2bec0398800814f0f041c5844d00da1afc1e085130da61b442ba88610632282a039c3910bd901b635f83c107160434379806311ce1bb43758b390b0e19bc03e86d30aba15d4039844d036e0014507854500da1f8c3eb886d120501b60db85130a0a029c48180e1021e0dcc45a806d072211dc3f78281098d029e04084c70ff201ac01d40738a2601cc0f787e680e7022433e8005108e1d8a031c6f30dda1bac2d388c680af015c02f83e7183a208202bc00907ca017c1e086bf07d20fac1f3807d0a261b4c3ed857500c6209c036880507c61bcc37686eb1672169c02b406d87162c440b640638716144c031405f801220c202bc6750cde0c8c04384c700d2192c150403b864e015a00cc1031271002601d856d00320f241e5843d077e0f9400183b9076e002440b87ed0e160a5c1498b910f32055c00784c7010e0374037822f014e21a44aa80cf109d00261f28019077e) (ReplayFast.packedGroup 6 0x7e415646e5878621f21c8c39b08da11bc0f288b6865f08a41c8824f09260cbc13e46db878a15a2366c0d912851936127893089831304262864c858f0e7416346cb87962542364c1e503f2021a25bc501096d1a5e28285d88cf708ec0218387037a285c10e82ff061625a233cc3d50cef07c423846738a0a1a92338c3c516b5191e30c86468cdf0c9c3534073897e21fc2f180728ccf01544d389488b57156c2d544b187be07c456f40278a02110429d848f0c6e12c42ed84b71352009a31bcb0b03f2079431b462183f20cf4238459d8c8627722cbc09114f910fe0fc89a6869f0e0c1a74341810a0d021d1c59d0b2d0d7e359835f0be106a63648a60820b000c3e840b189e2129a00cc0b100320e6c33081048033208c20c8661003102c620c88228033006441185090ada0e6c55f8b5d014e0924070823310d6240c4b685190b0e1624061801d06ae08b413886f108d6194421f81b70bde188400785bb0bbe02c4265887e820b1bd419c846c8033208c1cd8abf16ba006419b88b7065604140d4880d074620b41e1865e8033199c053824910a615b41cd894900321f44007822d0cde280459883bf0c76266c1ab898d102119be06180cb12e21f9a336cc1f0dad199e1cd8339165e19861df83d10cbf15b406744b1891e14ec258465d8bb2169c48a464f871a2512323c5010d5118de0438915093e1a9a31ac54103ee176a15fc1c7057d07361c081cc85d71174175460991b2270a1c3c609070d049e1d081268b3b0e5c2ce403b810200ea111c3a1044508ae29f822a855b0e541564021810600822d7c5af0df5150e2d785428a8f16bc2a3457f8b5e15fa318c5af0e01141e2d785068b5716bc2d545a98b5e16a22ecc5d910b1175e2eb88588bab175442c45d18ba221622edc5db10b107d60fa885883f307e442c41e383c621620f2c1e510b1167e2cf88588af715ec42c45cb8b9621620fbc1f710b114f629e88588a7714ec42c45418a8221622e6c5cd10b1173e2e788588b8f171c42c45058a0a21622e2c5c510b1140628088588b87170c42c45bf8b7e21622d2c5a510b1169e2d388588b43168442c45a38b4621622e0c5c110b115f62be88588c5f1bcc42c41eb83d621622dec5bd10b117262e488588c4f1bdc42c41f183e22162312c48f081518763088af48c372c9c2b88ac28c2f16ec2db809b15510b1e1e982c68c2b0f2c36b4613873a1d722bcc333073a1bd42bc412797ee093409388b885831afc160460586560f7444146018c322cfa2fdcad704da00fc38941d3868e074a111c1f3044515e6445846d03e6236225ac3d1041112a658c84a9122a12d2105c579041517e635c834707860ff416b88fd1212144c2fbc2bb096517d60f984a48bdb0e4c40389a706e50a9e15383b08bcb0fd4375459d8b3a07860f089148457123c11545e187ea1ba21ecc121023a070c4b44375849e0f641ba803514ad174e20883b88b3b165c236841517ed166e4d384728b2f0e5c53743778742116c1bb88b68a2f19642ff84871512145a2c7c46b0772055c45b4581873213aa250c0eb11f9118e12984a1135e0dc2175c46318462fda0d2c46f05d6069449042c7865a08240f08962855709ac155826c82c7003414a82c702c5153e2448aa085432ae402182a1023915262c88a7f0b6d147e18686888a2f121c30286590c0203845ed843282d717940b544fd97b2217a27dc93b10bd13be49f885e89d7256c42f44e78c62217a272cad110bd1386452885e89b32ff442f44d78cda217a264c8f510bd12ee474885e89732cdc42f44b59226217a255c91710bd12a658f885e894b1d4442f44a1962a217a125c24b10bd094e129885e891f123c42f449f8ce6217a24ac67710bd093e127885e8927185442f44818c2e217a23dc5e50c391106309885e84b7179412d42598bca096221fc5e50cf110e62fd885e883f17dc42f440b8bf2217a1fbc5f510bd0fd6338885e87db179424a43eb8bca19ea1f4c5e50c350f6e2f2849287b321dc42f43b588261baa1d1c3d109b101b62b2806c8127099c049826a870f010c4fd42d580860e1446d892b05aa09aa17ac6bf05e90d5620683b686a3163429487a701c20f945c1425184a20dc219fcbf7025222e219ac53f13450cb623a846f0662104215ac3d5063e07b4272841105690c7e237847506370cf42084319879604d2189c6bd0ac21b3a188c6bb0c7a27ca183c643143506662018198804b009405743018d8a22a217dc6650f76162c2c884ef0f1615c42dd81cf0e2d0bd61e18bb4829305241a242f38aba0bbe31d89dc85c7070c5cc42dd81d206e408d42d78aee0f144ca42d585ae1cba160c3c50da50afe2b783850196048408d88b314ca25ac2db8b5f093e02540748015099611ec3bb876b0e4a1c142ce84030cc10ade35f8ba0856b0ca423642ad88ea11bc20b88b6854b034c4d8427f8006008a0b5c393001a03dc5288372816f1ae44c2841f0dc1018635f83c107ce0d1c1bf8365075a018422386d10da602dc2a7816b04fd0a8650b8a1883231114133826f03220b8452d429f803a11ea14ec2af0562236a145c1cf007e16ec04d826e807b184411d8487107e02a44c385f30b1e1acc2ef85dd10ea0d9c17280ed00790a2658882bb0a261e32140c21b043a21fa132c55b12bd095618283170e5508ae07c85348443)) (q (ReplayFast.packedGroup 6 0xfcc35c8909130a24644ca844714fe19142a588468ab709042ec447d87920b34322863f15a611f22a2c561174e0c4a2a1c5710cad083e036820f151914de5ce86690e4d14a62028ab311022b72293cae312b1148e19988108a2b0f4c408451187921b5a09fc3d3027d14363348b9d040d047e5e787128133026408f44e58abe1462268c5870bad06fe39b83b6837306fc20281b8896712cc47e44cf8a8207dc0a144cb8ede28da0d6c55b035a16a21fcc5ff07f110063158400896f21cc11f83ef10e9121629b868c837303a40ca85910341032608f811d068e2bcc50a836714fa03240dc44538a2a1ada008c011003609aa228c34b1179105e48a89c0856b07ac58582b487ef181c44c4235869608d21f4c6df0dc210142cc43778aea2a620f2cb0b08de079423641a5834a11b20f2c1e51229016e040805a825f093c240812e86bb2c2c323433f89a6133c253432584a609ee2208624849318bc2f242238b161b0c4828b9d1855076e58586750d92058446c86e70d2d058658586c908e500ee4d3845d0a0600ea097c395082e269c45b898880af186402b41018bfa181c27e89f881ff0e4c29e8a6c81eb0e245df405987262962011c10d00460e4c465886280af01642a084b6809f0e64429812f0a7e013c1ed864c809f214c0b08399009e254c12680d300ad013e42980ff07322304007885301fe0e6407a81db009d03d64298399049a24c2027c22310a603fc1cc8101009e09fc3f688dd0fba0d3407a422381ea15bc080885304fe03fc29c86ff10c504be12488530732088c07f8a6d025e2304412800e8493214c1cc80db14d9088e0b0885301fe0e640a0805900a624c4126824f0446021a07ac16110a603fc1cc853d1262093412781651176021c07a822383660f6c4f4416580a607d40a041619282214a080c0191079015e1cc8a6d0a7a03fc08080c116e606ac2ad85ab11ba0592027c39901fe230400c83bf02c22ecc02b83571012013c43c83cd12021f7a0b0c0ff07320434011886311ba1432093c4871339006600c85ed024d00661128018824f049c007415580561eb2093c22d003103d602c85410281006607a80190732049c1ae84730492269c1b68bb3100d049e00c80f5055a0cdc22889b281eb0c94093408f8cfa16ba00cc0f5049a023c00c815501ee092459d408f803203d41268bf70732023c0a0415597ee0e64111891b027903d61cc837704f6023e02989a71365006619f83f7073200640478b0b0a82055423589a700a60fa4141408f82aa03d400c833f07320ce404789a700a609ec141824906da1a7409c89a1005217b40074155866e116c4d940f580320cfc1cc846b083216ba00cc3f707320d6423080f50a82180400c85ae81eb0e64229894908c20efc1fb85430c4e1cf407a884d109e21142ff86b90da610cc2bb890f12120f840aa40f5873225241df83f701ea24244ca857702c221543218b6082c30fdc1cc8487156a267207ac51310ae21a4096848701ea2a7c3ce899d0f3e0582054c48701521ac429543f78732093c27283f704f6014c25243f78bda21e21aec39904f6049c029859a848307d40f1808681db175c2ea85010a89001e0468b0b03e2001c28085d70b0e142435c89d1090a1b8c36f835d0ca21adc2f4844107ed001e0468b0b03e20efc00382b50a42151407687ce800f023458581f1086e0efc29082b50a8a17542c389ff000e0e941e180050f8e1ad432d4007811a2c2c0f8800704810ad61ce80d908de11d40c181ab1229090629087cb0a8a03b64ff85870ba9001e0468b0b0a121ae40f884370cfa148415a837b073a15142ea85db0b0e14144ff8b9d01da1b8c36f8903025a182435a835d06c21be433c861104821f1c17e866500262b64003435b94fa047a15cc54113c90906360840083ff140434f40ed8a2203b429440ef8cd207542db408f87421ce2046c7a70b1a0d6c2c689d10b1a2da43d3835d0d7203bc3a4840307fa0fcc2658669011a1bcc2b8856103fe148c35b808f0c521df424541ff8a520d9c28885eb09161e043c3876d0f3a1d6c31686230da20f3c15c81ff0482087438344cb8b1a0d7420184051486149c2f385eb09a103be2c687a706ba100c20285090ade274407785190cd216d404784cb12de1ada1adc35b12051d263d384030b1a04b42b680ee8e730ce42354499873a2ec20d7c49907a206ba24cc73910550c961928bf681df19a42848519093203ba35ac8ad0f9a0e6c3e246698e9216da131c263063a087450b870686bb1ad41ae852889a313441b345278b1a1ac4047852689a325d4268408f8d5617a4334408d811a023c2dc4749813216d2155c26d05560c7239ecb0b03ee11ca379c58d026d165e1ca83390b2e2c2c236459796161bca2a7c11b0b2e04721ecc0eb01d21c4c4b487830a9d06e611b83d9143e031408f81b9110105762e9815d010d1cc6198806705a107ee01f81fa8e5f2c2c32d4729866a03fc01088ba8e471e743d945ed81a603dc2f6410181ee03444018101010d10ce32c893708662f7c2f94037862e00dc137472187920dfc1848607047611343fb805f04da004c56c8b1107e2024403a872717722232388c411076d1c262d085e08e0307942d285d88dff161c45085a28dfb0e6c236846f11be22da37dc7490a511bde20e88d9116e07e423a46f3934e) (q (ReplayFast.packedGroup 6 0x23e1a38383125e050403f8607047601ec1f283bb12f602c203fc607047601ec1a38383125e0fec1f2836707762854161801f016602543ea81410fda18e435f807f02a2235c2d8816f0d9e188c03a803f01362b8203fc23b0c0e0e0c0db81cf022601fc393826d04d61d9c1ef82fd04c6023c238416f847607ec34184f102dd02560598607047601ec1a38383125e0fec50a82c3003e06040b9820d07060eec50a86bf0ada27cc2dd86230cfe025403a420d8706181c11d82c3142a0d1c49783fb016606040b987cd00f60f941b383bb003e19441368255041a1c5c39a881d080201d452686830b75095618b87d30dea1bbc2c3813682e70754048809704d9054611d83fb068e16e45ea821f02e601fc392872700ea1d9c3ca873b097a1b1c31684f902a2010c15583b083030e0c1a3892f07ca007c32889f500f60e0c11d8639068e24bc1fd8367142a0b0c1d281811611087e01f813715c1060600f823b0c0e0e0c0db81cf022601fc393826d04d61d9c13186830b6a15740024173847607ec2dc8a390d0605be00983d8816725ec03dc6bf068e0e0c49783fb07ca08ec1b383bb142a0b0c00f865100fa01ec0b78af105ea2044059821f107902ce00f86530476181c1c187d503f6229c285806d0d6e177c059416f80fa1afc1f2834702de20440c081410fda21a40f881728303194410f81811081087e31386ef0b46169c4b1821f07c219da10fc7c301d61f8a0b7c3c305762c44289872280f701f41a38383125e0f9400f86510476181c0b781db03ee189c1ce810f0dde01ec2af85a71022245417a87ea83b70e0c161883c83031944317830f0dde20e42c3850913a217a435b416f80fa0d1c1c1892f07ca08ec1dd8607028202c608787ec803f007c2c3816f07ee1aac36f8862803f007c00080b10a7a16ca0b7c01f000202c429e85a30b6505061f388e48277050405d814280f70e7403d411f87ba2042058c13b0476181c2f980b102de047c2438852823f047c11d83830c0e22340cd81db0be6007c0868001043e0c1438b879b0f0e0c3417e81f707ee17741f284890a4a20cc4e782550d0e19040c086db15220e7423542558d0a13dc2668a76843f076c344868b0c82127427b871f0909076e18b8bcc82df214c303823b070617cc136811f111a0bf405883f70d560f94000801f0a4a1b7c431839d0abd02c6303823b003e043409d811f070617cc446819b107a0e0c1f783150d1609b404a849d0162121209dc001003e08ec303838306b2214c0b781db10c2047c1f28849107a1504280806117160fcc418862f0e42223440880e111e20f5c1db829304820ccc2ed85a7124e2fcc09d41db90c20004585801f03ee181c11d885302de0e741fb86ab1092150428085910bb215742ab8b0b0a0217640ed88630b5a26540d983bf03c9076e2808b0b111615bc1df81db13aa1b52101c1f7073a0766397881082e72c2c37c416f890e17ca08fc60707062c72058c71d0e2500061c18607163a0f941fb86ab0476007c058883d000225e43f3810f87be043a000c0b1107a0e0c3038b1d07ee1ac411d801f077e05bc000811f012505be1df883d07060b64133811f84320e741ab80c312d900061df80b107ee17742ef86b10d660e0c3038b1d047622340cd85f3003e1c5c39587870ee620f41f2810d0476181c1c1810f0fce25ec203808d00021222087c7530932086454540b18706181c58e83e507ee17742ef86ab047622340cd806107de20c405883bf07960f2421d83b9076e1f9c408826700260a4c0ab821f010e1d2c044872481631b4456986d3157a135445340118f021e1c3838717002228ea00fc7d10476181c1c1811f02e618e41fb8b1d111a17cc0fd85df01d603a4087843b060a095438989690e8e1e0c01c8011091209ac327801f0162129c0ec868502de29da0b9c7d1023e0efc11d8607070618e41fb8b1d111a17cc2ef85dd01d603a4087843b05b205cc10181cf022601fc3b382aa8407186c3c1870d091200443274173907a0e0c3038b1d047618e41fb85df111a03ac2f9810f05b20bf41f28861161611c40db81f10fce1dbc0658a36823f08ec30383830c720fdc58e888d0be61aac2ef85dd01d603a436986d1021e0b6410181730cf60c2c08f420389aa144c0c0410f837a004c3d740b38222043c0088ae105b225a2000c607070608ec24380010a360044228870e8003121c3038383125e08ec1b3819b0aca15d43ce87050e661d2c10180010166147424d892b04da087c16c830b114d11e6313855a8817123c20584ab0466194423c42e185c224922adc6f7072113fe4d3846c89fb14042208636896713fc408430f8c5e168c37740b9861e02e2199c5010ab50ad62ae85770fce0f7c15a415f82be15c41d3415f87860ff41a386bf070a1b9456984b2820708ec11b85fd0c22166c4fc8be909fa218c04685010b6e20f431b815f0aba023458589dd129e18ec26986a912b20ccc00e88110c7e040a0afc08d161614042c885d702be1f422dbc4fd0b5709fc43144fd93f217f411d823309f912a637a84a881e303ac57180f08b532fa424788528b3708cc11d85998bfa2fa4312885287a70f4c1ce846b027e2fda2c8c5010c69163632186888adf189c280865c8abf07dc3138472824b290418783c91622049438b856906862eec3c9454b8792) (ReplayFast.packedGroup 6 0xefc35c83530247103419e808101060e3c05389f116920edc09183d7042a003c117848506810d461c687fc86930d4c1928b1b037d0c961a983df07a21f9c18dc07d10610bae35c83531616078410182b5075220c210bc21702c60b44110c4c102a1085e14a813f04b6085a02ac54100a907d60c487e680ab01540fa814283c30e7418d40279616009a0dfc38f16162b7c21f81e4835f2c2c0df40218c1a181c30885ab1092218441e80211616009c429884909fa2c2c0d787d1037f05dc3f384b1071a03c441141af90a614045858541056a0e742ec834912b206c44da402190c616ac41e86111092181c2fe825d00420e340188823020602341dd82bf10a620c40d780fd881618941f281be80630e3430688610c22212430385fd071e0ebc42985a9064a1ae414683bf0956194424f86df0dc227ac2c383e50a060cf42648b7308d6038400781b700621c0c08d40218b5620f43e8839d0c1a2184308884910c6181c07e838310460884252885300420cf43d3849b07ca2dd207ec8630d7216ac41e87d1073a183443086111092181c1a888530b52166429f82210466208c1dd828d10620efc0f0853505d6038407e8369122a29aa1a8c08d104614241a8428f87a208d20a5c3ab075a0a3c0a583b487cf141419e86a4808f0ff402343d59062214c250882286a709fc41e43438c0e1ff2104c2330b0907ae29e85a5123d04ee0fb89ba81a3032c2aa4077801e056406881eb07aa01dc0bf8183013e1e6410484590b9204ea104c3d5001e056406881eb02fe01dc051839d0411082e0cc8a46824b04941f8844d0ad2082c42340b9868e0f9c49680b917a108f643f8539047a26da110c22106a50a1e48a873c828f1afc1d583ad0daa0a1c0a58147068512262568438824b0f2c02f84470d9606ec09243d98e12218a1dac4bf0ebd0d4e3338728869707ac3f3413d935604f2174c2e9010d0d262ed8b7d0bb10c763208b8685f71ed4389866b13950b964d3846a85b709040a1813d00a6246a165c20116ed0956186864304a90a960f887e684ab183c4cb4235961612740f2421f8e22098c16541d784c611aa0dec5650d722bc43c68ad915ae1da411a40f38c460bea022c4d1130900f611d83890c0e004c1368389125e1cfc3a287330e360d2c57680030896241c0c781d7008a00f4079419b87260a920c3c3850bf104de2fa83308023061c559400190c6043437a85230002087c09b825516ca004446c8353033504de25483f50dea0ed421b83810cfa06f446c86ef0b0e2a3c3f087dd11b62bcc50a8137162506f61c0867d011206f43f087dd11b62bcc50a8b12843f1bd40868219002223640cd87e7037b2a3c2c385e083370fd437a84b3076a07b40c682ab098e00142ab85e080231bd42f240018a46218c37a84370cfa00040cd80110639066e328823b0702097433e8497008606f423d8ab105b62c4c35384dd0112141a008c07b0c0e000429188630dea19f408f8651047610dc1c08011125e0d9c1f2819b05ca11c43778923036e161c10f4011870208ec31c86b3069217c41ec8ab104da0b6c0088b13091203ac5cd43d984760d241c0863900722b5218ec60704760e040a6826b0126099c01c831d07b22b743b244bb8472099a1bac339072a0dd225acad3055e0c4a253c4110cf10d0e38b8342893b10440fc831e86370f440f0c1e1063608220f0c46f03c2082224dcb1b10c5122e35c86bf106a10341e8846a80f30d1c03c8ac4890b18ec4f9447d84521ff2082c105107902c6058881087a70f4c40843418e622042163c2c710210cbe197881085470a8c1a044518eba204221dc6131021058e0b18810882f298440841a983522042203c6051021100625d881087f7135c408432d865a204209fc13f10210466151811880ef0a8c03b40e381c62042025c04b10210a461518290805f00bc40843f78f5620421f9c7a310210fbe385881087c70a8c5a343e185461ea21eec8f110210f5e151877e8763196c4084201840220420c6c18d10210e1e51f881086bf258c408433b8f7e2042198c8f910210cae151899086470c8c4084321919a2042187c8b1102101a6034881080cf019c40842c5858a204216cc32110210a5e14b881080df01bc4084295852a2042168c32b102108c6151823085970b2c40842c385a22042155c64910210a4e3258810844f089c408422f845e2042114c2291021098e198881084ab0f84408420d87c620420edc40d16f623541e881a4839b24bc57680e114520d7a0cfc03f157502861c6823b0c0e18e400f80a1039a09ac049814d00720f6457683670e7e067a0e6c23b0c72087410d87070f02073443a83690be203ac24441cd843608ec31c821d0e0e0b940cf836701d225a418585fa833f0b943b8878100061acc1a385f1091227fc36e819f080d028611d8043070e19ec0de8a17043a2bb418582ff0e1a028438941818a520da20b9c0c712fd03c607581cd133a0d241a5848b01e21e044c080390e0d05be1e8839f096a1bf419b841082a30cec40841418826163a089c37f08f9043e45f819f048502ce14988108163034c3d140958cb2007a047c6c113ed01fe58585870b4a105c371407b868e007c11d860707060b0c50a892f07ca0fec03d807f021a023c059817303b6043c35f828d0ada27cc1df83c30b7619fc40885790fd5)))) (q (q (ReplayFast.packedGroup 6 0x9d40bc81b50b7a05ee4ac80c3031905e61bd817b02f204e4139835684eb03ec0f184e304ea16f41f581b484eb02f41bd80fb09b20dbc0f184e3165209e413a83eb036a170404285bf05be1a9c319834c817b0dec05e840308010fde1fb85d888072c2c271820307fe0622200c75710790ffe08c858287ef155c2c1418983ee0e040f284750652062448a43f1836a05ec1f5c5590b0502f61a883f107d602f43e481bf0232047a1fac26506590fc6271858307d602f44118381037d0fae1c183850f8906260d981890842069c1ab43e78d420bcc1b141879062061c3e843df8492088c1ef43638492088c1b189db07bf2454158831c842f18e450a821686c709241118233063a0cbc1f282890562155c48a85830afe0a941c0847510460dec1b1834710610ece36283b30aa21b8a1dec48f003a14ba0ffc249088207fa1dac449052a058c0ad83bc874308d4199439982b2003a128c2a104a1035e02880d702850e5e16a832f08720074248416993660a8404340df82d2037a0bfc17f0fcd060e0c187e6841b08343f343958afa1f9a1c3c57b0fcd07760ee87e680d301a43f3406f80de1f9a032c0650fcd05e60bc87e681af035c3f340dd81ba1f9a0bec17d0fcd07b60f687e683cf079c3f341e983d21f9a1c0c3df0fcd01ae03587e680e301c43f3415b82b61f9a0bdc17b0fcd055e0ab87e682b305643f343758db216ba1aec6d908690d3636c83ea86831b6421643338de2218a197c6e910c50cb63768862863b1bac43142f78dde218a16fc5a710c50b6e313886285ab125443142c9884a218a15ac42710c50ac620e8862855b106c43142a18852218a14ec42b10c50a26209886284cb1064431425f8cea218a124c3f510c508d6211886284471bd44314217870217ea0a3c3c3028d081e2a4853683e30e0415041db8c220b520dec56d056906a62018482834b183428f4195871a0a720c6c39905b506262a08332830b142c272416f87121fda0b5c405032905061c781da82030ce41ae40218202008209dc3d10df904d628a832c81e3047c21d40e387160e1440d40d985be289a05bc89b0a260c7454f8a0d158102962d0886281270e3c05381a506e502462b6899f09a60c5418487b0803b168c43140098ada267c54f831d0012007454e40818ae6280203bc07701020fcc4cd856d0dae0e8404083f300ee0f341e187e7106207a40b781410b5d020603b80c301b21f9c46183cd010101de1d0847910c61ae403b809101b22342048c3f31336242203bc081079a0f0c3f388310ea60894116807681030e8400c8451045202c4301800f078a20c410b840080eb0ce4585813a80970e5c02588630832232c4bd87e707be126415b835e80971b641cb8019056e25ec1a68a910fce11440f483f701b20e1c0d482270d9a16bc007804b02d61292003c1130792001c184838312e6111402f8b1107ca0fc403a860d060e04d4001843080eb1b641c1825d10c2092400f823b068601d4048826c800f0e0c43186b90a9620f40038643061a0bd44848831079a1f9c07189f30149001e04080b70706218c2a5883d0d7221840498b110c7e0efc1e183cd0d9e20c43f3855d000e214c4f98b0b056a1f4407183ab05fa129a040c5130706218c2a5883d0d720f0c1e688310fce159436782af010102de43186b90aea191436740938706218401088630a9620f4078883107a21ae43ce80b7003e08ec05086630fa20e7411a89f3051a2d141588092816f1e74078883110c60e0c2a5883d0d7202dc1e687e7020e020604080e3014b02943e841078f3a0c2c1ff8ab30dc102de1c1886110c6152c41e8b1b132a15dc15a87e70fa2038c1858ab3016d03c61c18863078607bc1a78a1505ea144c58882bb0f15038e21b8169010200841c18ad90f1e038c078817304be18e2078c0a103e2008443186b907be1c3438a82890f0e0ac4367855d0aca15d43c980f110c22c2c0038853091a009c03f88490bae13a430e40f18caa1632071c0a100420e0c43188db109203c4429802710c2167406ac58d0caa06f2052c0210706218c1e8825d073a1d4c06c823504322184133826f012a163411980350ca2107c267861e810300841c188630d7215b44f9828d0a9218fc32282b104ce09bc04082390446229c04882c88103218c01081b9132a2774145859d0c8a0abc14e84bb040d012e19e81ed0102020c1df81bf071e222c235848b081a20c41e189f30c76012c26184c50afd00ee1a9833d10a604341df80a510460d04418800507860f143fe87e7072a0ab403483f3065e11ac01d818501aa0f6c2a382650a5d02962b68353067a020c429810d077e1ae41c282bf13e61f9c31d810701c61ff41cd8b4907ca1b8c2c380a50311038e1a9810d0ada1ae44f9863b020e28cc3f3833d077e1b6401082f70306038c0a2863f0c8a0abc53d818c85ef18ec0618b6700da0ddc0a8863f055e063656b878c83131ae42b6854913e618ec1a9833d0106022408687fd07362d241f286e10ca21a8c30c84931092151c1ed8663038a14c439380e105ed041e418800507860b043f3847d0319029608684e90a0602945af88490a8e1f9c0c28189018614cc0708107126a1ff429783db06e90eae35c8b0b0a0a07e4310807f07ca175c370855d0ca2277431d83e686830efc1a9840d06820ea658586208683) (q (ReplayFast.packedGroup 6 0x2af413381c1183a0b82011c27f086e05843fe8003010a008c01e804907920e4c3ab8309051a1afc2268831036e0a140198356807b0e4c02a803d04a2021a019c231006602d42a082350cbd0126001843702c21ff404283c907261d5c184800b00a200f414686bf089a20c40db8285046a012419a81ad077100f61a5854100790126142823507420edc1488370807b0e4c02c80d7154500ce06b814304622fcc15080b48007000c10687430635000e21b810500060d4c019803d00fa20c411a84f4807b00cc2bb8437020a000c1c9845106a6089c00784a3046a0b044184033886e0414001839308a200cc1a9816102ca008c113800f094603dc11a82a100b220c404380670d7e01a454081f4806710dc082800307260d4c1df83cb078211440b28831044e08d405b4003807a218421b8353020a0184418874300ae000c1e58161076a04b4191808700d2079c0bf81f50f7a0564007822f009200cc012847e800710dc03088310e86041400187fd08fa0e7c30183570186065a001c43706a600f403088310e86015c411886100060f941db829701222bdc07a801f0ca20bdc16f80a502550246289837f0ada0a34166899f0d76134c0488ac0800710dc1a9803d00c220c43a1805710460dfc4308003088a111c181815501ea2bb4497818f0d5e158c61440f595ee09241fd83d9063a131c15a8128807b00f44188061007a20c421b8105072603d4113807d02cb08340b0835681eb10dc082803d10620f040b283e500fa180c07a87fc82cb10dc0828393007a20c435f83c106e603dc0078451112a083201ec43706a604143a1803d10460e4c11a845107de02de251800e807b0dfc18c83b5086e04141a9837f0e86015c33e81610c061ff418a812d010e01a401e81e702ca07d4225801f07ca1944199831d0c62170201ec43706a61d0c02b812d010e041430187fd062a19f44fc816106fe000c0db8165047600f425b868d087a02dc0b6412d856a04b202bc2c900ad05963a1806903ea05fc2ae815b02b2003c1178049006611dc26f894f0afe11fc429854107790586210810482ab15b40e887d10396180c3fe844315a61b5c36986bb012104c62ae81f4825b11240ab83b88257131c094c4b3010d049e2a4850c81c718742da848d0b161df205ec18d0165019e09481e7117501860308822804b019c27184db004a0b0a059c24904460c7202bc0b3076d00be179802f15ee06cc05e850115ee049c02b86a701c60cf448a818d05be0bda071c2ab0c7615740714057824e0aac31d855d00ae038e288883c810b208c003883c80af1a6405e8af709c6015c071808508e1049e27184c6817b00bc4248af70232214c05e812d0b0e059205ecaf709c605e41ec831d0ffa131c1f282ab02de02f441e4119803a0cba071cb0b0b86049c364405780ae138c07181bf0232021202bc55d0c7600bc0bd81310ffa0f9402b816113ba0ab202bc28f161600bc0bd80bd00ae138c08c8583031204aa098c3e5005e05ec17982890ffa0bcc0178b0b073a0e3c05e805709c604ac15581b48257208c58280a10f9502f61798b0b09c6055409580bd0d322c2c01784e3098a0e5c2c1831d06c60dac0cd412b961600bc28084410d4e0bcc1ef40bd805e2c2c09580bd071e0f9c20f412b817a2c2c017845505e60c7205ecb0b005e138c31d855d017a1a9c291833d0232160c1c081e513ba063205ecb0b09c61a6c2e7819b07fe0ec203ac39d0e7900be01780bd07360e3c03a40bd817a00bc1cf839300e902f631984e30c7615742638387017a1f340658b30817b18ec2ae8614805f18cc27188e3005e02f4071c11f037d02f601786330d22138c31d855d098e155c1c3861513ba0cb411a8671105500be017863b0aba02f40b08104805f18ec2ae802f017b277412f402f8d2a18cc34784e3005e01d40ec827c80eb18ec2ae865113ba09243fe801f104500be31d855d005e096c4ee8248805f08cc12082030d2618cc348868f09c60764190802f00a6021c09883570e8601d42de81b104ed01d634986910ca2015c27185d902560fc41f283410492219c2f788751045015e271837b017a015c03a868f0d2218cc34a869303b209f414182f911c60584071824103c604c6210813107ed078e03a837b017a138c31981d90c761574336407580ea0bcc57b41d991c608a203ac07509c618ec2ae89dd036b131c0d9c557065d01d602b80bd06f6138c262807501c62c2c19c858303370a941c08474831b0ac4156808680eb02f426284e3031a021403a418d80ae1d5441e417b8c32140458588aa81c7038c2b387cc82f3124c197831d0b7e06cc33741618d9207620aac3d9098d015e02b815502c1059657b832e82c31f441c5883c82ab02f42cb837b067205541df8c1a82ab2c2c132847302c2170c093c25f05ed02162c1838080af021402b80bd0aba013c31d89dd054205ea042c057017a00641bd84e30c7615742de85c9010a2774150829d010e0c9c02982830d1e0cba042c22911c60d4c319832e80af02f41bd8085064e05e402b85cb0b8e17244d9801900a6066c09382830d1e0d4c17b412782aa227202bc37b017a02140b280e109d6013c29083ed00ae049c424417986f602f404284eb009e14841f680571092121c2c385bd0a5a05960b28718810b02f4027837b0aba02140f180fb06de) (ReplayFast.packedGroup 6 0x16c09f822f001e057404581ed0101022e52982be80b715b45198003107a0f441c2805904460a24430899b076e0ee402089f316620c4c19581590d76033419988790b0e1ff454989f9061a2b6443f40598ada000c41e83d1070a0d641ba808d163627745cf8853007621e43fe80a1032a212422080fc80770dd4001883d07a20f840ac83b90ba60f8c22e84c30afe00ea01ec003107a002441883d1000e2c2c16d86b9007a0a9402c835700b602044cd86cf0aba07d40c1802b07310206001883d07a204fc1178055001e01a40ac817e80bf08c42ce802b0261016e113822500921ff202cc007070a00244188003107a0f4401e82a505b62c2c43080c316ce2d2c06e806d06fa01243fe8879048e0154044833708d60f9460b89850ffe06740c9811a80ab174c0ab808680930e1435c899b0d9e21844fc8095061a035201ec003107a001c16d8b0b10c20024011c6b9070a15dc06589dd0c7a190416e806d0a3629cc3c981c30e8204840a9808b02e100260038003107a008c16d82d7000620f400380231616218435f82db07fa291401e83a506b204341528009000620f41c087fd08fa0fcc1688b6701ba11ac1258b33061e09f41ae848100b5008e01e8007000620f44bd83810046000c41e83810ffa1afc430837505ea11f41f982d113e618ec161817d00d20634235403d868e0e941c28359000e000c41e803d10a603ac57983d5142a0d9c16d823717361c9c2b68526807b001c001883d007a25ec1c080490047088c0af802280930e14003803d142a2bcc03d86bf10c227e41ba85430622148417d877b0f06123449980458812229c0c2829f00d900f600383a5070a0434001883d05b6011447e830101c2161c00285c90a65001e001883d000e0efc08f83d1070220c4024805500b200f4030863b0102021402f800904920462042c5010a76009c380801f122a2582040c831007a0e14040885301d620c41a3835907aa0d9c11d81fe8103214c07583850006212402182e301910186030883080cf0e14075836680c31afc5b14059800620f400383d11062047c3fe803d00aa0124001883d000e0f4408f833900b2124c00482490d4e141405e4059800620f402a8049000e0e041e8811f077e016402fc38510920f6c41883470d7e04340c38577019605dc0e2814901a21b541bb88530c7e007411e4059800620f441886bf020218ec5b1405590460154192800680ab000c41e826506e6038402480550b0e0074481885280ab000c1fa883c80a7000c41e82df122a266c3684049800620f433080068067000c330883c800f000c41e80070066012435c805307ca0154418840d0822208c0448385173e07b40dc831f1076305c43085431529015601983c300922c6c00340538066001c001883d08da11bc02a805310610156001883d08da11bc05582fd009200cc00381410276208c3fe8385173e07740dc8915010e21844cd89f905a6151452340498066001c001883d0092208c1c2805108da11bc05580531062237c174871080a725ec37281dd122a266a028c003107a0f94144883107861afc1a3897b0dca2b4c2fb83648067001c001883d00660144144818d1062098c4bd81ed08e90146001883d08da11bc16c835f034607744bd83b91061012613280928067001c001883d0d7200cc4118141106201241e289788093105c0ee81ed06be13fa019c007000620f40468023106204d4001883d027e237c15f81ed010d008e0468853070a04341fe88fd03de0c0441d80e10b0e008c1ab80c3059e2e8c2b684d30c4623cc3d8402388fa01ec26485470a65001e001883d000e008c1f28049076211d420b813510c2098c168835f104620c40c687fd031606ac1c286bf068e22bc5e580330602023c0278227058a2d9c0bf404f86ae030c578820e8093000c41e86c9055a103c4188045800620f416b82a480670e141e283470d7221841dd86d1046e18f4320814a804711b423782d90d91001e001883d000e0e44236846f03ca0a8c152891113360f34484831c800f000c41e800705120634158883103f211d448a803c800f001c41183e5000620f4004828f082221840fc859d08ea15740568044801304340c34007800620f40df899b02821b9441840038006001c1e38577019e001c001800910460dfc0898577078e1b4c092805f0d7a1aec0e481bb0579002621b810500661ff41cf83530006001c1e38b79046a008c0278581136624f41b880e101ee03ec007823310f2036c05488490f0a01544308009010100ce0038577086e0d4c0828003078e0c240428389072608d4011877901c2214c48186d3089a1af435d81cb03760aec1214023846a0dca003c437020a10dc0b08007073e0d4c00180231046013c01980e101f603dc0b481e700a621e41ab8049050a13ac1b88831046602a44248c1d0571012611a836d106221c401ec2f510c100ce1cf837300b20a740338a3502d1008e1bf843706a6001c1cf825d021a058400183c9022602e4418828500be0aec2898b1106ae043c1168225001e05641dc80c107ca038407c886f10a5001e13f87fd0046212421b8161000602141e483930eae0434003821904360d5c14288310d7e0a3436980ff0aca15d44298509150e2c440878281097e2f142f18244800f1ff40118be900060f243ab8007061204344ab819102de))) (q (ReplayFast.packedGroup 6 0x208c430847106be002416f832c8017008c4308003107a001c1cd87fd071e208c1bd810d0702009400d82a508e20d7c005803905be20c400282f700f60e1c1ca82d5098d006e001883d070200940118861000e0e6c3fe838f10460dec01981450062006c418815706be11c40f6813f010d006e35c85430a8a06640dc83bb11fa0ff4583823701ca023c4178a251476006c01b4031800620f4012802310c200e4018883080730e0402b812d06be021c0f684708067009401983dd106100ce019803110c100ce0128003107a001c1cd87fd06f60e3c41188610d7206e40cc85450a860f7441883bb11fa0ff411b808f105e1e3451d801714f100960118003107a001c1cd87fd06f60e3c411886113360c340128861000620f4003839b0ffa0c344cd86890ca2008c006831c804b1a243288313063a06e41054023800620f4003839b0ffa0dec1c7882310c2117c233846900460dd4012899b00820c343728ad9060e069412a83130f1e20c427484ed0ca221241dc83b7028a05640ad8737006604cc14c84c700aa01ac057803515620fe4244841e8067000c41e8007071e208c5b3800f0066131c14d8055009a0194057403380e207d42ae86cf0d760d1443f4025800620f4003838f104600c4418805707720edc1f782970116000c41e805502b2056c5b38069001e131c01281f48063000c41e800707361ff41bd838f10461afc5798a150053150c03d856d0622102445382fb0e4e0614532850b0ef62b8c0e98045040a24cc28781da8047000c41e82db001b000c41e800707361ff41bd838f10462184024800b80121ae4578800d01d6002a006c1990046031c0668029006200341ad4031807e2bac5db4029880a29fc0b581a106d2023c2ca823710fd008e2a78a7f0235002e00586b915e20664074802300da00a40fd8361130a023c10740298d721c5c3ff87a507d1008e07480e50012066435c80cd022200343938969143e1db439f826b079e081422986d2801b07ec18b82371655002e00486b915e20d1c2fc83bb008e23f41fe81ef15e60c0411b80e5011e083c06680d90765002603e8022800f000c41e80070012208c0058b0b10c200a42bb80cb001a190c08f807d106210340bb8853040223540db86c901c2046c5bc83508053000c41e800700160b6c35c8b0b10c20024411803107ca291401489f90c1604bc3fe4029800e0024411800b0052000c41e803108b6269c16d8b0b10c21ae41f28a4500661484034840d07020a9460b8985011e00e43fe847d07e6093c27d804f01860c3c070819300c500e6086838d000a15742e689dd015e18ec3408035158e0b0a019c069000620f41c082a5161604342708b6706ae07d40bf821908fa1734084838d13f202bc1048a62806300a4001883d0702002c152800705b61ae458588610012208c086846b04020bf416888530ffa0e344fc8af10062196453484330a2e1a2434585930a4a18f43ce879709ee00fc04c4031800620f41c0846b04c60b6410084e105962d045b3817f00de003a014c003107a0e0400582a5000e2c2c43082db0012208c014846b05fa00b427780a704a62d9c02f8356805b17fc32c858c8053000c41e840d002b0bd4418400d800620f4003800b13ba0b6a005c0091046001c001883d001600341ba803306ae0d242b6801516ce00a41e1883116f608541aa402986ae148c17782c302fa01a4172401580160034019856d0012208c003837506920d5c0618003107a1ae41e683c512b220c4429813f024627aa006c00b000620f4006866106ad00360048823000620f413280a704660dcc070800704462184061800d03fa24f412987fd0bfe0e3449a811d007220a44b6400d8012208c001883d04ca0dcc05d80c301c2001c111886100162d9c0078573038e00a408d838d0ffa2cc4461863b0c860efc16882c2801700244118003107a002c016800d04ca0dcc05a80bb001d0036005802d0012208c001883d001a089c5b3800f12f602ec46a8830801b001c1ba800b018600540fe822504221ff4010838d00190056004882316ce0f341a4400b8012208c003800b071a1ff423e8879002a0dd41a48117079a0f0c01d8830802b1ff443c847d000620f4111826510c2029c1268271168201041c081ed08d5002e00582190012208c003810d000620f400a83f308fa08bc007856d006200f41ba83af13ba19f442989f112a60f9420a8985182e09640a680f2807b15b40048823000e000c41e822304ca218405389f10466214c135826712b2045418283110ad6185a018c031044627e200ac003107a00541c082b710620d545bd88d512520f5c1788109017e056c261800f13d615fc01581ed03e9002e0048823000620f41138211056e2dec4184009800e000c41e800910620f4401e805b0016089c109805905120eda00ac003107a15cc5cf817504462182006c56d174601b45198b311402134c157863f0f1e21fa005c05b03fa002c0068007007a000c41e800910620f441c2810d06ae030c06f83b50ada2e8c036896b14662cc4500895909a60abc31f899b0552214c3ce887f0446081c00a81c50372161c08e8121109203840e784c9114e2acc11f866305cd016e01e8003107a002441883d1070a016c048835680b700f402d83850123030c5b3842f057d016e01e8003107a002441883d1000e) (q (ReplayFast.packedGroup 6 0x27cc15786450c7e099c11c883b0a92229a006c3c3000a1ae4001883d00021f440de86d280170014001883d00021f441ce801910460234429800b07021084301835710f203e406081590ada0e9c418400b800620f419c80050d7200043e88573001603c4058800f12f227741e2863b02a220c2004c00500021f44001883d001201d400683bf166a0e02006c0010fa2000c41e800900ea0e7423581e9001625ec1e9883080172e7c0024009800a1ae4001883d0a460ca419e800916161184001883d051a0f341e1805510610026001883d00021f441948bf7000a0e7423783bf07022cd400087d1000f0bac002c003107a00043e8822303c220c41ce800710460d1c00287fd067200241f2818d011207cc1d88475070206f40a34009800620f40038823000a1ff419c80010fa2088c0f088310d7e0e74203873d08da0f0c4bc8380800f000c41e80010fa2088c0f08831073a0e8c1328381170603ec4bd8286800b000c41e80010fa2088c0f0883100f6008c05e86bf073a07cc19e83b108ea0f0c1c086d112f618ec3394001800620f4003837b071e0e6c41187fd000a27e4004800b00020144001883d000e0e6c3fe800513f2002c1a180b28017000c41e8007071e208c004839b000a0d0c3fe810317d217f41bd808d0776214c41883d101f90026001883d000e0e6c00283430ffa18445f489f9004e06bc4294005801600440068003107a001c1c780110d7200241f2837b0dc6161c60b86510016115c22a8459021a00141ea80ed082200bc33940058022000c41e8007071e208c00483e506f6305c328800b089e115c22a845907361ff408683ab082220c40028187069e0eec16b802f070e0e5400d82330d4a131c42484e902ce12e2008c003107a001c1c7882300120f941448831068e0634044800b07361ff41bd8af3142a2a5c03e8a7d06f1002e0048003107a001c1c7882307361ff41bd800b0512014441880010d7e2bcc50a802910c1002e001883d000e0e3c411800907ca0e6c3fe837b0d7206e460b883b001621840478543152a1e3451d8b9b03f629e411b80168017000c41e8007071e208c35c800907ca1b8c2c38c170ca20234429845508b20e6c3fe837b0ada27cc31d86230d4a1a84274800b095e0734220400b8ffa212423d8043067e038a004c01d0ada000c41e8007071e208c004839b0ffa002c00e80010066004c1bd81b90d7219f4369808b14660042009c003000e0dec41e838f1046002433e800b003a0e6c3fe8001037200cc00f8031011a214c0098233047609ea008c011004a220408881808067000c41e8007071e208c00e839b0ffa002c1bd8a3b039e2e6c01f80e50ada033414585bb15aa026c5674031800e000c41e838f104600741bd800907361ff40058001037219f442480430ada07140b98025039e13cc2dd40259102007c1364011947625b451180111219007e0d48b12803b000c41e80090016148c08f8b0b08e20a9400e817710a50076001883d054a06dc003839b0ffa006c42480cb0c9d006e001883d16160e6c3fe838f1046140429d8085005e0aac14985d10b3e131a005c0250c7e1914001883d0012001c1bd838f10460e6c3fe800b1062006c585801f00390096001883d0012001c1bd838f10460e6c3fe800b1062006c58583c30d7e2424030802307020a9417b805308e1007e003837b000620f41c7882307361ff400d83c30d7e007c012830b006100761a383bb00ce008c429801d05ed00c650a8af30e2e0d1c11b823b04c21cb406486b706c2154c1d64025800620f4003838f10460dec579839b0ffa0f0c1a386bf0f1e2b6410b823b004a22044f6819f0d6e15342a982a70da90096001883d000e0e3c411814f0689007e50a8af3068e229c3c6819f06162b5c10d821d042e039411d807315b5006e1e186bf0da62b4c37285710c7e2bcc00f400b801219f4001883d000e0e3c411839b0ffa0dec012801b0c8a18fc0058b0b0372007c56981950065007e3c6801f05fe08e431c8ad6803f007c3c78ad9006100ce35c85610b16049a018c8a710fe03945cd401f861612d4453400b803e001c1bd8003107a0e3c411839b0ffa0024012801b0c7e191435c83d10cfa002c169832908e206dc15283cd0ad21e743c680310616041c4538ab3047603a41b4403195b22b5c06284ca8017007c018800706f6000c41e838f10460e6c3fe8009004a006c31f864507a21b2423882fd0f1e2b6400583cd132a15a42ae887f0bae031428081f11091007e003837b000620f41c7882307361ff40048025003618fc32283d1173e00cc31d8471036e07b40ee808705a600e427486a50ca2007c24f40398b7228f40cf830b007e0acc04e4031800e000c41e838f10460e6c3fe8009004a006c31f86450c761ae41e885870dbe1944018803908e21a940db8a668073000c41e8007071e208c1cd87fd001200945cf83d100670ca419e80548063000c41e838f1046161c36f865107361ff41bd803105fa11943c78ad900fe214c07586fa806311c42e286a4804b000c41e8223063a008e328801f0491006e0048003107a24241e689fd1616002e001883d07a20a941d4847106520152004c0250016000c41e8007071e208c0458003107a047c0058007071e208c430801b0d92002403e80571061006e001883d023e002c0118007071e) (ReplayFast.packedGroup 5 0x3107a001443080070002047c02083808003001c2b68003107a00043e8800901e2001c00580c30842034c4bd800f10622cc414a82270c76087a005c003107a00043e8800901e2001403b87fd13f2001c430839d06ae0864113800f0622002c41886bf0582012c5788823070601ec03c8a1501de00344aa81d5012e251a006c8490456214c2c48aa9129e00dc3c4400b873a0b1c09f837517ee057414481d68013001400087d1000620f403b87fd13f2001c430899b04aa0c3418382f500820c4c2768831084215b418889f313ba1c1435682890eee1464073800a800f001c00087d1001215dc06d80d3001e030c0028861000620f44ac807d02ea214c418811f03d6058c1af82208013000c41e800510c2002408f83d1002900260038003107a00043e881f7000a218400488230aee01f44188175066100260048035000a00043e88003107a01dc3fe89f9073a0d5c10c800703ee21841c1826f05fa11d423582db07ca1ae460b868103bd002600280010fa2000c41e8077073a0d5c00381f710c2133c09c81431092187c070853d00fa214c2488577106214242958175090e04dc2734007800620f400087d103ee0014430839d0702108403b8357000e11d423582db07ca1ae400484cf0272050c30f853d0b9229140fa81830056042c05f8463001d0026001883d070200043e881f7073a001c23583e508ea0b6c00280770ffa27e421083570432218401a800910460e0c04a8c1704d61944119841f087212b430f400983ee269c206809f02fe07d41c385c913cd001e00280010fa2000c41e838100ee1ff44fc842110c20bf4003845b001200d4005c003107a0e741ab821904de09a41c18233014e208a004c2db05fa10841ce838106ae07dc09c81430a7a17240fa8183058a028c085802d0949001e00087d10842000c41e839d070207dc2378009000620f400087d108420e741c08357000a01dc0d3835f10c2001c1448014801307dc2a0813d099d001e176800500021f44001883d070201dc210839d06ae069c1af80871336028c09889dc800b00043e880070012001435c8003107a00043e8839d00160034418840d03c21044411845b08ba023442989f30c762e7c0a880f1001e034c07c81390182027c19d400d92f6002e0058009000a000c41e80010fa20e741c081e908420d5c00680f1044e020400788310022012c411401190621ff41ac808d069e214c11580f9034e04e41ae808300b90036001883d070200043e8839d08420d5c10c800b0ffa00241f280050d720034418840d0822103c411808904ae0e0c2b68021051a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2051553 : (runProg 6 (evenMask 217) (s2051553,get4 s2051553 0) p2051553).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h44 h50 h59 h64 h90 h122 h188
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u124 := (R u122 (R u121 (R u90 Z2976 90) 121) 122)
  have u126 := (R u122 (R u121 (R u90 Z2979 90) 121) 122)
  have u114 := (R u122 (R u121 (R u90 Z2981 90) 121) 122)
  have u106 := (R u122 (R u121 (R u90 Z2982 90) 121) 122)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3927 u50 50) u114 114)
  have u67 := (R (R Z3928 u50 50) u114 114)
  have u33 := (R (R Z4091 u50 50) u114 114)
  have u97 := (R (R Z4092 u50 50) u114 114)
  have u39 := (R (R Z4120 u50 50) u114 114)
  have u103 := (R (R Z4121 u50 50) u114 114)
  have u42 := (R (R (R Z4134 u50 50) u106 106) u114 114)
  have u60 := (R (R (R Z4155 u50 50) u114 114) u124 124)
  have u62 := (R (R (R Z4156 u50 50) u114 114) u126 126)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2051553 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3995,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u1 Z817 1),Z1569,Z2653⟩,⟨(R u71 Z320 71),Z1021,(R (R (R Z1762 u97 97) u106 106) u114 114),Z2863⟩,⟨Z531,Z1184,Z2054,(R (R Z3316 u124 124) u126 126)⟩,⟨Z700,Z1402,(R (R Z2378 u106 106) u126 126),Z3644⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4043,(R u65 Z62 65),(R u65 Z62 65)⟩,(R (R Z890 u26 26) u50 50),Z1591,Z2700⟩,⟨(R u71 Z362 71),(R Z1075 u69 69),Z1834,Z2907⟩,⟨(R (R Z572 u44 44) u140 140),Z1210,Z2170,Z3372⟩,⟨(R Z728 u143 143),Z1437,Z2411,Z3754⟩⟩,⟨⟨⟨Z160,Z4075,Z160,Z160⟩,(R Z940 u3 3),Z1614,(R u62 Z2767 62)⟩,⟨(R (R Z436 u89 89) u105 105),Z1107,(R u101 Z1891 101),(R u57 Z3116 57)⟩,⟨Z597,Z1231,Z2267,Z3449⟩,⟨Z768,(R u62 Z1504 62),Z2464,Z3868⟩⟩,⟨⟨⟨Z247,(R (R Z4154 u50 50) u114 114),Z247,Z247⟩,Z976,Z1647,Z2821⟩,⟨Z493,(R u7 Z1146 7),(R u101 Z1937 101),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z644,Z1358,(R u62 Z2332 62),Z3525⟩,⟨Z790,Z1540,(R u57 Z2506 57),Z3968⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4002,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u1 Z825 1),Z1578,Z2657⟩,⟨Z334,Z1028,(R (R (R Z1787 u3 3) u33 33) u39 39),(R (R Z2881 u64 64) u184 184)⟩,⟨(R Z541 u67 67),Z1193,(R u57 (R u42 Z2067 42) 57),Z3320⟩,⟨Z704,(R u60 Z1412 60),Z2383,Z3661⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4049,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u90 Z901 90),Z1597,(R u37 Z2712 37)⟩,⟨(R u71 Z366 71),Z1085,Z1850,Z2911⟩,⟨Z579,Z1217,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3385⟩,⟨(R u71 Z742 71),Z1452,(R Z2430 u103 103),Z3773⟩⟩,⟨⟨⟨Z178,(R (R Z4108 u50 50) u114 114),Z178,Z178⟩,Z945,(R (R Z1630 u64 64) u160 160),Z2783⟩,⟨Z451,Z1123,Z1905,(R u57 Z3124 57)⟩,⟨Z605,(R u57 Z1250 57),Z2276,Z3475⟩,⟨Z772,(R u62 Z1515 62),Z2473,Z3943⟩⟩,⟨⟨⟨Z287,Z4164,Z287,Z287⟩,(R Z993 u148 148),Z1651,(R Z2831 u39 39)⟩,⟨Z499,(R u71 Z1158 71),Z2011,(R (R Z3258 u123 123) u125 125)⟩,⟨Z652,(R (R Z1366 u59 59) u155 155),(R u62 Z2339 62),Z3555⟩,⟨Z796,Z1555,Z2606,Z3975⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z4011 u50 50) u114 114),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u65 Z840 65),Z1582,(R u60 Z2667 60)⟩,⟨(R u7 Z339 7),(R Z1047 u5 5),(R (R (R Z1813 u67 67) u97 97) u103 103),Z2887⟩,⟨Z548,Z1197,(R u57 Z2080 57),Z3324⟩,⟨(R u7 Z713 7),(R u90 Z1422 90),Z2392,Z3668⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4059 u50 50) u114 114),(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z913 u114 114),Z1603,(R Z2722 u181 181)⟩,⟨Z387,Z1094,Z1865,(R u57 Z2926 57)⟩,⟨Z587,Z1222,(R Z2218 u105 105),Z3413⟩,⟨(R u71 Z749 71),(R Z1472 u157 157),Z2437,Z3816⟩⟩,⟨⟨⟨Z182,Z4140,Z182,Z182⟩,Z954,Z1634,Z2806⟩,⟨Z467,Z1128,(R u37 Z1910 37),(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190)⟩,⟨(R Z621 u5 5),(R Z1256 u26 26),(R u37 Z2291 37),Z3498⟩,⟨Z777,(R u90 Z1527 90),Z2482,(R (R Z3954 u50 50) u114 114)⟩⟩,⟨⟨Z291,Z997,Z1656,Z2837⟩,⟨(R Z514 u3 3),(R u71 Z1167 71),Z2028,(R (R Z3263 u123 123) u125 125)⟩,⟨(R Z674 u142 142),(R (R Z1389 u89 89) u123 123),(R u62 Z2343 62),Z3608⟩,⟨Z800,Z1559,(R (R Z2618 u59 59) u179 179),Z3982⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4034,(R u1 Z41 1),(R u1 Z41 1)⟩,Z864,Z1586,Z2692⟩,⟨(R u7 Z343 7),Z1060,Z1819,Z2898⟩,⟨(R (R Z568 u44 44) u140 140),Z1202,(R (R (R (R u42 Z2138 42) u44 44) u58 58) u170 170),Z3351⟩,⟨(R u7 Z720 7),Z1428,(R Z2404 u39 39),Z3691⟩⟩,⟨⟨⟨Z155,Z4071,Z155,Z155⟩,Z922,Z1607,(R (R Z2748 u113 113) u125 125)⟩,⟨(R Z410 u137 137),(R Z1099 u150 150),Z1870,(R u62 (R u57 Z3106 57) 62)⟩,⟨Z593,Z1226,(R (R Z2222 u105 105) u123 123),Z3430⟩,⟨Z759,(R (R Z1496 u89 89) u125 125),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3824⟩⟩,⟨⟨⟨Z187,(R (R Z4147 u50 50) u114 114),Z187,Z187⟩,(R Z966 u67 67),Z1639,Z2811⟩,⟨(R u90 Z478 90),(R u7 Z1137 7),(R u101 Z1932 101),Z3211⟩,⟨Z631,Z1341,(R u101 Z2311 101),Z3505⟩,⟨Z782,(R u90 Z1532 90),Z2486,Z3961⟩⟩,⟨⟨(R u7 Z304 7),Z1006,(R u42 Z1727 42),(R Z2855 u103 103)⟩,⟨Z523,(R u71 Z1174 71),(R Z2034 u39 39),Z3310⟩,⟨Z685,(R (R Z1393 u89 89) u123 123),(R u62 Z2349 62),Z3633⟩,⟨Z804,Z1564,(R (R Z2644 u113 113) u123 123),Z3991⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3998,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u1 Z819 1),Z1571,Z2654⟩,⟨(R u71 Z321 71),Z1022,(R (R (R Z1763 u97 97) u106 106) u114 114),Z2869⟩,⟨Z535,Z1187,Z2056,Z3317⟩,⟨Z701,(R u60 Z1403 60),(R (R Z2380 u106 106) u126 126),Z3645⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4044 u50 50) u114 114),(R u65 Z63 65),(R u65 Z63 65)⟩,Z891,Z1592,(R u37 Z2703 37)⟩,⟨(R u71 Z363 71),Z1076,Z1837,Z2908⟩,⟨Z574,Z1212,Z2185,Z3380⟩,⟨(R u71 Z733 71),(R Z1445 u124 124),Z2414,Z3756⟩⟩,⟨⟨⟨Z161,Z4078,Z161,Z161⟩,(R Z942 u3 3),Z1620,(R u62 Z2768 62)⟩,⟨Z440,Z1109,(R u101 Z1892 101),(R u57 Z3117 57)⟩,⟨Z598,Z1233,(R (R Z2270 u106 106) u124 124),Z3469⟩,⟨Z769,(R u62 Z1509 62),Z2465,Z3939⟩⟩,⟨⟨⟨(R Z269 u5 5),(R (R Z4157 u50 50) u114 114),(R Z269 u5 5),(R Z269 u5 5)⟩,Z982,Z1648,Z2824⟩,⟨Z494,(R u7 Z1148 7),(R u101 Z1939 101),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R Z647 u69 69),(R (R Z1363 u59 59) u155 155),Z2333,Z3545⟩,⟨Z791,(R u90 Z1543 90),(R (R Z2511 u33 33) u50 50),Z3972⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4005,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u1 Z827 1),Z1579,(R u60 Z2664 60)⟩,⟨(R u7 Z335 7),Z1034,(R (R (R Z1788 u3 3) u33 33) u39 39),(R (R Z2884 u64 64) u184 184)⟩,⟨(R Z545 u67 67),Z1194,(R u57 (R u42 Z2070 42) 57),Z3321⟩,⟨Z705,(R u60 Z1413 60),Z2385,Z3663⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4050,(R u65 Z67 65),(R u65 Z67 65)⟩,Z902,Z1598,(R u37 Z2714 37)⟩,⟨(R u71 Z368 71),Z1087,Z1852,(R u57 Z2923 57)⟩,⟨Z581,Z1219,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3386⟩,⟨(R u71 Z745 71),(R Z1469 u157 157),(R Z2432 u103 103),Z3774⟩⟩,⟨⟨⟨Z179,Z4109,Z179,Z179⟩,Z947,(R (R Z1631 u64 64) u160 160),Z2795⟩,⟨(R u42 Z453 42),Z1124,(R u37 Z1906 37),(R u62 Z3166 62)⟩,⟨Z609,(R u57 Z1251 57),(R u37 Z2278 37),Z3488⟩,⟨Z774,(R u62 Z1516 62),Z2474,Z3944⟩⟩,⟨⟨Z288,(R Z994 u148 148),Z1653,(R Z2832 u39 39)⟩,⟨Z503,(R u71 Z1161 71),Z2022,(R (R Z3259 u123 123) u125 125)⟩,⟨Z656,Z1372,(R u42 Z2340 42),Z3560⟩,⟨Z797,Z1556,Z2613,Z3976⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4012,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u65 Z843 65),Z1583,Z2679⟩,⟨(R u7 Z340 7),Z1051,(R (R (R Z1814 u67 67) u97 97) u103 103),Z2888⟩,⟨Z551,Z1199,(R u42 Z2122 42),Z3325⟩,⟨(R u7 Z714 7),(R u90 Z1423 90),Z2394,Z3670⟩⟩,⟨⟨⟨Z87,Z4060,Z87,Z87⟩,Z917,Z1604,(R u101 Z2729 101)⟩,⟨(R u1 Z389 1),Z1095,Z1867,(R u57 Z2927 57)⟩,⟨Z588,Z1223,(R (R Z2219 u105 105) u123 123),Z3424⟩,⟨(R u71 Z751 71),(R Z1473 u157 157),Z2439,Z3820⟩⟩,⟨⟨⟨Z184,(R (R Z4141 u50 50) u114 114),Z184,Z184⟩,Z958,Z1636,Z2807⟩,⟨(R u90 Z469 90),Z1129,(R u37 Z1911 37),(R (R (R u62 (R Z3181 u58 58) 62) u64 64) u190 190)⟩,⟨(R Z625 u5 5),(R u122 (R u90 Z1329 90) 122),(R u37 Z2294 37),Z3500⟩,⟨Z778,Z1528,Z2483,Z3956⟩⟩,⟨⟨Z292,Z999,Z1657,Z2839⟩,⟨(R Z515 u3 3),(R u71 Z1169 71),Z2029,Z3298⟩,⟨Z679,(R (R Z1390 u89 89) u123 123),(R u62 Z2345 62),Z3610⟩,⟨Z801,Z1560,(R (R Z2619 u59 59) u179 179),Z3983⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4035,(R u1 Z43 1),(R u1 Z43 1)⟩,Z865,Z1588,(R (R Z2694 u114 114) u124 124)⟩,⟨(R u7 Z344 7),Z1064,Z1822,Z2901⟩,⟨(R (R Z569 u44 44) u140 140),Z1205,(R (R (R (R u42 Z2140 42) u44 44) u58 58) u170 170),Z3352⟩,⟨(R u7 Z722 7),(R u90 Z1431 90),(R Z2406 u39 39),Z3696⟩⟩,⟨⟨⟨Z156,Z4072,Z156,Z156⟩,Z926,Z1608,Z2753⟩,⟨(R u65 Z415 65),(R Z1100 u150 150),(R u37 Z1875 37),(R u62 (R u57 Z3110 57) 62)⟩,⟨Z594,Z1227,Z2254,Z3443⟩,⟨Z761,(R Z1497 u125 125),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3825⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4148,(R Z189 u67 67),(R Z189 u67 67)⟩,(R Z968 u67 67),Z1641,Z2813⟩,⟨(R u90 Z480 90),(R u7 Z1139 7),(R u101 Z1933 101),Z3226⟩,⟨Z635,Z1347,(R u101 Z2317 101),Z3506⟩,⟨Z785,Z1534,Z2487,Z3963⟩⟩,⟨⟨(R u7 Z305 7),Z1017,(R (R Z1735 u33 33) u50 50),(R Z2858 u103 103)⟩,⟨Z525,(R u71 Z1175 71),Z2051,(R (R Z3311 u124 124) u126 126)⟩,⟨Z688,Z1394,Z2359,Z3635⟩,⟨Z809,Z1565,(R (R Z2646 u113 113) u123 123),Z3992⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4000,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u1 Z821 1),Z1572,(R u60 Z2655 60)⟩,⟨(R u71 Z330 71),Z1023,Z1765,Z2875⟩,⟨Z538,Z1189,Z2057,Z3318⟩,⟨Z702,(R u60 Z1404 60),(R (R Z2381 u106 106) u126 126),Z3647⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4045,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u90 Z892 90),Z1594,(R u37 Z2706 37)⟩,⟨(R u71 Z364 71),Z1080,(R (R Z1843 u44 44) u164 164),Z2909⟩,⟨Z576,Z1213,Z2188,Z3382⟩,⟨(R u71 Z736 71),Z1447,Z2415,Z3757⟩⟩,⟨⟨⟨(R Z163 u3 3),Z4106,(R Z163 u3 3),(R Z163 u3 3)⟩,(R Z943 u3 3),(R (R Z1628 u64 64) u160 160),(R u62 Z2773 62)⟩,⟨Z441,Z1114,(R u101 Z1901 101),(R u57 Z3118 57)⟩,⟨Z599,Z1234,(R (R Z2273 u106 106) u124 124),Z3470⟩,⟨Z770,(R u62 Z1510 62),Z2470,Z3940⟩⟩,⟨⟨⟨Z284,Z4158,Z284,Z284⟩,(R Z991 u148 148),Z1649,(R Z2829 u39 39)⟩,⟨Z496,(R u7 Z1149 7),(R u101 Z1940 101),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R Z649 u69 69),(R (R Z1364 u59 59) u155 155),(R u62 (R u42 Z2335 42) 62),Z3546⟩,⟨Z794,Z1553,Z2594,Z3973⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4009,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u1 Z830 1),Z1580,(R u60 Z2665 60)⟩,⟨(R u7 Z336 7),Z1041,(R (R (R Z1791 u3 3) u33 33) u39 39),(R (R Z2885 u64 64) u184 184)⟩,⟨Z546,Z1195,(R u57 (R u42 Z2074 42) 57),Z3322⟩,⟨(R u7 Z707 7),(R u60 Z1414 60),Z2388,Z3665⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4057,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u90 Z904 90),Z1601,(R u37 Z2716 37)⟩,⟨(R u71 Z370 71),Z1089,Z1854,(R u57 Z2924 57)⟩,⟨Z582,Z1220,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3388⟩,⟨(R u71 Z746 71),(R Z1470 u157 157),(R Z2434 u103 103),Z3811⟩⟩,⟨⟨⟨Z180,Z4110,Z180,Z180⟩,Z948,(R (R Z1632 u64 64) u160 160),(R (R Z2800 u114 114) u126 126)⟩,⟨(R u42 Z455 42),Z1126,(R u37 Z1907 37),(R u62 Z3178 62)⟩,⟨Z615,(R u57 Z1253 57),(R u37 Z2281 37),Z3495⟩,⟨Z775,(R u62 Z1520 62),Z2475,Z3945⟩⟩,⟨⟨Z289,(R Z995 u148 148),Z1654,Z2833⟩,⟨Z509,(R u71 Z1163 71),Z2025,(R (R Z3260 u123 123) u125 125)⟩,⟨Z664,Z1384,(R u62 (R u42 Z2341 42) 62),Z3599⟩,⟨Z798,Z1557,(R (R Z2615 u59 59) u179 179),Z3979⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4013,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u65 Z849 65),Z1584,Z2680⟩,⟨(R u7 Z341 7),Z1054,(R (R (R Z1817 u67 67) u97 97) u103 103),Z2889⟩,⟨Z557,Z1200,(R u42 Z2124 42),Z3327⟩,⟨(R u7 Z716 7),Z1425,Z2398,Z3689⟩⟩,⟨⟨⟨Z141,Z4064,Z141,Z141⟩,Z918,Z1605,(R u101 Z2736 101)⟩,⟨(R u1 Z396 1),(R Z1097 u150 150),Z1868,(R u57 Z2928 57)⟩,⟨Z591,Z1224,(R (R Z2220 u105 105) u123 123),Z3425⟩,⟨Z754,Z1487,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3821⟩⟩,⟨⟨⟨Z185,Z4143,Z185,Z185⟩,Z961,Z1637,Z2808⟩,⟨(R u90 Z472 90),(R u7 Z1132 7),(R u37 Z1913 37),(R (R u62 (R Z3183 u58 58) 62) u190 190)⟩,⟨Z626,(R u122 (R u90 Z1330 90) 122),(R Z2299 u173 173),Z3501⟩,⟨Z779,Z1529,Z2484,Z3959⟩⟩,⟨⟨Z293,Z1002,Z1658,Z2841⟩,⟨(R Z519 u3 3),(R u71 Z1171 71),Z2031,Z3299⟩,⟨Z680,(R (R Z1391 u89 89) u123 123),(R u62 (R u42 Z2346 42) 62),Z3613⟩,⟨Z802,Z1562,(R (R Z2641 u113 113) u123 123),Z3984⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4038,(R u1 Z44 1),(R u1 Z44 1)⟩,Z876,Z1589,(R (R Z2697 u114 114) u124 124)⟩,⟨(R Z360 u136 136),Z1067,Z1825,Z2902⟩,⟨(R (R Z570 u44 44) u140 140),Z1206,(R (R (R (R u42 Z2141 42) u44 44) u58 58) u170 170),Z3353⟩,⟨(R u7 Z723 7),(R u90 Z1432 90),(R Z2408 u39 39),Z3750⟩⟩,⟨⟨⟨Z157,(R (R Z4073 u50 50) u114 114),Z157,Z157⟩,Z932,Z1609,(R u62 Z2755 62)⟩,⟨(R u65 Z418 65),(R Z1101 u150 150),(R u37 Z1885 37),(R u62 (R u57 Z3111 57) 62)⟩,⟨Z595,Z1228,Z2256,Z3445⟩,⟨Z764,(R (R Z1498 u89 89) u125 125),Z2462,Z3854⟩⟩,⟨⟨⟨(R Z190 u67 67),Z4152,(R Z190 u67 67),(R Z190 u67 67)⟩,Z970,Z1642,Z2815⟩,⟨(R u90 Z483 90),(R u7 Z1143 7),(R u101 Z1934 101),Z3231⟩,⟨Z637,Z1353,Z2329,Z3521⟩,⟨Z787,(R u90 Z1537 90),(R u57 Z2499 57),Z3964⟩⟩,⟨⟨(R u7 Z314 7),Z1018,Z1751,Z2859⟩,⟨Z526,Z1182,Z2052,(R (R Z3312 u124 124) u126 126)⟩,⟨Z689,Z1399,Z2370,Z3639⟩,⟨Z811,Z1566,Z2647,(R (R Z3993 u50 50) u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z4001,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,(R u1 Z823 1),Z1577,(R u60 Z2656 60)⟩,⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1025,Z1773,(R (R Z2880 u64 64) u184 184)⟩,⟨(R Z540 u67 67),Z1191,(R Z2059 u103 103),Z3319⟩,⟨Z703,Z1411,Z2382,Z3651⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4046,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u90 Z895 90),Z1595,(R u37 Z2710 37)⟩,⟨(R u71 Z365 71),Z1083,(R (R Z1844 u44 44) u164 164),Z2910⟩,⟨Z577,Z1215,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3384⟩,⟨(R u71 Z739 71),Z1450,Z2418,Z3769⟩⟩,⟨⟨⟨(R Z164 u3 3),Z4107,(R Z164 u3 3),(R Z164 u3 3)⟩,Z944,(R (R Z1629 u64 64) u160 160),(R Z2776 u50 50)⟩,⟨(R u42 Z444 42),Z1121,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u57 Z3123 57)⟩,⟨Z602,(R u57 Z1248 57),(R (R Z2275 u106 106) u124 124),Z3472⟩,⟨Z771,Z1514,Z2472,Z3941⟩⟩,⟨⟨⟨Z285,Z4161,Z285,Z285⟩,(R Z992 u148 148),Z1650,(R Z2830 u39 39)⟩,⟨Z497,(R Z1151 u151 151),Z1957,Z3257⟩,⟨(R Z651 u69 69),(R (R Z1365 u59 59) u155 155),(R u42 Z2336 42),Z3550⟩,⟨Z795,Z1554,Z2600,(R (R Z3974 u50 50) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z4010,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,(R Z833 u145 145),Z1581,Z2666⟩,⟨(R u7 Z338 7),(R Z1046 u5 5),Z1799,Z2886⟩,⟨Z547,Z1196,(R u57 Z2076 57),Z3323⟩,⟨(R u7 Z710 7),(R u90 Z1421 90),Z2389,Z3666⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4058,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u90 Z907 90),Z1602,(R u37 Z2719 37)⟩,⟨Z386,Z1091,Z1861,(R u57 Z2925 57)⟩,⟨Z583,Z1221,(R (R Z2217 u105 105) u123 123),Z3390⟩,⟨(R u71 Z748 71),(R Z1471 u157 157),Z2435,Z3813⟩⟩,⟨⟨⟨Z181,Z4113,Z181,Z181⟩,Z952,Z1633,(R (R Z2804 u114 114) u126 126)⟩,⟨(R Z461 u26 26),Z1127,(R u37 Z1908 37),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190)⟩,⟨Z618,(R u57 Z1254 57),(R u37 Z2285 37),Z3496⟩,⟨Z776,(R Z1521 u26 26),Z2476,Z3948⟩⟩,⟨⟨Z290,(R Z996 u148 148),Z1655,Z2834⟩,⟨Z512,(R u71 Z1165 71),Z2026,(R Z3262 u123 123)⟩,⟨Z668,(R Z1388 u89 89),(R u42 Z2342 42),Z3606⟩,⟨Z799,Z1558,(R (R Z2616 u59 59) u179 179),Z3980⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4016,(R u1 Z40 1),(R u1 Z40 1)⟩,(R (R Z859 u89 89) u113 113),Z1585,Z2683⟩,⟨(R u7 Z342 7),Z1058,Z1818,Z2894⟩,⟨Z558,Z1201,(R u42 Z2126 42),Z3328⟩,⟨(R u7 Z719 7),Z1426,Z2401,Z3690⟩⟩,⟨⟨⟨Z153,Z4067,Z153,Z153⟩,Z919,Z1606,(R u101 Z2742 101)⟩,⟨(R u1 Z398 1),(R Z1098 u150 150),Z1869,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z592,Z1225,(R Z2221 u123 123),Z3427⟩,⟨Z758,(R (R Z1495 u89 89) u125 125),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3823⟩⟩,⟨⟨⟨Z186,Z4146,Z186,Z186⟩,(R Z964 u67 67),Z1638,Z2810⟩,⟨Z477,(R u7 Z1135 7),(R u37 Z1915 37),(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190)⟩,⟨Z628,(R u90 (R Z1335 u89 89) 90),(R u101 Z2304 101),Z3503⟩,⟨Z780,(R u90 Z1531 90),Z2485,Z3960⟩⟩,⟨⟨(R Z296 u69 69),Z1004,Z1712,Z2843⟩,⟨Z522,(R u71 Z1172 71),(R Z2033 u39 39),Z3300⟩,⟨Z682,(R Z1392 u123 123),(R u62 (R u42 Z2348 42) 62),Z3632⟩,⟨Z803,Z1563,(R (R Z2642 u113 113) u123 123),Z3987⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4042,(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R Z889 u26 26) u50 50),Z1590,(R (R Z2699 u114 114) u124 124)⟩,⟨(R u71 Z361 71),(R Z1072 u69 69),Z1831,Z2906⟩,⟨(R (R Z571 u44 44) u140 140),Z1209,(R (R (R (R u42 Z2143 42) u44 44) u58 58) u170 170),Z3359⟩,⟨(R u7 Z725 7),(R u90 Z1434 90),Z2409,Z3752⟩⟩,⟨⟨⟨Z158,Z4074,Z158,Z158⟩,Z935,Z1612,(R u62 Z2762 62)⟩,⟨(R u65 Z424 65),Z1103,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u62 (R u57 Z3112 57) 62)⟩,⟨Z596,Z1230,Z2258,Z3446⟩,⟨Z765,Z1500,Z2463,Z3866⟩⟩,⟨⟨⟨(R Z191 u67 67),(R (R Z4153 u50 50) u114 114),(R Z191 u67 67),(R Z191 u67 67)⟩,Z973,Z1645,Z2817⟩,⟨(R Z488 u106 106),(R u7 Z1145 7),(R u101 Z1936 101),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z641,Z1355,(R u42 Z2330 42),Z3524⟩,⟨Z788,(R u90 Z1538 90),(R u57 Z2503 57),Z3965⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1020,(R (R (R Z1759 u97 97) u106 106) u114 114),Z2862⟩,⟨Z529,Z1183,Z2053,(R (R Z3313 u124 124) u126 126)⟩,⟨Z699,(R u60 Z1401 60),(R (R Z2376 u106 106) u126 126),Z3641⟩,⟨(R u1 Z814 1),Z1568,(R u60 Z2652 60),Z3994⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2051553 ok2051553)
