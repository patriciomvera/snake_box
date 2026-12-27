import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2478474 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 69823216705591) (lf 17114783975) (lf 125359358771296)) (node (lf 117108257235077) (lf 12396716465226540220432) (lf 3359031) (lf 117108257235077)) (node (lf 29140078370853) (lf 9371954918371161129118) (lf 17046757502) (lf 29140078370853)) (node (lf 132503030849705) (lf 16040943787) (lf 102266795671606) (lf 132503030849705))) (node (node (lf 188423) (lf 581699) (lf 17114816731) (lf 139654083887216)) (node (lf 100615985504407) (lf 121510330671253) (lf 3375457) (lf 100615985504407)) (node (lf 8412526040113757855906) (lf 1876069) (lf 117658213859356) (lf 8412526040113757855906)) (node (lf 12282388627) (lf 139104396091597) (lf 131953878499386) (lf 12282388627))) (node (node (lf 24740957921293) (lf 15637979273) (lf 1148553160883421374) (lf 24740957921293)) (node (lf 32437673631771) (lf 14967087323) (lf 3449251) (lf 32437673631771)) (node (lf 1384489) (lf 8781695141208057757862) (lf 125355600674856) (lf 1384489)) (node (lf 135802505322663) (lf 9372026984762097385646) (lf 14362894422) (lf 135802505322663))) (node (node (lf 14027071633) (lf 1053962173398220994) (lf 3408153) (lf 14027071633)) (node (lf 106113677910173) (lf 139103322218653) (lf 11543830572) (lf 106113677910173)) (node (lf 32438613270563) (lf 136905372803301) (lf 139649520484396) (lf 32438613270563)) (node (lf 12953542829) (lf 2056403) (lf 2031695) (lf 12953542829)))) (node (node (node (lf 1597573) (lf 69823216672799) (lf 16577781943) (lf 139653010145376)) (node (lf 117110136348821) (lf 16175079633) (lf 3506487) (lf 117110136348821)) (node (lf 55528894341157) (lf 106390194929471083827036192) (lf 13087473688) (lf 55528894341157)) (node (lf 132503030833297) (lf 68727060930661) (lf 125356540198966) (lf 132503030833297))) (node (node (lf 1237127) (lf 1859779) (lf 139105067180253) (lf 1237127)) (node (lf 118209782210711) (lf 990909030104334484) (lf 3514795) (lf 118209782210711)) (node (lf 1368103) (lf 130307766132901) (lf 138548935098396) (lf 1368103)) (node (lf 1387139475112755220) (lf 130307497500845) (lf 1597632) (lf 1387139475112755220))) (node (node (lf 1187975) (lf 1044949476048404616) (lf 70926889525345) (lf 1187975)) (node (lf 981871590655615122) (lf 14967070931) (lf 3416479) (lf 981871590655615122)) (node (lf 89464347826477860678565896) (lf 62129454243941) (lf 138549740404776) (lf 89464347826477860678565896)) (node (lf 1107989974220161174) (lf 111225898279995991999184944) (lf 2031683) (lf 1107989974220161174))) (node (node (lf 7748434236364146507923) (lf 15906480325) (lf 3391773) (lf 7748434236364146507923)) (node (lf 106113677893777) (lf 9298167940976811278492) (lf 1572999) (lf 106113677893777)) (node (lf 1417261) (lf 136904835899561) (lf 13087703092) (lf 1417261)) (node (lf 12953493677) (lf 1728691) (lf 17046683727) (lf 12953493677)))) (node (node (node (lf 1597587) (lf 140200686117047) (lf 2040054) (lf 138553766936676)) (node (lf 7822230220957885309074) (lf 14430150867) (lf 3342663) (lf 7822230220957885309074)) (node (lf 125906229436579) (lf 123709957996704) (lf 131951596797976) (lf 125906229436579)) (node (lf 132504104607889) (lf 68726792429613) (lf 139650191573046) (lf 132504104607889))) (node (node (lf 22541666164741) (lf 15369543813) (lf 1720445434923434078) (lf 22541666164741)) (node (lf 1253401) (lf 12617996333166656798742) (lf 3457383) (lf 1253401)) (node (lf 56628003282983) (lf 1044961022799544484) (lf 100066832859176) (lf 56628003282983)) (node (lf 1396149973103861798) (lf 62129856929895) (lf 14362869846) (lf 1396149973103861798))) (node (node (lf 1302663) (lf 12175328519692063703106) (lf 3252619) (lf 1302663)) (node (lf 10805829783) (lf 68725987057693) (lf 3383707) (lf 10805829783)) (node (lf 128104984289447) (lf 132506789404901) (lf 12886310956) (lf 128104984289447)) (node (lf 31339772813337) (lf 1085498367919587536) (lf 14228774996) (lf 31339772813337))) (node (node (lf 29139004497941) (lf 909391) (lf 3457321) (lf 29139004497941)) (node (lf 8264866511433774596240) (lf 53332690001951) (lf 15033491552) (lf 8264866511433774596240)) (node (lf 11879702695) (lf 16175145129) (lf 117659824472116) (lf 11879702695)) (node (lf 16980123805) (lf 1024053) (lf 16644735060) (lf 16980123805)))) (node (node (node (lf 11074084997) (lf 140200551866551) (lf 16980599019) (lf 138553901154406)) (node (lf 47830433718291) (lf 14430134419) (lf 3359063) (lf 47830433718291)) (node (lf 125906229502117) (lf 15369789603) (lf 92369446043676) (lf 125906229502117)) (node (lf 12148170915) (lf 130307900350637) (lf 116560715481146) (lf 12148170915))) (node (node (lf 92919001391241) (lf 1630279) (lf 1720444884026638398) (lf 92919001391241)) (node (lf 88520954929289) (lf 1108003719927611542) (lf 3408241) (lf 88520954929289)) (node (lf 127005875314855) (lf 1612349146718330950) (lf 13892911144) (lf 127005875314855)) (node (lf 1396149973036613654) (lf 140203907735727) (lf 16107700336) (lf 1396149973036613654))) (node (node (lf 927837191354318982) (lf 1925325) (lf 3211535) (lf 927837191354318982)) (node (lf 14966579351) (lf 121510733455517) (lf 3506559) (lf 14966579351)) (node (lf 1044931881915957384) (lf 16175145191) (lf 125355869110316) (lf 1044931881915957384)) (node (lf 172627486793770) (lf 2023651) (lf 15302516836) (lf 172627486793770))) (node (node (lf 117108525670547) (lf 1958095) (lf 3391797) (lf 117108525670547)) (node (lf 12013838499) (lf 140202699612375) (lf 2031623) (lf 12013838499)) (node (lf 8781505959783715651750) (lf 16846266603) (lf 131953475846196) (lf 8781505959783715651750)) (node (lf 16979959965) (lf 17114800375) (lf 131955757547606) (lf 16979959965))))) (node (node (node (node (lf 1106053) (lf 69823216705583) (lf 17114783959) (lf 131956428636256)) (node (lf 117110136316053) (lf 15101206733) (lf 3408183) (lf 117110136316053)) (node (lf 24741763391493) (lf 1843297) (lf 98966247473176) (lf 24741763391493)) (node (lf 132504104607919) (lf 9224444023324234498218) (lf 12886392886) (lf 132504104607919))) (node (node (lf 319495) (lf 1614019) (lf 17114816699) (lf 16913465468)) (node (lf 118209782161559) (lf 120960574963908) (lf 3408225) (lf 118209782161559)) (node (lf 8412490009117514285188) (lf 130307766132963) (lf 125354795368476) (lf 8412490009117514285188)) (node (lf 12550824099) (lf 132507057627309) (lf 16644522042) (lf 12550824099))) (node (node (lf 24740957888517) (lf 15638077577) (lf 70927023841393) (lf 24740957888517)) (node (lf 32437539397651) (lf 14832853203) (lf 3219847) (lf 32437539397651)) (node (lf 89464347826477860678582308) (lf 9076843046387410583718) (lf 126455112319016) (lf 89464347826477860678582308)) (node (lf 135801968320663) (lf 1974385) (lf 15033983072) (lf 135801968320663))) (node (node (lf 14027202705) (lf 7315529805) (lf 3424537) (lf 14027202705)) (node (lf 106113677910169) (lf 139103053717709) (lf 12080701492) (lf 106113677910169)) (node (lf 837765199746654370) (lf 16175145189) (lf 100067638165556) (lf 837765199746654370)) (node (lf 16980123835) (lf 2056371) (lf 2031823) (lf 16980123835)))) (node (node (node (lf 1204359) (lf 106115691405495) (lf 16577650871) (lf 126459138850916)) (node (lf 117110136283269) (lf 15101206673) (lf 3522871) (lf 117110136283269)) (node (lf 99517145063587) (lf 106390194929469984315408416) (lf 13892780056) (lf 99517145063587)) (node (lf 106114751733905) (lf 62129722662957) (lf 131953610063926) (lf 106114751733905))) (node (node (lf 1368199) (lf 15369609413) (lf 16980484317) (lf 1368199)) (node (lf 6715326495144419672198) (lf 120960574849172) (lf 3539297) (lf 6715326495144419672198)) (node (lf 30239321546787) (lf 128108474179749) (lf 139648446742556) (lf 30239321546787)) (node (lf 99517816152213) (lf 9298240007368015970476) (lf 1572943) (lf 99517816152213))) (node (node (lf 1302673) (lf 127556637982856) (lf 3187075) (lf 1302673)) (node (lf 1286173) (lf 9224371956933029675162) (lf 3473789) (lf 1286173)) (node (lf 97318121824421) (lf 57731273498665) (lf 139649252048936) (lf 97318121824421)) (node (lf 1107986125593821334) (lf 111225898279995991730552880) (lf 2031811) (lf 1107986125593821334))) (node (node (lf 1220629) (lf 15906611405) (lf 3359011) (lf 1220629)) (node (lf 106113677861009) (lf 1826911) (lf 1597575) (lf 106113677861009)) (node (lf 11068532859376786243596) (lf 15638241449) (lf 12080242740) (lf 11068532859376786243596)) (node (lf 12953493661) (lf 1126035161941164210) (lf 123159530176596) (lf 12953493661)))) (node (node (node (lf 1597603) (lf 140200686117039) (lf 16712122600) (lf 139653278580836)) (node (lf 7822230220957885309060) (lf 14698586323) (lf 3162443) (lf 7822230220957885309060)) (node (lf 99517145063557) (lf 123709823778976) (lf 16644243480) (lf 99517145063557)) (node (lf 7084346957107568115856) (lf 132507057873125) (lf 12886425658) (lf 7084346957107568115856))) (node (node (lf 22541666230281) (lf 125908377247941) (lf 1720445434923434046) (lf 22541666230281)) (node (lf 84628054252200188107210772) (lf 1108007568553951430) (lf 3506535) (lf 84628054252200188107210772)) (node (lf 56628540153895) (lf 1062975421309026468) (lf 102265856147496) (lf 56628540153895)) (node (lf 1396149973103861782) (lf 69826572574823) (lf 15033958496) (lf 1396149973103861782))) (node (node (lf 1433735) (lf 1695949) (lf 3350935) (lf 1433735)) (node (lf 14966595743) (lf 123709890978005) (lf 3408255) (lf 14966595743)) (node (lf 792726454291169416) (lf 136904835916005) (lf 13087637548) (lf 792726454291169416)) (node (lf 31339772715033) (lf 1085498367650955440) (lf 14362992726) (lf 31339772715033))) (node (node (lf 99516071190675) (lf 1712335) (lf 3522857) (lf 99516071190675)) (node (lf 1335331) (lf 69825498701855) (lf 15301927012) (lf 1335331)) (node (lf 12819226795) (lf 16712016041) (lf 123157382692916) (lf 12819226795)) (node (lf 12148121757) (lf 827477) (lf 138552693194836) (lf 12148121757)))) (node (node (node (lf 13221568645) (lf 140200551833759) (lf 16980599003) (lf 139653412798566)) (node (lf 47830836387863) (lf 14698569875) (lf 3424599) (lf 47830836387863)) (node (lf 125905692565637) (lf 15772475619) (lf 100066027552796) (lf 125905692565637)) (node (lf 12148170899) (lf 139104396091621) (lf 117660227125306) (lf 12148170899))) (node (node (lf 11342585993) (lf 12027664488512300269574) (lf 1148555360443678910) (lf 11342585993)) (node (lf 84122707067016) (lf 1108007568553853078) (lf 3457393) (lf 84122707067016)) (node (lf 8486285992611741450374) (lf 1612349146718330918) (lf 116559507521576) (lf 8486285992611741450374)) (node (lf 105015642841255) (lf 9372026984762366017742) (lf 2031808) (lf 105015642841255))) (node (node (lf 1187857) (lf 1925327) (lf 3244303) (lf 1187857)) (node (lf 14966841503) (lf 123709890928845) (lf 3539327) (lf 14966841503)) (node (lf 1044931881915941000) (lf 16712016103) (lf 131952938975276) (lf 1044931881915941000)) (node (lf 172627486793754) (lf 2023635) (lf 15436734566) (lf 172627486793754))) (node (node (lf 117110136283283) (lf 1712209) (lf 3473717) (lf 117110136283283)) (node (lf 8338730055520019054755) (lf 140202699612319) (lf 2031751) (lf 8338730055520019054755)) (node (lf 1450033) (lf 15906726059) (lf 16644472884) (lf 1450033)) (node (lf 1135009372759752860) (lf 16712130791) (lf 16644751446) (lf 1135009372759752860))))) (node (node (node (node (lf 1204357) (lf 69823216705567) (lf 17114783927) (lf 16644833376)) (node (lf 99516339626117) (lf 16174948557) (lf 3424567) (lf 99516339626117)) (node (lf 55528357437477) (lf 106389051217826615441096736) (lf 102264782405656) (lf 55528357437477)) (node (lf 106114751766697) (lf 1941613) (lf 13893025846) (lf 106114751766697))) (node (node (lf 581639) (lf 1630403) (lf 2072701) (lf 17047683198)) (node (lf 100615985488019) (lf 120960574963860) (lf 3440993) (lf 100615985488019)) (node (lf 8412526040113556504708) (lf 130307497681061) (lf 131951865233436) (lf 8412526040113556504708)) (node (lf 12550824083) (lf 139104127590605) (lf 138550948364346) (lf 12550824083))) (node (node (lf 42334217805837) (lf 127557309087940) (lf 70927023841377) (lf 42334217805837)) (node (lf 50031738724379) (lf 16846135515) (lf 3375485) (lf 50031738724379)) (node (lf 89464347826474012186542088) (lf 9076870068535266164902) (lf 131952670539816) (lf 89464347826474012186542088)) (node (lf 855784546461073558) (lf 62129856946257) (lf 15302418532) (lf 855784546461073558))) (node (node (lf 10134659219) (lf 14027432133) (lf 3490073) (lf 10134659219)) (node (lf 123708011454623) (lf 121510330736797) (lf 12214919222) (lf 123708011454623)) (node (lf 1053937981860438178) (lf 132506789388457) (lf 102266661453876) (lf 1053937981860438178)) (node (lf 12550840493) (lf 1859795) (lf 16912449615) (lf 12550840493)))) (node (node (node (lf 1335431) (lf 106115691372719) (lf 16712122600) (lf 131956697071716)) (node (lf 6641530511650192507012) (lf 16174948497) (lf 3522875) (lf 6641530511650192507012)) (node (lf 125905424130211) (lf 123710025212113) (lf 123155503644696) (lf 125905424130211)) (node (lf 132504104607913) (lf 68727060930605) (lf 16644489270) (lf 132504104607913))) (node (node (lf 1630343) (lf 15369674949) (lf 139105000063196) (lf 1630343)) (node (lf 7895918115861830975622) (lf 1761367) (lf 3359079) (lf 7895918115861830975622)) (node (lf 56627600613411) (lf 1062977070778040516) (lf 94569274638376) (lf 56627600613411)) (node (lf 99517749035156) (lf 9298226494919463764140) (lf 1695936) (lf 99517749035156))) (node (node (lf 1433745) (lf 127557309087880) (lf 3195139) (lf 1433745)) (node (lf 10478164982626875818004) (lf 1810525) (lf 3506557) (lf 10478164982626875818004)) (node (lf 92919941079177) (lf 62129454243881) (lf 98967589650476) (lf 92919941079177)) (node (lf 1107989974220062870) (lf 111225898279994892218925104) (lf 17046683715) (lf 1107989974220062870))) (node (node (lf 15944596496403) (lf 663631) (lf 3375401) (lf 15944596496403)) (node (lf 123708011454617) (lf 53332690034775) (lf 1695879) (lf 123708011454617)) (node (lf 15906218155) (lf 16712081641) (lf 13893009460) (lf 15906218155)) (node (lf 16980123829) (lf 1024101) (lf 125358553464916) (lf 16980123829)))) (node (node (node (lf 873787397950718084) (lf 140200686117023) (lf 2040040) (lf 131956831289446)) (node (lf 1237015) (lf 14295916691) (lf 3195211) (lf 1237015)) (node (lf 125906229469349) (lf 15504023779) (lf 138548666662936) (lf 125906229469349)) (node (lf 8855234388183685070992) (lf 139104396091627) (lf 13087752250) (lf 8855234388183685070992))) (node (node (lf 92918464454789) (lf 125908377182341) (lf 1720445434923302974) (lf 92918464454789)) (node (lf 84628054252200188107210760) (lf 999917328870719638) (lf 3539303) (lf 84628054252200188107210760)) (node (lf 100616656707747) (lf 1062977070777794724) (lf 12886278184) (lf 100616656707747)) (node (lf 1396146674501730326) (lf 62129856897071) (lf 15302393956) (lf 1396146674501730326))) (node (node (lf 1433759) (lf 1679555) (lf 3482023) (lf 1433759)) (node (lf 10671579287) (lf 139103322218715) (lf 3441023) (lf 10671579287)) (node (lf 1044931881915957412) (lf 15638257893) (lf 116559775957036) (lf 1044931881915957412)) (node (lf 31339638497305) (lf 1085497268139327664) (lf 15034081376) (lf 31339638497305))) (node (node (lf 117108257235091) (lf 1695943) (lf 3522861) (lf 117108257235091)) (node (lf 1306066984232058915) (lf 123710025195679) (lf 15436144742) (lf 1306066984232058915)) (node (lf 16040452267) (lf 7449976939) (lf 125356405981236) (lf 16040452267)) (node (lf 16980025517) (lf 827445) (lf 139652204838996) (lf 16980025517)))) (node (node (node (lf 11074183301) (lf 12953575601) (lf 16980598971) (lf 16644964464)) (node (lf 47832447000599) (lf 1744981) (lf 3490135) (lf 47832447000599)) (node (lf 125906229436549) (lf 15504007331) (lf 12886179868) (lf 125906229436549)) (node (lf 12550856883) (lf 132507057823949) (lf 125356808634426) (lf 12550856883))) (node (node (lf 11342651529) (lf 15503909063) (lf 1148555360443547838) (lf 11342651529)) (node (lf 87971199107208) (lf 53332287348761) (lf 3482023) (lf 87971199107208)) (node (lf 8486322024707362447494) (lf 1612349146650951718) (lf 117659019165736) (lf 8486322024707362447494)) (node (lf 100617327796375) (lf 8855513644349823500462) (lf 16913006716) (lf 100617327796375))) (node (node (lf 10805715081) (lf 1794243) (lf 3326223) (lf 10805715081)) (node (lf 53328528777241) (lf 139103322218709) (lf 10201653272) (lf 53328528777241)) (node (lf 1400875) (lf 136904835915945) (lf 16644407340) (lf 1400875)) (node (lf 9224227823600260169882) (lf 2023603) (lf 16107044943) (lf 9224227823600260169882))) (node (node (lf 117108525703317) (lf 62128917192781) (lf 3506485) (lf 117108525703317)) (node (lf 1351717) (lf 140202699579551) (lf 16912539772) (lf 1351717)) (node (lf 62125695672361) (lf 16040943843) (lf 138550545711156) (lf 62125695672361)) (node (lf 1564735) (lf 16712130775) (lf 138552827412566) (lf 1564735))))) (node (node (node (node (lf 1335429) (lf 69823216672815) (lf 16577781975) (lf 138553498501216)) (node (lf 117108525670533) (lf 132505178579089) (lf 3473719) (lf 117108525670533)) (node (lf 29140078338053) (lf 106390194929471084095537184) (lf 12886147096) (lf 29140078338053)) (node (lf 132504104607917) (lf 62129722712109) (lf 123157516910646) (lf 132504104607917))) (node (node (lf 1122439) (lf 1728707) (lf 1711438235534458972) (lf 139654889193596)) (node (lf 118209782145171) (lf 117112082825364) (lf 3490145) (lf 118209782145171)) (node (lf 8412526040113757855876) (lf 130307766132933) (lf 16644276252) (lf 8412526040113757855876)) (node (lf 1482805) (lf 139104127590573) (lf 139650460008506) (lf 1482805))) (node (node (lf 9961593105864873607174) (lf 114362498449544) (lf 70927023743073) (lf 9961593105864873607174)) (node (lf 120407194820755) (lf 14832853147) (lf 3391869) (lf 120407194820755)) (node (lf 89464347826477860678582280) (lf 1908841) (lf 16644374568) (lf 89464347826477860678582280)) (node (lf 1107989974220161190) (lf 111225898279995991999184976) (lf 16107724912) (lf 1107989974220161190))) (node (node (lf 12013707411) (lf 15906513101) (lf 3522841) (lf 12013707411)) (node (lf 106113677893785) (lf 139103053717661) (lf 12483354682) (lf 106113677893785)) (node (lf 1053944578930204834) (lf 16712016101) (lf 12886376500) (lf 1053944578930204834)) (node (lf 16980074677) (lf 1859763) (lf 16913129596) (lf 16980074677)))) (node (node (node (lf 1335443) (lf 106115691372703) (lf 16712122600) (lf 16644866148)) (node (lf 7822122132367603810436) (lf 8855446076609906966672) (lf 3547567) (lf 7822122132367603810436)) (node (lf 125905692565667) (lf 123709958095056) (lf 125354526933016) (lf 125905692565667)) (node (lf 132503030800529) (lf 62129722466349) (lf 138550679928886) (lf 132503030800529))) (node (node (lf 1122313) (lf 14295801989) (lf 2089087) (lf 1122313)) (node (lf 7896026205551489900678) (lf 1540282755513507862) (lf 3424615) (lf 7896026205551489900678)) (node (lf 30239724216359) (lf 1062977070778040484) (lf 98967321215016) (lf 30239724216359)) (node (lf 1499191) (lf 1957999) (lf 14228652116) (lf 1499191))) (node (node (lf 1695889) (lf 127557309071496) (lf 3227907) (lf 1695889)) (node (lf 10478164982626875768844) (lf 53332555816989) (lf 3359103) (lf 10478164982626875768844)) (node (lf 97318121824393) (lf 62129454227497) (lf 100067101294636) (lf 97318121824393)) (node (lf 31339772813353) (lf 132507192107217) (lf 17047249022) (lf 31339772813353))) (node (node (lf 15944596496389) (lf 647239) (lf 3408169) (lf 15944596496389)) (node (lf 123708011454609) (lf 69825498701911) (lf 14362402902) (lf 123708011454609)) (node (lf 15906218149) (lf 136905372803241) (lf 116560312827956) (lf 15906218149)) (node (lf 16980123821) (lf 1024085) (lf 131955623329876) (lf 16980123821)))) (node (node (node (lf 10000343173) (lf 105015911309487) (lf 17114833147) (lf 16644882534)) (node (lf 30238247673875) (lf 14698602707) (lf 3178833) (lf 30238247673875)) (node (lf 125905424130181) (lf 15772459235) (lf 139648178307096) (lf 125905424130181)) (node (lf 12282405043) (lf 139104127639781) (lf 13893058618) (lf 12282405043))) (node (node (lf 11342520453) (lf 8412670172895966150788) (lf 14093889002892771967038) (lf 11342520453)) (node (lf 84628054252200188107194376) (lf 1108007568553951382) (lf 3375473) (lf 84628054252200188107194376)) (node (lf 100617059377319) (lf 1892455) (lf 13087604776) (lf 100617059377319)) (node (lf 11437260579666835849238) (lf 132507192058031) (lf 15436611686) (lf 11437260579666835849238))) (node (node (lf 1695919) (lf 1794253) (lf 3547567) (lf 1695919)) (node (lf 12819095703) (lf 139103053766869) (lf 3473791) (lf 12819095703)) (node (lf 1044928033423917192) (lf 136905372803303) (lf 123156845821996) (lf 1044928033423917192)) (node (lf 1531963) (lf 2056439) (lf 15301640271) (lf 1531963))) (node (node (lf 99516339626131) (lf 1827023) (lf 3375413) (lf 99516339626131)) (node (lf 11208532131) (lf 140202833862871) (lf 16107233392) (lf 11208532131)) (node (lf 12819226791) (lf 16040960235) (lf 126455917625396) (lf 12819226791)) (node (lf 16980025501) (lf 696373) (lf 125358687682646) (lf 16980025501)))) (node (node (node (lf 13221798021) (lf 106115624206496) (lf 17114816747) (lf 138554572243056)) (node (lf 100615582834835) (lf 121510330785941) (lf 3490139) (lf 100615582834835)) (node (lf 6641602578041397330052) (lf 15772442787) (lf 116558702215196) (lf 6641602578041397330052)) (node (lf 12282388643) (lf 132507057823917) (lf 126456320278586) (lf 12282388643))) (node (node (lf 6198790635083801870468) (lf 8486466157489704943750) (lf 1148555359906676926) (lf 6198790635083801870468)) (node (lf 87971199090824) (lf 1558297154291458074) (lf 3539313) (lf 87971199090824)) (node (lf 8486322024707295297670) (lf 9076870068535266394278) (lf 123156577386536) (lf 8486322024707295297670)) (node (lf 105015642742935) (lf 9372026984762365821102) (lf 17047224446) (lf 105015642742935))) (node (node (lf 14026940553) (lf 1925339) (lf 3375385) (lf 14026940553)) (node (lf 53328528744465) (lf 139103322218701) (lf 11275395112) (lf 53328528744465)) (node (lf 32438747504683) (lf 15638257833) (lf 138550008840236) (lf 32438747504683)) (node (lf 12953542837) (lf 2056419) (lf 16107823216) (lf 12953542837))) (node (node (lf 99516071190661) (lf 62128917192721) (lf 3522869) (lf 99516071190661)) (node (lf 24741763391523) (lf 8265145767599913156766) (lf 17046683655) (lf 24741763391523)) (node (lf 106114751783081) (lf 16846282987) (lf 139650057355316) (lf 106114751783081)) (node (lf 34638576148527) (lf 16712130743) (lf 139652339056726) (lf 34638576148527))))))
set_option maxRecDepth 524288 in
private def p2478474 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x8ea07bc0f70c611b9622d84868137102c05186388133026c04c80008b53041424c85a908d91b8e116833109730f9415344a589720f22231c46309491b861778430890b074c24246df832e06b21e6c1d30b050ec60cd819909a109f61e683c904fe09f41d8448584021a4424284668dbb0d6c2bb46db84021a5635084850b950a6e14d819b07d5113e108869482071b6c227803102051b6e07f812b02851b6618c83328daf0e6c21645578aae046430046d584da09c41e546d3844e08a41f546d183da14d2360c64d0b1d1afe1d984308c6f08ac360459184560d5419644978c6e0f22206c5ad08190a061fc83ff0b2109461408251092d170e1d283970ada170a338c129038e072c06b8065015903de0e5817701ee04ea323c17d0aa1173e1ff865e8b970ecc21945538012154a284c0090a11171e0f885268b8b07bc2ae40f582c203d22e1c0130022002425d45c187f21042206c0130022002425e4085868e103203bc08500ee1342238c3fb08e116a606686a08ad31a8432381428aa7004c00885948a6f07b42b945098026004426844f182be00021abc3fb06ae10320cac04b032913b618b83ea83bb067410c81dc84d309ac13482a8868b0fa4154434186820f641a2401589ee0052275c4f10aa5138626e850889a313ec29b44bd89d2134225dc4e3097912c627784ba895313cc258449f8a0212a2247c4df093d0f06270848e84c313b41304225805a089213ac275078105d613a8174847709bc110823a84c313ac130401380260982004c00904c100460088260802b171c00a45538b860052284c509002914de2e5801489a316a400a44bd8ad2005225dc5c1002912c62e280148953173c00a449f8a6e0052247c5530029097612e8014844b089400a4227844e005212ac2550029088e1118014845308a400a4473891e11ca23ac48f08e90afe25482be893b12a424e446b897a12ea22dc4bd096103d626880f4857f127c15f40f588d603d2023c45b008d196e114865a8ccf19c43334437888e10da33fc3710d7d0a0613682808477009411d463187fe18c21e0c2250cfd00fe013803e851f09cc14740ad805202b2055c029015502be01480ae827b00ac09e413b805604ea1dec279077904fe015813e860309dc18043bb84f20eea1dfc279077d0bfe13c83c0847f09dc17f4175844a08fa0b2c17502c91b3e1d9833a8d9b084410f4035806a054a246c48f09191b2e18c80fa8d93029c0e446c7881602a40e443e387c610f2362c37f087a04dc1f181c68703165c1c042bb84ee09cc18842b5856a0f6c15d4237844608da361c137038d0b0e16182c1056519be107820d00b1042608481010a8111060c5866e86ff101421f843d04f20f8c1bf81c702720ef221fc44107ae10fa1c8c391071a18320a2c02f02891b061b1832c8d4700dc351438189ce01620b2c38102c91afe0c786bd807605621d0c3a108590a5e15c82bb052e0c0235dc36f08291ae61ed82a28d6f06b41f482a68d6b0dcc01e824a8c8b0db420a44c1826a1912233c09d03650c2e06e830a88c71304231445788ae119a05bc45d016d11c61ad840c88ab115423846b383da16fa358c0a703951abe1eb840e8d5b105c31283d708211aae05181c8817302e40a946a986e20f520a4c135038d040e081814888cb12a423246a784620cc2350c133036112661a581330285049e16b86a08243134424c40078242001c09346a581d6062c10f46a3822e055a350c29305511a7e18a822d06aa0cc234ec117046a0cc234dc293054506060c080588d330e4c249c3170659112e04082a6830706440c1805884a3112c2498250886f0ecc17784368d2f08b41964695880a0722349c5b5073616e2348c2ef08691a3e109821500b112b60ac80f702b5125624a84ac8d1b0dcc1ff84128d1715ec344c3f70be11a16342856f07e615d2343c10d02ad132618a832c88d31324234468587ea0fdc2f641dd88460772341c23d080e0ae2340c295054d19fe1fd83fd047d19f61ec832e8cf708b419846798422101421d46778ce20052339c1370ce608340e6c3dd039919d609a819f038919ce10681c48ce3088c112824a8cdf05fc02c466d8cba1572335c1ed0c4519a632e860e8ccf09341258265046d196e1f283190cb60a9a332c403056d198e11e83428cb301ec32c466187fa197e1b384128cbb0dcc20a465b80ea005232cc29500d1195e116836b049516562ca84e7002919561b384148ca703b405e4651810602ea327c18d07a519361ff84108c970da420a4649899e1282323c0cd08d9130e1fe8410892b134425b4481840210d21dac0b30902134422f43b1876a0ec422cc04704a2116426184948c8b071c0e580d70159190e1ee81ac8c830d84206463f8c76105231ec2dd05490d4e1fd8353081d129e25484a68c770cac153463985220ae225cc451097118de26784b6895f1304257448b88ae122a31ac2350665133e26884ce8c6712bc26084d48c63065c0e4462f883a0faa316c2ef060d121626a84c10909126e26a84c109351246099833a88ff115c23f447985220aca22ec47909921182229c491008e114c22e44c785a20c1a228c4c9098d113626884ac819b13442404043819e033402180c3018200060008047089a130c22c444f80021144227462b899211e2176c2cf05da0c1a314c22d0545) (ReplayFast.packedGroup 6 0x1e1fc8035000e033c0f9861302470fd42bf40cf800e0fe401a83db021e127c03c86e8800f0fe432e850104ea001c0678367045a091412580f380be00fa067c007006a0f6c03e86e8800f0fe432e80350c26001c0fb81d6811300d404483f907b60a9417381d6808711242134041813a0af4376403587f200d42bf841507ea0d9c309403587f200d43598626806b0f741fc828107fa17fc29580350c12048c2b08041035a0f6c1f6863f0c250106035807b0106127c28b80f3013a0af402081d30419010606e82d10bd213fc2e680b308be11840668469019e01042df81df0b4e010c0ff81b282470fe40f485be806b0fe401a81230afe05e41b38166841b19742a5417987f2184c1fc817903af0fb4313417987f21aca0b3c3d90ddd048e32a83f9014f0fd43094035806a19741fc8613093e0f741fa857f00f606b42df81e9024500d632583f90a96127c14083db07ba00d40e784150afe01ec31d81ac806b0fe41fd861b0502152c09983fd0bfe0f5c053806b00f601d42bf8517013a06d4241862b035204041f88561006a189a053c3db0dd100d616e83a70859006e29886f90dfa151c33185bb07ea183c00d85a30416067401a840b0292072410b80a709a2045c0b640358a621be4331801b0b4616ec37e854707ea183c27d844706060f0c2fd82ef056205d41b5820b02ce05e4086811709a200d410683d90dfe099c1224035831600ec1248061043d006e37c86630a621bf42a383f50c1e13ec2dd844706060f0c01a801b06d60ac40ba816702f2075c01d824a83af045c08684d109f616ec158817506d60c0c10683d90dfe075c147824482f308b4345416786d613ec058816702f208e4260820d09a108e61ec867b0d15083627d85e30cde04a409b84b283af0e940e2c3f10c4505e61b582310d9e099c19a41298d46071c06dc1a109a1006e01a86f90cc614c437e854707ea183c2dd8447060610bc20583430c2e006c1d986bf025204dc09a84d708b6036c0b6c40b0bc613ec1b5816709661b1c26883e70d4d059e0c5859a81b7102c2f1811709a2029c19e823901b500d633186f90a621bf42a383f50c1e16ec22382eb05de13242fd8343003604d401a811709a205760538299056d00d637c86fd0a8e14c422386630b760fd430784c905de17ec1a1801b026e0bac2f184fb006a1b1c1f481bd056d00d637c86fd0a8e198c2dd83f50c1e062c01d836b02b5006e30b81d7078610bc00d819f0292043418c81fd01f6172c0ae84db091a076200dc1c50bc613ec2688117006a19bc0bb80a9038e01641f383bb003500d60c580348037045c0bf820d02f2054c00d833306f605b40b343bb822e0bfc1dd817f06ee054c00d83328687178c27d84ac867f021c26842b18bc613ec09c835f095a17ec15e82b10cde00ec0c58158856310240bb81c7012a0f9c1a1833f04720ebc15844ad86be102409c823d095a0d0c0c5817f0df5198e37c857a895b04e41af84ad0cc51a8e1b586a2895b0f9c1ec813906be12b237fc36b0659124e116836b09251bf60ea857a8df70f9c363c66f0d8e016210bc19d026e085c0e346f98c9a14c6298865d0def15ec0e8858c8a6314c42b181d30a5d14c60e881d50a611bd62a08575039e1622260c00f0981072e0e580d7038d1bce22284308dd7006c0a943c781260f1a373c00b0006003425e44c1833e13020a4c19f0291125624a83c88d9f00dc1188248895b12b40e38159007619ba095c3b307120d2409583c903fa12dc0e3844d02521682358c34907661baa324c037022e056a133c267051d04ae1c4812a8b4b0804348459f854a0a8c03d8222895b009c01581588773084c1dc843a827f12b409f44b3834219bc2cf8058852f0bbc1d985a1052e12ca0dcc201037116861a4833a8b3f02940e4459b8076056a264c4050816189417785fa892f14d40e78582839b067c11241c583421ac20bbc1cd038905ce2f18397074a1422097c17302ee03ea074c3510991038607480e100b104ae1a48598800304bc0958000860f10d432483068867125c21945998b960ecc24b459587fa063a2c0c3db054d154e1b084148a670f6c20843e381a2034c1f1436986d2103a263c0dd098d14161a486ce8937020c08c863085631b8424d82b087c70f8c0e443b5876a06ca055c2b90566036403280aa893b122414bc49d055d036e15a82b9052e0fa406d86c686370c6c1f540bb81020a9c00d80ba88970b5c152435d845e112a19cc3fb06ba103a049c4950671024604880050125139e2d186f309ce16941f6850489cf139c2a9859889cf1bcc273856507ea14161b3859c89cf16042d084e70106141429984108b031bcc1b085950b3914ce373853307f20ffc1fd83fd0b4e16042cf859b03a60274372c34d02660ecc0da86e506751bce20a85a28de30c64377c1110cf51b9e2d1841506d21b9a376c0dd0165139e273859907de16942a9c3f70aa51bae24b86e089cf139c373c59d07da16942cac3f50aa715940f6859289cf08b4273856507e216942d181270aa616542cbc36706591656093859707ca0c5c37382a88aa7165c1cb83a50aa5139e2ca84e70c6306b435b819b033218c22cac11d0222165414a86e9845a0a9a195c32b08291b9e17185528c6308d4111418f86e6104a0c0c18f0301114e0cb81c684770cec19c813108a6)) (q (ReplayFast.packedGroup 6 0xe8a0b2c165087505860b081d8820f041c0d4433584560cd20c3c197030d107615e862c881b01ec2604277813a0af413b440986ce017e116824b048a017c01f8019002e1b8a044c18f022a022213bc27708cd0d5e1f0841908360d5a1cec0fd035102de05b81a8866b0e7419a43fd811601ec26843e3873a0cb21ddc3fd0c710e8e1d183d4875b01d4256439f845a0dac040c67b01021b8a1b0c01f04450d5e11982a286a30da408a8642867b10441ed863c85770ffc15d43398012004c369431b821e0c6a095c443025504a6204812881370a4404d432f869612420cec40503390cae1a8833c863f1114348415d8816057218ec2dd07750aee204861684cb00a4054805884a7005c0a9418186e20604129813702a9094e1b881810b36016210bc40b02921102089c1130a8d079e1cf83d4834b0d9c197406380c616fa0a2c22d0d3e094c15340818102196a039c19b00e606b209fc31707c502ee149844a80c702ec2dd83ad0d760ce40a280a7007a0dcc35a824d04ca0a3c0268063027e0aea0a2c0bb0b2a16ea05dc5b3017616f421a85bb028a159c0d183ed0b69068e04185330dd1051605d83f10b7902ee21a85bb0a6a14c42d8854b0176159c23883ad0b06079c2c9820101060a9c2db81450b6a142c21b863304e50516274832b0c6102ee2a585310b760eb42c18435063e08042c9814507f60c7405d8075096502ee1fd82a501760b5c17181a5081905161d68583086a16ec298854b063e08042c984970a6a16dc053813306ae01d404084bd07ea10742da8319034605142dc869306c2085c36b41458b6e0d3425c822d06ce0224236824b01fa05121abc4350a961ba427f431f8b0614d424b850906ae16e422383fb0a8a13fa0d2c31f034a0d7425e45098b6216dc284850a8a970f6c20885ba8a8b125c29a85830a8a1a541a985b68a8b19042dc431f863e068a18ec31d0345150e1b386968347068c3174435886a16f41f785ae886b16bc21a83ad0b0608042c981e707ee159a29cc231066912e61d984b88a63130c2dd44358b7610d4223850a886b16ec29a850b086a0bbc28bc4c30b61142e32285b8886b0eb42c184350b6211c42db83b3086e0d3426b845b092110d61fe8413086a135c22d835b0cc216dc13985b48a1310dc26d848b0d4113fe1fa85b4899304cc0d844c18222047426843bb85ae0eea25cc44d067512ce04084bc88bb00f432b429989f6183c1b5824b08ba0a62256c08109a10e0e18b8382875b19342dd40bb81760a9416b83ac893b08b41b18244890b0fbc311407f80fe06b21ccc29d0d150c6e1d386d88227042c08984d08177106418d40a380f6022c369409b8146026c05d8224871f0e64199416b8456092a022c38f008a05aa0c8c19107a911a611a811b066503ae07580e300b10e4e1ce83930245118608b810d09a1117609a86868883036c36484d0825304e40a48128867f01e419f43e3872e0cca1e8c41f09d90eee17183ba839b06840e643bb8022002400984ea876b002408f4233846a08cc13080110026088a172c31907d50b6616c82e502450676211819d07d5036e0cf80da85c317ac170851e875b0b8c20643a9852218a2027c04f0881099e027826683e7013c0f9436f809e1b1a070c04f01c1060602781808013013c0044011809e0042009c04f00250d26027866e8687013c3474183809e060a02cc04f00b10cf618a839f0d2d0c3e16b82e302450aee02f806302b10ade20c841b02450a8602e803e853308c41114279845a0aaa027c04f0bc509de177849c809f197429c804f0bc509ce099850484a7044408e8295044d013e2d6804f0ba219541f985d8809f013c1398277061e0b742f383ed0caa1762027c04f0ba9015e2428298809f015c285864d0b0a013c20a841106b60d9c00383fd0bb617642e98133013a0af414b40578c9a161413c856d04a6013c02b85d5082a10441ad80070bb6111c36d829983be139a129c2990baa10441ff858503a6094c2d6429984f215b4027864d0b0a16b426185d3082a0d9c1ad84110bb2176c00383b30266168417784af09aa1bcc0f685e684f310541b383f50bb1096e0f184e684a7015c285404f8bbe178c13c8273009e0db41e84193820206a20c3c40b0d55013e02785e280af03b415d404f8bbe013c2a985d8809f0a642ef818706da0c8412d8253075a050402b804f04e609e41e9819307ea07b42b641878bbe09cc13c85ad030e0a82158c1cf0d410a861b683d2853314e42ef829904e609e432785ac812f025c0da429986de178a140c3ef07da17b213ac2750b7109f60e7858c84eb110c2df426787320ea400942398472099c305834d0c19099e1a5834f0c2908e62a085450692150a0d8c2010361086e22e81a881bf037c01980b4842f0a84196420d8d2e08b425c41ff85ae10b20ebc40503ad07de36a827c8207074c0814099888e1ac2011c1d10769000601180008043008404c41f3801612ca0ebc21b07c506ce1b5864882f30c542c84175873a18da0b3c3ff099103a61cd80e88247178c28440cf805a09d2053c02d02e9001e1fc80070caa184a003c3f9000e0fcc2fa400787f2001c2bf80cf014d001e091800707ba022c0d6412387b6001c00f8034819f001c1ed8235011200d600e82a6800f0fe400380350c2602261ec83670cf500d61fc80890245) (q (ReplayFast.packedGroup 6 0xe241e3423d847a0aca05cc0b90ad607b42d54027801a009c1af83d28127110c049430184ae0f8a10cc1d10935059610c816485c305e417040f1860603c2174c30305d10a3e181828e85ef0c0c180423f860608fa031c31100c50bd6189806281df03bc03140e581ca018a16ac2d500c50b4e169806281db03b4031428b8516018a144c28900c50b7e186806285bb0bd403142db85ee018a141c2db00c5097616f806284470a0c031417985ba018a0a3c3970d2d040e1d281788173178420a836707ea175a00ac22d002902ae0758137017219ca014c421005101fe1ac823d0155018e03f857300c61812023c103028e00cc02340f786c619ea044c36b0d4d0146116803d044611740868117014e01441488075054d01fe1f8825c80a70c640294073849a0faa031c06303320224286836f0bd6020c0d6811101ed018e044850d00c601cc275807f07ba1042031c06301ef0d8412e40638112143412e8321022a04742ab853f09d605ac07b85870cbe0fe4003806303be139c100834907770d341c6817d0766110c21940f787fe027c07b439f83a61322044c0890bd60dbe1f7825c81130974044836187da18021a4c6450c050d0e1aa840e811302c40b58661014e02242044287877e01ec0a2425d8b66181c29b825d0c0900a60148287001903a611680e8866f08dc3754161872e124a061c16101850c76015821e828705f40a142fb814205da12ec25d07ee17aa14bc22b0b2d09763038297063a15fc12e42978a8609761fa8600811b007404641dd85220d641f540818c3a077428840038006020212ac00308cd08de00183608453000c2a5422780060972111c003073d06060018180828b000c0a240eb800603aa051c0030145013e001804e8363000c2cf418380060dba070c00301c10166001822280a7000c1144051800619da024c003044d00b600182548057000c1a4402980060d0a013c00303050056001865a801b000c02c400b86e20a3417d400380a613ec1de8003001a002c24784e5026606c401584fb009212c402884eb005a009c01482370976194420a84e108120db404e82bd09520a5c00a42378006003400584fb082a0d9c1fa84a8836313ec00680030016170424f404989f600b401483ba805713ec0158003082a01241b382368093014427d802b009200b40138415048e0db4147405180a60034001800b09f60144322801480a313ec3738003001a002c2478051093e0cdc25481b107790cde32a84fa83631394006800b000600a4013865309c2074c0d840f7866e03da1dfc44b09e105160a284f0825304a4278432b865613c211cc337047103a607484f082f305e427843bd88e213c21dbc69f09e10e0634184f0847b08f4278435f876e13c209cc13909e10d6e20084f086b3101c278435587f613c21a9c35f09e10d061ad84f0862b0d5427842ff86b213c209ec337027904ee19b813a856b0cdc1de4259866e0bfa126c31509e1029e19b80a682d70d4c278402b8056137a029c65d09f500ae0068003001612f401580518b8213ea015c24d09ee095c01584fb00a20d6c27a405189ca140427d805300a201240168027001a000c014800b076604cc12c84dd0ca613ac180844706ce13cc15a850509de12bc17784d509021bcc0b542598a0213ec27281d303620d9c279416b8702078c27e402b80a6093412c83bf005a00ac1a084f10a0213dc2728027000600a40b584f30362073c0e984e309ba194433341b189ca04cc28284b508e6122c029805100920034001800b01fe06c41e081e1070105ae016802702d5093614284fb005a009c1b6824c871f046418b838e89bf13ec32e84de89cb139432684fa8aef0fc42bd44f18c2e13c42bb841507ea0d9c305418f800e063a2a1c317072e150a2c2c007082115fe1ab8415085a104419386b8810308b404044f189e216da2a9c3630d2d066e0cd86588a730f6c2b644f183da186430b83ed0caa182a133c2670db1134e28585ba863f0dac29c420d85a2112428440c383b6076406080c309e1077632285ef098607742bc841506ce154a0eec5f9010607742e0862103da07ac30f8525088a0c7c16884d308a20fb4213860d070a0d9c10641dd8c06104432a80ed082a0f6c2a98579010607742b6c241054d154e1fa860c8a970e7c1b5845d0d3a043411245458af614ce1fa860e84c3098400980090022088c11382a289d3048415740938766024c1e441438202050a24dc071008103de0cb80f6879b19741e6853486a3197429a433d8a160cf429985b4867b0cf42de84970b5e13a424d8551071a0d42299c33d0b7a0e241a8433d892e16bc04185c1067a018a24bc655092d14c61f685bc892f0fcc2da43518a62131422683ef07da10442d785b5000e0fec1ff80830b6e160c1a885530a6a125c2dc453187de0fb420885af0b6a0f6c1fc8083054a154c1668275084d14261c6842689671024067865e81ff05f407f44ad889a125e1d9834d0921079e1b281e6820b16d42a881050a69119e08e8111044d112e34f8111023a0892211c0d10159077604180be82cb1014211816503b909761f381a10d3a0972220c1a10d910f8e11983e2886b09ac1d54023813a008a1d1c3af065d0ce614686a885f700ec124428785f610f2096c26100220ce207fc34f020a050a07ac0ff025a03d20c4c2870312) (ReplayFast.packedGroup 6 0x4d400781150111003e09481568017151c00281370b76013c07580a1073217c40058211002e006c00f800f06fe012c11f8421026e097c15a8678803f151c0028137001a013c2dd800b0422034c2a380a1009e16ec002800b002e084409b837e803704dc148801b001a099417e8664803715ec00d81ef0389006e0258135026e10141088441042e15ec362821f05f20384064816503f60fd420b860f0cf2045c11a8173056a0df4199401784220e642f88135026e1b34070801b03ae0034030805d002e0dc419c818102de049400f824e802f0d940f383d502b60e6c192819d03f5002e2a380eb009e16ec00280170a8a0d941cc85f1045a002c015803b051a093a005c135036613441cc85f1045a04dc10b80a7001607cc1ec80f7029a195a00bc547014203ac02785bb000a15dc31181ef002d006e1f483db052a0a4421181c8802f04dc1cc85770c46096430e86250be215ec289801700b60dbc0f883990be215ec09a81e300360fd41f282950526183c268846102e618d200dc57b0a4e144c038801b073217c409a813702c60fd4307803700b20e642f88135026e087c1b58035085a0e0c187403580b205cc1138034806f0f640b386bf09b611fc1ce8340806b0fac0e4832501a20c340ad4017826e05e400781c1037600ac1fa803b0c1e0164216817305260fac191832502b5003e048826d043d001600b868b002e151c2dd804f01d60284289808f0c4601a40bb8035000a06840cf80db001e02a419b8113043e0b9c0788178801f068403b8176800b05dc0c1821f0846071c1ed817700ca00dc0bb8065001e00140e383d9014a07bc0928697074a08ca052c36b014900d6289806902ee188c025803b02a605641b58035038e102c0568005001e02960f78124806b0fa40d0819f01b608dc01a409181de087a034c6230af600ac048867f00b715ec10886250c4618741b7801b00d2136c23f848d0b8a082c273802b00b607f431184f90b92171c038810701850246015803b02a605641fa860f00b20ca4190408f802e15da044c3ed0c1d01de211821e80d307f410885cb0c4900de0aa856d02a5005e2a385bb002e045430781ed0309005e2dd81970a8e013c0508153006e06b40948077002e023c18980650ce600ec00640378b7607b42a3810b03d2003c02785470b76054c01b80c10ce900de205804f0a8e055405080ad06e200da027c5bb01d602842a3818d009e05fc0c5812b027204d40a7814b02a207b42bd83f50c1e02ac04484d103e602941ec83db0cfa0d040b980c700d207c40484089841e05b4055805904620c7c04480a704920e940b983d907ca0a3c16e81c905aa035416541398a8e03ac095804f041e0c4c0bb80d901aa07b42bd83f50c1e0dac055805908c2072c1ed867d02e610ac165412b82561894027817f031a04e4227819702f707142bd4139841e04e2095c04f041e04ac0bb814b030a05ec307418587da188a0bdc20f0c4602ac0e483d90682055e1f785f08257188c0c6861d030a013c0bd80a50152029c01b814f037a070c0958298806f029431183ed0c1e11841b580ab02ae072c01b83d90cfa134419886cb04560dec1d5413981b20dfa094c3fd0dbd03ae2dd80eb0a8d044e06d8345003a094a075c2bb02720d4c07584530af60fd4094860e81d7083c015804f0d79030601d802a81570f9c04480da8143151c01c85ba813f03140608302807b03b405f40398d1a050401c803d022615ec2308532807b027c33980eb007900e605580a1017a06fc0558039029e0c7201ec03d017902860df8137014106fe1b4804f043a0bea050c0a1037e1a9400640ab869202aa1c4c3ad0be10dbe30e84470c490da60a980ab00720c721b0c36b0dc50d7e141862880930a540244359852a08bc024435785120bd21a4c17f01d5022608b808886830dac33d4183881600ac361818286571614312432182f210b2140c5f10caa0a02189c20f014a05da188c25d08590a062d78281062102e605c86d6862307b42f9430d80ba00320bac24d045a0a5c1db80f3065605d434c82a281cb0a24013c0ef01ca009a14bc29305a618a211ec19705760faa119c22d028e049c00841a586b20a4411e405987ae02e41b48059046604440d240d381a6087a119c059052e043c0d2c0b9034a016420d841907be0d9c119832d002208da14bc059083610641518233817206941ef8296817308cc2dd40478172011a061c0b90185094605c8250800302e400040218172008211dc0b904750c0e05c8458846708cc0f6868a856f080409981d30ad1069620c841b00b20ca41d28011034a170c35784c0834b01641eb841b08320e940048013074e069c08f836902e5016620d841907be0adc0d283a50022004c004805906ce0cc20d2c2b707be069215bc41b07be05cc15b822b0665065602a8194805b044403d802c8467106420d823307be0c0c1b382b705c60d5a181c32d08520d5a164c4cf0b490a8e00983b485170bbc35f42718786134a05cc0b90bc109b6072800c82930a2c07780628217065c08581350292072c015804f0076054a05cc0b904e20d1c1b683670682177413685d6817302e42f28411000e110c32285dc84e310542f0414585820b2415140f3862a0a1c11683b7028a092c1228115023a020c079426f862a093434b426d81721794138826f04da)))) (q (q (ReplayFast.packedGroup 6 0x183c1a780270c3900d601e8041005a16ec1a38141006a18741a7860f04de017c14380c6806b050401a4041805a00f42dd83470282010401ac175006a183a020c03d005a18741a7860f04de0434056402d807a015c311832b0b7600b40448445045a0edc1378385072604442bb402d807a015c311861d069e183c1db826f00820f841bc802d04ae04940778128805b048c134801d005a04a2020c03d0c3a0d3c307804100ae188c1db824d00da0fac14a82550aed01b6126857701da0ec2033c0f9067e019a02bc03d068e015c30e834f0c1e09341378147018205ca033c0670356023202bc0e9007a043c2dd4041807a16ec1a3808500ae183c04480bf0c450006168844505de0af40e9809d008209dc263806f00da082425084ab019a115c0004035806a061202bc26f00ae03cc056c297018d015e1ed83d90b760cac02b8623028e02f202bc2bb0b1a03942228577021a015c289408587b200f41a3834b069a183c30e86970736188c1ec867b07b61ba41f880ac807b0504322803d010a033c1aa8409047102a6054851482230a4c126811d0222077c1d883fd09ce0aa416682c5084e0fac11e84c501ca0b242c6412987e2028208fc3f70141044e138811305aa07b432280b90a89044e32285bb02260e5420c81ed0642191434541138c8a048c322825d0172043e30780bf83da027e1fa80a0812f07640ed815f013d020e09485b8810314d42a380970a7607b42a4807d01020ef415680a708120fb42a0400381061ba40aa800281630a443744099845a0a5c08740978da20fbc2a44081898614f203ec5c1007901de2dc81ed012d018e08f800a807b018c1f9803c80c702fc01e807700c619541f781ed0c2101de1fb803c8087133c039403d865602c4021807d0102044c03180a5007a07b403b81a30c2101de32280b1014a07b430f8447021605f41c5834f077a0ecc04c859900ee17f40fe81870b1d044e03e804306560fd405f81130caa1842089c645082a19341de834706ce069c0a0860d0b121bd41d9806501cf04cc0a1846d089a124205fc6550b690206089841506ce0fd42f6407d808601f420a865d06ce0fd42a0407d8162018c05281ed029d010e021833d07e2159a021c04307e200f620a80630226104404185390079010e1958645016201f432680430b7202042c5820109ce077c0b3404387da105426183670b6a010c2fb407d882a0fb41b385ec808701f40b4804280fb0b340b2807d05a2002a03ec07d01ce02fc15283db0482104a021c14d008505a61c6810b02cf0fc4031414d829a0cac26284cf05160ef20b2c2cd05a20aac0b1c07d001501d6116822900ea1a02022c17d02020112013c02706ad056e0f5800b8016149a0acc19905c9043611680830d0204320aac29504a9054e02482a680d30a441c0400b8c8a14942e0852b02a6111c28e83bd07660554294865d0a32130c29084150c9a0d9c28d85230266168403484af00ee13540be800b086d054e28e81550a52056428f82e108220f5c35c8415064207b4193815300c5056620a83f306ce148a0aac3ed0caa148a0a9c3f50a4505461d9834d079212b425b410f8022043a0a7c65d0a91053622285848083037420e84630081005e00b82a482171704068810a823319342c1410b8232042c298411981a216fc285810b0b6a0f0c2de816b023209d4273814d01a6160c36d8350829b03442e785b481a70f34052400b81a6002a0a5c469001504e60b48194826f05a4151413582d210d2082c169020904ae18d800a825305a4323412582d20eaa08fc1f90015046e0b4811e822f046c00540978c3e187420a83ed022d000606f8001012e06da08cc1e50015045e1b3860c80a30dac028401587ca0d7400a4113850215ba087c2670015043604186b704aa0a9a085c1f50015041e289850703da140c20a83f506ce143a013c28905fe009a07fc385071a0ccc077c119001503b608e83150d4d03ae1c7800a81cb0f5c1ee83d906aa07742fd40e18766111c22684cf08620d341d9827f05de0bcc11d40db8c8a17ba06ac3470685034e10081e109cd03460f4800a8193022431140c78af6030e0b981c48023043c005400980260024008822481830a4c05ec30f0c5102b6206857a81570864038821a80ef0d3c03b40a98d8202c42a484b3077a184405486450c3d02a609984ad08da03fa052c33d0a0d0286031857a812f082400081b481230b8c1d0406380c6159a047c189001501de24a832e80c71914031404787660d34099838d02fa0eec1e48207041212dc25f80cd08e6025c02340638c9a158c2bc84150dba130c20a83730a5e0d9c2ba85710822001c1f6857d04e612bc26a84b509160ecc099807303c61594100839f037210e4281809505d603b405e824300c501ce22386e080d30e2c032c1ef0015003e086800e80c3195427f405d8dee144a00fc40b003d016e002858c809f0b441854037845e022c153403582f203941ab402b80b201ca00fc19f05c9005e1ac82aa801f0c641a0400b8aba002c2aa841507e60d9c2ac400b8aba003c005836d0ab5002e00b855f0016154200dc2d70d35002e2ae864d0a9e19b429685c1082215841aa81ed0a9a006c0bc857f0015006e0e784470db6096a00bc00f0aba0d9c1f68558801f10542ae400b87ea1562002c00b0b7619ac0058547000a) (ReplayFast.packedGroup 6 0x5f426584cd08d6129c17684c705e207da027c01901de053c09d804d00aa01fa017c019057a0374168841d05de128425183070242133c22881fd055e1afc21380950c3a0e140e480ef00d1000600c82bd01ba172406a82d103a604cc04e8001009e112430e80ef036a122423284a7016a00bc127827b050a0a341828083001a0bac06080bd07b20f3c08e404f8032172404e813303a60af406e800305a206d424184870912114422d8465094e109c24880df009e0bb41318375078a0942043c17b02ae003e06b800f00da0f641ef83e7014606b203ec07d0c4501fe0b880cb043d01f60ab857700ba03541488109016200dc03d800707fa043c07b811104d6021c12f813501a101b606b8124804f009c0ae820f015a0514061406987b2041202ec06d00af02a420a405387b200d61ef83e701b604b2005c00f001600d406a811f05520a5409c4019877a0062015c05901da0c4200cc5bb005607b400c868a8057015c00cc02b00fa00640348052803300ac00c805d00a6035408d81190206010400d813680bb16ec032805280570ef402e82bb0056014a03cc0890c39017603c805d0156188c015c0d5025604640838293024e00a4015405d80a60554029805d00d30354095811b029e041c1fe812680bb014c050805d0a26163406a812b023201a408380fd0bf6049c03f806b08ee06a20aac179025604a408180f181e2098203cc42500a7071403c400780a6001a0a8c35f000d007e00f8006807b00f400340038006001a0a7c6f1000d02c6058800681330264003414d82b2001a08bc117000d052e0b08006802b005400341478296001a008c011000d03ae075800681ff03fc003413f8dd2001a09cc461000d003e0078006805700ac003412b84de001a02cc059000d04a614b8006824b0d04003411f86c2001a020c041000d01460288006823b154c00340f781ee001a081c103000d046e18a800682330edc003411584f2001a089c255000d044636c800680bf017c003410f8982001a086c13f000d042e095800682130ea4003410782e6001a082c697000d03e6276800681e718a400340f1872e001a077c363000d03b61d2800681d30cb400340e78666001a06dc317000d03661cd800681af045400340d5845a001a069c36b000d02a61b38006813f043400340198032001a03cc0a101e6001a016c2bd05de086404e80d4802f00b40458016800f0184054800701a2027a005c0790015033e16180cf0565032609c821e8153036406d80e70192018403e800701ae0504069864d013e07b42c781d30151035e06d80d70cba0202073c00707e60a0434240db800e0fb431180db00c1002e00584d081cb16142a3406d8c460fc403640c980c2032406dc1ed01ad03262c280c881b30fb400340d7813e001a069c1070a29001e003857501a60fc430840d38b6a19a430780d30a82019430786450c1a05f406b850f000e15d408481e30b3a0ef42c28239056d035e03e860e81a719342c440bb883607fa003c60f0c8a042c30680bb0c220e4432e854102fa1044322860d000e0ffc1aa844302a2162205dc1ed0b69023604680c0817302b403780be811f021403a847881130224047400d817202bc00640a580de02b4060408f8c8a044c0644083811e023409140618b76105403083670b6900ee125824500760a3a030c5310caa018427f856680ff048404e82ef057a0aba034c29100d2069403f80d90176030a030c5170c9a160c052809d0c9a034c2c183bd00c2142c372835080c304640c785350d5a001c32281af00c2028408580d30106035c2da8105077a16a424c81fd08da02fc22683a281af0184050833d031e125c25985ae81ab13a422f40cf8572036406140cb819603c2043c0cb05d1002e043800a818f0b9c005407980f2002a061c42f05ed030621e832a817f10ec19540bd887e0caa05cc215065502be109832a815b084419540ab86b60caa047c4210655023620f832a80eb100c195406f880a0caa023c1d3008d019e0e780e680970744055404983aa01ba020c317028d00b602481b0804f102c2204019802a01d2001c027003218741a6822d049a0d6c1db8003052610841f582a7005303e414e838900cd000e00180a1003218741a680c304dd00660018347028208b434c804100520c640168123050a0cd412780190236023c01f402d800600b2020c0150053154c1cd86230aee000e0018027068e050404680290aa6012c1c94029811a009c1a3814107b20f7c1f38319014616ec0d683df07b20ee41168317023a0c940208029007e048c142824e80971bc41fe822d05260aa416382c1084202c42a980f70982047414d819b080a02bc02580d7007e093c1e7843e811b009c1a3861d069a0edc378824d06b603b413784c101de01241fe83b104d208cc1e8812480070d1c0014089852e08b41448363093a1a64004830107ca0d7a042c2db065501be0388192807b0ec4260806e804f009c01e85ba80ef07c4005406f8d961342036c15b0141015e24285f0804f03541a68057004e036c08f864500ed015e1a684d3007b00f40f68623004e055a020c28d032100f63458027868e00f4013834b069a183c30e822d0d320104311830f017101062bb8141021a1bc41fe80b1014e017a01ac2d9001500b605081c505ae02e2013c03d0b7600b401a829705a6)) (q (ReplayFast.packedGroup 5 0x1634005805901aa01440728003026609f40a1806708da11bc1d780cd0c560ac40c981fd00d6160405f401f81421874006c00d0d110046050858d0d120064005800101aa014400a800d0a8e006c30e8003020e0ecc0738067022e00440034017800203540a28017047d007607180c8802f01641488027003e026a009c163018e0aaa005c00103da002c007c68b000200ac02c812902f203c4190400b800207b434580190002002c03b806500b200342e485130142187406e8071001e17ec15e801300b6000c0ea8101009202dc23b847d08f6078c018803308ca115427380b3028603d4098802080270af403880dd013a0864025802308be03f408081fd0242151c157812505d60f64060400f81aa01641488109016201d4187810d005203e2005c68b00320004006800b0012187422384f90bf6144c050800505de0af403b80dd001e0c24070806508ee0122007c0190766010c250400981aa016414881090162102c16b82e3019e00d400483eb021a00740e6400b803200340058001001e18741d985fb0a2602842c6854702660d3403384b900c6117c10c400f8032003400580010c3a0ecc0078347014216342a3806700c9003e08482e305ae0104004805e801b035400080ef0019002e06a800101a6052c006800f028217ec28980a100b600b4005400f8296034c06a810905ae0b8c004803a801b016406c809101d202ec029400180ae188c0178000800f0eb40a9400182ae006400080d50252001c0538577001e003400982830106048c06d8017011601ec14f83fd0762043c0a680e700de0dec1bb803d027a0134097803f017a0b7c1234017827e0fa414a81130359004e007812901aa03cc35c8115002e0f941f483e1052a044c0458111004a00dc1118012806f091c15082f4804b00641bd837701f602e405f80af0279003600c800d000e029c0008577001e017c1a38089025203540278025059a0a0c30e83b300aa0e3402e402580320004044804f001a001c0538577001e017c1a380d501e61ae408a801707ca0fa404c807901fe05f41d980930792009411084b70a26011c226858d0ce20cea006c577001e151a003c0190002022409480d5052204240588151059a00340278577006e01ec003806d010201e41d9834d01fe015402ec50902fa129202ac0eb0245013e221861c801b0a440a88129011e021403a814900120034046400180ae188c000802f82ae027c2bb40018c46055c043817b00fa017428985470bf600042c68197005e1124222861d00de02b402781c6805f00642898547000216340688197057a037400185c909f200bc03780ad038e013c30e820d071a) (q (ReplayFast.packedGroup 2 0x5c34440058d160064006861d0766111c0018005069a02842e484f90016000406a80090026078c2fd84e705de01cc26d84d909ae123423a846b000e05f402283c907960e1c13f8097040a080c18182cf018a0afa003c0d50036041c00a81470216001a006c00d0141000e0508011003e1a2400c800100ca) (ReplayFast.packedGroup 1 0x308057000207b4007800103da002c00080590142000c01c800d000a019405680a5003a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478474 : (runProg 5 (evenMask 217) (s2478474,get4 s2478474 0) p2478474).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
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
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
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
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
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
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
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
  intro h32 h58 h60 h92 h94 h100 h108 h122 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478474 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1566,(R u121 Z3036 121),Z4147⟩,⟨Z481,(R Z2034 u36 36),Z3572,Z481⟩,⟨Z875,Z2432,Z3938,Z875⟩,⟨Z1215,(R u101 Z2742 101),Z4034,Z1215⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u37 (R u1 Z1672 1) 37),(R u121 Z3143 121),Z4164⟩,⟨Z525,Z2161,Z3758,Z525⟩,⟨Z912,Z2541,Z3972,Z912⟩,⟨(R u121 Z1277 121),Z2793,Z4061,(R u121 Z1277 121)⟩⟩,⟨⟨Z261,(R u100 Z1860 100),(R Z3262 u128 128),Z261⟩,⟨Z602,(R u101 Z2304 101),Z3861,Z602⟩,⟨Z970,Z2643,Z3993,Z970⟩,⟨Z1385,Z2857,Z4088,Z1385⟩⟩,⟨⟨(R u71 Z369 71),(R u101 (R Z1904 u69 69) 101),Z3433,(R u71 Z369 71)⟩,⟨Z787,Z2371,Z3902,Z787⟩,⟨Z1028,Z2684,Z4016,Z1028⟩,⟨(R u94 Z1528 94),(R u121 Z2940 121),(R Z4126 u60 60),(R u94 Z1528 94)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1572,(R u121 Z3040 121),Z4152⟩,⟨Z485,(R u100 Z2054 100),Z3578,Z485⟩,⟨Z882,Z2460,Z3947,Z882⟩,⟨Z1224,Z2764,Z4044,Z1224⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u101 (R u65 Z1704 65) 101),Z3192,(R u71 (R u65 Z125 65) 71)⟩,⟨Z538,(R Z2168 u122 122),Z3763,Z538⟩,⟨Z917,Z2580,Z3978,Z917⟩,⟨(R (R Z1309 u25 25) u30 30),Z2798,(R Z4066 u32 32),(R (R Z1309 u25 25) u30 30)⟩⟩,⟨⟨(R u71 Z319 71),(R u100 Z1867 100),Z3278,(R u71 Z319 71)⟩,⟨(R Z647 u69 69),(R u101 Z2313 101),Z3875,(R Z647 u69 69)⟩,⟨Z996,Z2648,Z3997,Z996⟩,⟨(R Z1390 u92 92),Z2881,(R Z4097 u60 60),(R Z1390 u92 92)⟩⟩,⟨⟨Z436,(R u101 Z1937 101),Z3452,Z436⟩,⟨Z798,Z2379,(R Z3910 u32 32),Z798⟩,⟨Z1076,Z2688,Z4021,Z1076⟩,⟨(R u94 Z1537 94),(R u121 Z2944 121),Z4130,(R u94 Z1537 94)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1586,(R (R (R (R Z3101 u92 92) u108 108) u122 122) u128 128),Z4156⟩,⟨Z489,(R u121 Z2093 121),Z3651,Z489⟩,⟨Z899,(R (R Z2486 u108 108) u128 128),Z3956,Z899⟩,⟨Z1228,Z2771,Z4049,Z1228⟩⟩,⟨⟨Z155,(R u100 Z1754 100),(R (R Z3232 u59 59) u61 61),Z155⟩,⟨Z546,(R Z2195 u59 59),Z3789,Z546⟩,⟨Z924,(R Z2591 u122 122),Z3982,Z924⟩,⟨(R (R Z1363 u25 25) u59 59),Z2807,(R Z4071 u32 32),(R (R Z1363 u25 25) u59 59)⟩⟩,⟨⟨(R u71 Z327 71),(R u37 (R Z1888 u5 5) 37),Z3322,(R u71 Z327 71)⟩,⟨(R u71 Z736 71),Z2345,Z3881,(R u71 Z736 71)⟩,⟨Z1003,Z2674,(R Z4002 u32 32),Z1003⟩,⟨Z1397,(R Z2906 u128 128),Z4115,Z1397⟩⟩,⟨⟨Z452,(R u37 (R u7 Z1974 7) 37),Z3512,Z452⟩,⟨Z806,Z2389,Z3926,Z806⟩,⟨(R u71 Z1161 71),(R u100 Z2692 100),Z4026,(R u71 Z1161 71)⟩,⟨(R u94 Z1542 94),(R u58 (R u57 Z2953 57) 58),(R Z4137 u60 60),(R u94 Z1542 94)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1592,(R u121 Z3136 121),Z4160⟩,⟨Z497,(R u121 Z2106 121),Z3716,Z497⟩,⟨Z908,(R u121 Z2523 121),Z3960,Z908⟩,⟨(R u121 Z1270 121),Z2786,Z4056,(R u121 Z1270 121)⟩⟩,⟨⟨Z184,Z1765,(R (R Z3237 u59 59) u61 61),Z184⟩,⟨Z577,(R Z2220 u108 108),Z3827,Z577⟩,⟨Z952,(R (R Z2615 u49 49) u59 59),Z3989,Z952⟩,⟨(R (R Z1367 u25 25) u59 59),Z2841,(R Z4075 u32 32),(R (R Z1367 u25 25) u59 59)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u101 Z1892 101),Z3384,(R u71 (R Z333 u69 69) 71)⟩,⟨(R u71 Z749 71),Z2362,Z3885,(R u71 Z749 71)⟩,⟨(R Z1021 u92 92),(R u100 Z2679 100),Z4011,(R Z1021 u92 92)⟩,⟨(R (R (R Z1469 u25 25) u30 30) u61 61),(R u121 Z2936 121),Z4121,(R (R (R Z1469 u25 25) u30 30) u61 61)⟩⟩,⟨⟨Z473,(R u101 (R u71 Z2000 71) 101),Z3564,Z473⟩,⟨(R u65 Z845 65),Z2420,(R Z3933 u60 60),(R u65 Z845 65)⟩,⟨Z1177,(R u101 Z2734 101),Z4030,Z1177⟩,⟨(R u94 Z1546 94),(R u121 Z3026 121),Z4143,(R u94 Z1546 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1568,(R u121 Z3037 121),Z4149⟩,⟨Z482,(R u100 Z2048 100),Z3574,Z482⟩,⟨Z876,Z2435,Z3942,Z876⟩,⟨Z1217,Z2748,(R Z4035 u32 32),Z1217⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u101 (R u65 Z1692 65) 101),(R u121 Z3144 121),(R Z4165 u60 60)⟩,⟨Z529,(R (R Z2164 u108 108) u122 122),Z3759,Z529⟩,⟨Z913,Z2568,Z3974,Z913⟩,⟨(R u121 Z1279 121),Z2795,(R Z4062 u60 60),(R u121 Z1279 121)⟩⟩,⟨⟨Z264,(R u100 Z1863 100),Z3266,Z264⟩,⟨Z605,(R u101 Z2307 101),Z3868,Z605⟩,⟨Z992,Z2644,Z3994,Z992⟩,⟨Z1387,Z2859,Z4090,Z1387⟩⟩,⟨⟨(R u71 Z370 71),(R u37 Z1908 37),Z3434,(R u71 Z370 71)⟩,⟨Z790,Z2372,Z3904,Z790⟩,⟨(R Z1070 u69 69),(R u100 Z2685 100),Z4017,(R Z1070 u69 69)⟩,⟨(R u94 Z1530 94),(R u121 Z2941 121),(R Z4127 u60 60),(R u94 Z1530 94)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1580,(R u121 Z3041 121),Z4153⟩,⟨Z486,(R u100 Z2055 100),Z3579,Z486⟩,⟨Z892,Z2461,Z3950,Z892⟩,⟨Z1225,Z2766,Z4046,Z1225⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u100 Z1750 100),(R u94 Z3204 94),(R u71 (R u65 Z126 65) 71)⟩,⟨Z540,(R (R Z2169 u108 108) u122 122),Z3764,Z540⟩,⟨Z919,Z2583,Z3979,Z919⟩,⟨Z1322,Z2803,(R Z4068 u32 32),Z1322⟩⟩,⟨⟨(R u71 Z320 71),(R (R u100 Z1868 100) u108 108),Z3318,(R u71 Z320 71)⟩,⟨Z652,Z2325,Z3877,Z652⟩,⟨Z997,Z2651,Z3998,Z997⟩,⟨(R Z1391 u92 92),Z2884,(R Z4098 u60 60),(R Z1391 u92 92)⟩⟩,⟨⟨Z440,(R u101 Z1939 101),Z3477,Z440⟩,⟨Z801,Z2382,Z3914,Z801⟩,⟨(R Z1102 u30 30),(R u100 Z2689 100),Z4023,(R Z1102 u30 30)⟩,⟨(R u94 Z1538 94),(R (R u121 Z2945 121) u122 122),Z4133,(R u94 Z1538 94)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1588,(R (R (R Z3102 u92 92) u108 108) u122 122),Z4157⟩,⟨Z492,(R u121 Z2096 121),Z3661,Z492⟩,⟨Z904,(R (R Z2487 u108 108) u128 128),(R Z3957 u60 60),Z904⟩,⟨Z1229,Z2780,(R Z4050 u32 32),Z1229⟩⟩,⟨⟨Z158,Z1755,(R (R Z3233 u59 59) u61 61),Z158⟩,⟨Z569,(R Z2217 u108 108),Z3791,Z569⟩,⟨Z926,(R Z2592 u122 122),Z3983,Z926⟩,⟨(R (R Z1364 u25 25) u59 59),Z2811,(R Z4072 u32 32),(R (R Z1364 u25 25) u59 59)⟩⟩,⟨⟨(R u71 Z328 71),(R u101 Z1889 101),Z3328,(R u71 Z328 71)⟩,⟨(R u71 Z740 71),Z2356,Z3882,(R u71 Z740 71)⟩,⟨(R Z1017 u92 92),Z2675,Z4004,(R Z1017 u92 92)⟩,⟨Z1402,(R Z2910 u128 128),Z4117,Z1402⟩⟩,⟨⟨Z469,(R u101 (R u71 Z1988 71) 101),Z3515,Z469⟩,⟨Z811,Z2392,Z3928,Z811⟩,⟨(R u71 Z1169 71),(R u100 Z2693 100),Z4027,(R u71 Z1169 71)⟩,⟨(R u94 Z1543 94),(R u58 (R u57 Z2954 57) 58),Z4138,(R u94 Z1543 94)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1598,(R u121 Z3137 121),Z4161⟩,⟨Z500,(R u121 Z2109 121),Z3719,Z500⟩,⟨Z909,(R u121 Z2525 121),Z3963,Z909⟩,⟨(R u121 Z1271 121),Z2790,Z4057,(R u121 Z1271 121)⟩⟩,⟨⟨(R u100 Z186 100),(R Z1787 u36 36),(R Z3259 u128 128),(R u100 Z186 100)⟩,⟨(R (R Z596 u92 92) u108 108),(R Z2221 u108 108),Z3829,(R (R Z596 u92 92) u108 108)⟩,⟨Z966,(R (R Z2616 u49 49) u59 59),Z3990,Z966⟩,⟨Z1378,Z2853,(R (R Z4076 u32 32) u60 60),Z1378⟩⟩,⟨⟨Z334,(R u101 Z1896 101),Z3385,Z334⟩,⟨(R u71 Z751 71),Z2366,Z3886,(R u71 Z751 71)⟩,⟨(R Z1022 u92 92),(R u100 Z2681 100),Z4013,(R Z1022 u92 92)⟩,⟨(R (R (R Z1470 u25 25) u30 30) u61 61),(R u121 Z2937 121),Z4123,(R (R (R Z1470 u25 25) u30 30) u61 61)⟩⟩,⟨⟨Z476,Z2011,Z3568,Z476⟩,⟨Z859,Z2424,(R Z3934 u60 60),Z859⟩,⟨Z1182,(R u101 Z2736 101),(R Z4031 u60 60),Z1182⟩,⟨(R u94 Z1551 94),(R u121 Z3027 121),(R Z4144 u60 60),(R u94 Z1551 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1569,(R u121 Z3038 121),(R Z4150 u60 60)⟩,⟨Z483,(R u100 Z2049 100),Z3575,Z483⟩,⟨Z877,Z2457,Z3944,Z877⟩,⟨Z1219,Z2753,Z4040,Z1219⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u101 (R u65 Z1698 65) 101),Z3158,(R Z4166 u60 60)⟩,⟨Z531,(R (R Z2166 u108 108) u122 122),Z3760,Z531⟩,⟨Z915,Z2574,Z3976,Z915⟩,⟨(R u121 Z1280 121),Z2796,Z4063,(R u121 Z1280 121)⟩⟩,⟨⟨Z267,(R (R u100 Z1865 100) u108 108),Z3267,Z267⟩,⟨Z609,(R u101 Z2310 101),Z3873,Z609⟩,⟨Z994,Z2645,Z3995,Z994⟩,⟨(R Z1388 u92 92),Z2862,Z4092,(R Z1388 u92 92)⟩⟩,⟨⟨(R u65 Z415 65),(R u101 Z1932 101),Z3437,(R u65 Z415 65)⟩,⟨Z794,Z2373,Z3906,Z794⟩,⟨(R Z1072 u69 69),Z2686,Z4018,(R Z1072 u69 69)⟩,⟨(R u94 Z1531 94),(R u121 Z2942 121),Z4128,(R u94 Z1531 94)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1584,(R (R (R Z3099 u108 108) u122 122) u128 128),Z4154⟩,⟨Z487,(R u100 Z2056 100),Z3596,Z487⟩,⟨Z894,Z2463,Z3953,Z894⟩,⟨Z1226,Z2768,(R Z4047 u60 60),Z1226⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u100 Z1752 100),(R (R Z3205 u122 122) u128 128),(R u71 (R u65 Z127 65) 71)⟩,⟨Z541,Z2170,Z3784,Z541⟩,⟨Z921,(R Z2588 u122 122),Z3980,Z921⟩,⟨(R (R Z1338 u92 92) u122 122),Z2804,(R Z4069 u32 32),(R (R Z1338 u92 92) u122 122)⟩⟩,⟨⟨(R u71 Z321 71),(R (R u100 Z1869 100) u108 108),Z3319,(R u71 Z321 71)⟩,⟨(R Z675 u30 30),Z2329,Z3878,(R Z675 u30 30)⟩,⟨Z999,Z2654,Z3999,Z999⟩,⟨(R Z1392 u92 92),Z2885,Z4101,(R Z1392 u92 92)⟩⟩,⟨⟨Z441,(R u37 (R u7 Z1962 7) 37),Z3508,Z441⟩,⟨Z803,Z2383,Z3920,Z803⟩,⟨(R u94 Z1111 94),(R u100 Z2690 100),Z4024,(R u94 Z1111 94)⟩,⟨(R u94 Z1539 94),(R u58 (R u57 Z2951 57) 58),Z4134,(R u94 Z1539 94)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1589,(R (R (R (R Z3104 u92 92) u108 108) u122 122) u128 128),Z4158⟩,⟨Z493,(R u121 Z2100 121),Z3663,Z493⟩,⟨Z905,(R u121 Z2516 121),Z3958,Z905⟩,⟨Z1231,Z2781,Z4052,Z1231⟩⟩,⟨⟨Z179,Z1758,(R (R Z3234 u59 59) u61 61),Z179⟩,⟨Z571,(R Z2218 u108 108),Z3792,Z571⟩,⟨Z945,(R Z2593 u122 122),(R Z3984 u32 32),Z945⟩,⟨(R (R Z1365 u25 25) u59 59),Z2813,(R Z4073 u32 32),(R (R Z1365 u25 25) u59 59)⟩⟩,⟨⟨(R u71 Z330 71),(R u101 Z1890 101),Z3335,(R u71 Z330 71)⟩,⟨(R u71 Z742 71),Z2358,Z3883,(R u71 Z742 71)⟩,⟨(R Z1018 u92 92),(R u100 Z2676 100),Z4008,(R Z1018 u92 92)⟩,⟨Z1408,(R Z2911 u128 128),Z4119,Z1408⟩⟩,⟨⟨Z470,(R u101 (R u71 Z1997 71) 101),Z3534,Z470⟩,⟨(R (R Z833 u25 25) u49 49),Z2412,Z3930,(R (R Z833 u25 25) u49 49)⟩,⟨(R u71 Z1171 71),(R u37 Z2703 37),Z4028,(R u71 Z1171 71)⟩,⟨(R u94 Z1544 94),(R u58 (R u57 Z2955 57) 58),Z4139,(R u94 Z1544 94)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u94 Z1634 94),(R u121 Z3138 121),(R Z4162 u60 60)⟩,⟨Z503,Z2117,Z3722,Z503⟩,⟨Z910,(R u121 Z2529 121),(R Z3965 u32 32),Z910⟩,⟨(R u121 Z1274 121),Z2791,Z4059,(R u121 Z1274 121)⟩⟩,⟨⟨(R u100 Z187 100),(R u100 Z1799 100),(R Z3260 u128 128),(R u100 Z187 100)⟩,⟨(R (R Z597 u92 92) u108 108),Z2230,Z3830,(R (R Z597 u92 92) u108 108)⟩,⟨Z968,(R (R Z2620 u49 49) u59 59),Z3991,Z968⟩,⟨Z1381,Z2855,(R Z4077 u32 32),Z1381⟩⟩,⟨⟨(R u71 Z365 71),(R u101 Z1898 101),Z3390,(R u71 Z365 71)⟩,⟨Z771,Z2367,Z3896,Z771⟩,⟨Z1023,Z2682,(R Z4014 u60 60),Z1023⟩,⟨Z1499,(R u121 Z2938 121),Z4124,Z1499⟩⟩,⟨⟨Z479,Z2025,Z3569,Z479⟩,⟨Z864,Z2427,Z3936,Z864⟩,⟨Z1195,(R u101 Z2738 101),Z4032,Z1195⟩,⟨Z1553,(R u121 Z3028 121),Z4145,Z1553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1571,(R u121 Z3039 121),Z4151⟩,⟨Z484,Z2053,Z3577,Z484⟩,⟨Z881,Z2458,(R Z3945 u32 32),Z881⟩,⟨Z1223,Z2757,Z4043,Z1223⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u101 (R u65 Z1703 65) 101),(R (R Z3182 u30 30) u61 61),Z4167⟩,⟨Z535,(R (R Z2167 u108 108) u122 122),Z3762,Z535⟩,⟨Z916,Z2579,(R Z3977 u60 60),Z916⟩,⟨Z1288,Z2797,Z4064,Z1288⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R (R u100 Z1866 100) u108 108),Z3272,(R u7 (R Z317 u5 5) 7)⟩,⟨Z638,(R u101 Z2311 101),Z3874,Z638⟩,⟨Z995,Z2647,(R Z3996 u60 60),Z995⟩,⟨(R Z1389 u92 92),Z2880,Z4096,(R Z1389 u92 92)⟩⟩,⟨⟨(R u65 Z421 65),(R u101 Z1934 101),Z3439,(R u65 Z421 65)⟩,⟨Z796,Z2374,Z3908,Z796⟩,⟨(R Z1074 u69 69),(R u100 Z2687 100),(R Z4019 u32 32),(R Z1074 u69 69)⟩,⟨(R u94 Z1533 94),(R u121 Z2943 121),Z4129,(R u94 Z1533 94)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1585,(R (R (R Z3100 u92 92) u122 122) u128 128),(R Z4155 u60 60)⟩,⟨Z488,Z2061,Z3620,Z488⟩,⟨Z897,(R (R Z2482 u108 108) u128 128),Z3954,Z897⟩,⟨Z1227,Z2769,Z4048,Z1227⟩⟩,⟨⟨Z141,(R u100 Z1753 100),Z3211,Z141⟩,⟨Z544,(R (R Z2193 u41 41) u59 59),Z3787,Z544⟩,⟨Z922,(R Z2589 u122 122),Z3981,Z922⟩,⟨Z1341,Z2806,(R Z4070 u32 32),Z1341⟩⟩,⟨⟨(R u71 Z322 71),(R (R u100 Z1870 100) u108 108),Z3321,(R u71 Z322 71)⟩,⟨(R Z678 u30 30),Z2333,Z3880,(R Z678 u30 30)⟩,⟨Z1002,Z2660,Z4000,Z1002⟩,⟨Z1396,Z2888,Z4102,Z1396⟩⟩,⟨⟨Z451,(R u37 (R u7 Z1971 7) 37),Z3509,Z451⟩,⟨Z804,Z2388,Z3924,Z804⟩,⟨(R u94 Z1120 94),Z2691,Z4025,(R u94 Z1120 94)⟩,⟨(R u94 Z1541 94),(R u58 (R u57 Z2952 57) 58),Z4136,(R u94 Z1541 94)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1590,(R u121 Z3132 121),(R Z4159 u60 60)⟩,⟨Z496,(R u121 Z2102 121),Z3689,Z496⟩,⟨Z906,(R u121 Z2519 121),Z3959,Z906⟩,⟨(R u121 Z1265 121),Z2784,Z4055,(R u121 Z1265 121)⟩⟩,⟨⟨(R u100 Z183 100),Z1763,(R Z3236 u59 59),(R u100 Z183 100)⟩,⟨Z572,(R Z2219 u108 108),Z3826,Z572⟩,⟨Z948,Z2594,Z3986,Z948⟩,⟨(R Z1366 u59 59),Z2839,(R Z4074 u32 32),(R Z1366 u59 59)⟩⟩,⟨⟨(R u71 Z332 71),(R u101 Z1891 101),Z3339,(R u71 Z332 71)⟩,⟨(R u71 Z748 71),Z2361,Z3884,(R u71 Z748 71)⟩,⟨(R Z1020 u92 92),Z2678,Z4010,(R Z1020 u92 92)⟩,⟨Z1447,(R u121 Z2935 121),Z4120,Z1447⟩⟩,⟨⟨Z472,(R u101 (R u71 Z1999 71) 101),Z3563,Z472⟩,⟨(R u65 Z840 65),Z2414,Z3932,(R u65 Z840 65)⟩,⟨(R u71 Z1172 71),(R u101 Z2729 101),Z4029,(R u71 Z1172 71)⟩,⟨(R u94 Z1545 94),(R u58 (R u57 Z2956 57) 58),Z4141,(R u94 Z1545 94)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z1657 u92 92) u128 128),(R u121 Z3142 121),Z4163⟩,⟨Z522,Z2150,Z3739,Z522⟩,⟨Z911,(R u121 Z2532 121),Z3971,Z911⟩,⟨(R u121 Z1276 121),Z2792,Z4060,(R u121 Z1276 121)⟩⟩,⟨⟨Z188,Z1817,(R Z3261 u128 128),Z188⟩,⟨(R (R Z598 u92 92) u108 108),(R (R Z2299 u41 41) u61 61),Z3832,(R (R Z598 u92 92) u108 108)⟩,⟨Z969,Z2642,Z3992,Z969⟩,⟨Z1384,Z2856,(R Z4078 u32 32),Z1384⟩⟩,⟨⟨(R u71 Z367 71),(R u101 Z1901 101),Z3432,(R u71 Z367 71)⟩,⟨Z776,Z2369,Z3900,Z776⟩,⟨Z1025,(R u100 Z2683 100),Z4015,Z1025⟩,⟨(R u94 Z1527 94),(R u121 Z2939 121),Z4125,(R u94 Z1527 94)⟩⟩,⟨⟨Z480,Z2031,Z3570,Z480⟩,⟨Z865,Z2430,Z3937,Z865⟩,⟨Z1213,(R u101 Z2740 101),Z4033,Z1213⟩,⟨Z1564,(R u121 Z3029 121),Z4146,Z1564⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2478474 ok2478474)
