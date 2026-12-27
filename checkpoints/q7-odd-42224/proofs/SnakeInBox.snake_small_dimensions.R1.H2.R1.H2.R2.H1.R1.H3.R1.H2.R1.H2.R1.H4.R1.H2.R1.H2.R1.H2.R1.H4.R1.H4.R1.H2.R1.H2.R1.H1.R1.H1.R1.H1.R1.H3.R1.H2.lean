import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2482640 : Store4 := (node (node (node (node (node (lf 1204357) (lf 3288719403) (lf 1761367) (lf 17114816731)) (node (lf 5704687637) (lf 3557179412) (lf 1144036915530088606) (lf 3277151)) (node (lf 10805829787) (lf 35738356244511) (lf 128108608659625) (lf 1490998)) (node (lf 8412526040113757855876) (lf 128107668971721) (lf 1974385) (lf 139654889193596))) (node (node (lf 1188972293469110281) (lf 16040583343) (lf 119311441764505) (lf 16980484317)) (node (lf 100615582834835) (lf 531458844581478422) (lf 123709622460577) (lf 116558433779736)) (node (lf 4362346513) (lf 140200686117039) (lf 16040943843) (lf 138550948364346)) (node (lf 1035927981531660455) (lf 13758931085) (lf 141303419314385) (lf 1035927981531660455))) (node (node (lf 112159850864772) (lf 106114751783081) (lf 14967070875) (lf 1153061709118554302)) (node (lf 88520954929301) (lf 106115288703145) (lf 7248584740) (lf 125355600674856)) (node (lf 12013838499) (lf 12953575609) (lf 130307900350637) (lf 1884262)) (node (lf 128104447385737) (lf 132506252353681) (lf 2056419) (lf 128104447385737))) (node (node (lf 11879587985) (lf 3691421747) (lf 1008927827197329612) (lf 1157563658807279808)) (node (lf 7969822186296669536392) (lf 12953542837) (lf 1892455) (lf 138550008840236)) (node (lf 99517413499043) (lf 125908377182341) (lf 1648386740367253550) (lf 123159664394326)) (node (lf 129205167022243) (lf 6174711828) (lf 974903) (lf 129205167022243)))) (node (node (node (lf 9463472261) (lf 4228243495) (lf 64877494984726) (lf 2072701)) (node (lf 99516071190661) (lf 12416622771) (lf 53332622835744) (lf 3309935)) (node (lf 10671579287) (lf 69823350956087) (lf 132506789388489) (lf 123157516910646)) (node (lf 1324114368627277863) (lf 8560262138234951729288) (lf 62129789829200) (lf 1324114368627277863))) (node (node (lf 110511187370117) (lf 35737416622121) (lf 123709622493385) (lf 572024230805094494)) (node (lf 118209782161559) (lf 105015642742935) (lf 9445746397716005126304) (lf 131951596797976)) (node (lf 53330676293649) (lf 140200551866543) (lf 16846250155) (lf 117660629778496)) (node (lf 22542605918217) (lf 8707854109071898083468) (lf 8892402629997261095088) (lf 22542605918217))) (node (node (lf 1433745) (lf 97318390276241) (lf 1810525) (lf 141304359002353)) (node (lf 101715631349911) (lf 864792845495992488) (lf 130307497681093) (lf 139649252048936)) (node (lf 12013887651) (lf 141300197744817) (lf 132507057823917) (lf 116561655005256)) (node (lf 8560118009301034123428) (lf 1080987069898653840) (lf 1859763) (lf 8560118009301034123428))) (node (node (lf 10134659219) (lf 12282405043) (lf 1576329145188270110) (lf 3244303)) (node (lf 102265185853586) (lf 16980074677) (lf 64878568857638) (lf 105565196386356)) (node (lf 95119098552453) (lf 127008023060679) (lf 132507192090799) (lf 138552827412566)) (node (lf 1053944579064422562) (lf 121510330785989) (lf 7986798679) (lf 1053944579064422562)))) (node (node (node (lf 10000375941) (lf 11879702695) (lf 118211661586583) (lf 8389492828)) (node (lf 810731505810817156) (lf 12148056213) (lf 123710025212065) (lf 92369177608216)) (node (lf 14966579351) (lf 96114251522628260181950494) (lf 1080992019110461640) (lf 105565599039546)) (node (lf 100617059377319) (lf 1925325) (lf 132507192107241) (lf 100617059377319))) (node (node (lf 110512261177481) (lf 62126769446957) (lf 1008925627905638600) (lf 572022031244836926)) (node (lf 819742003801809042) (lf 855785096552431766) (lf 15772459235) (lf 100066832859176)) (node (lf 106113677861009) (lf 7084410014100092207262) (lf 62129722662957) (lf 131954281152576)) (node (lf 97318121824421) (lf 1513271053890756624) (lf 1007735) (lf 97318121824421))) (node (node (lf 3288473609) (lf 132503030833297) (lf 8389369941) (lf 141304358904001)) (node (lf 101715631349909) (lf 279255615845777434) (lf 128108474179749) (lf 105564659515436)) (node (lf 29140078370853) (lf 9445602264933327044768) (lf 139104127590605) (lf 139651399532616)) (node (lf 8560118009301034107016) (lf 14698602707) (lf 16980549845) (lf 8560118009301034107016))) (node (node (lf 12013723795) (lf 12550856883) (lf 140202833862871) (lf 3195173)) (node (lf 2214813717) (lf 16980123821) (lf 131407143297191) (lf 117659824472116)) (node (lf 125905424130181) (lf 1646665) (lf 140203773485287) (lf 131956428636256)) (node (lf 11611234469) (lf 119311307415701) (lf 8523849851) (lf 11611234469)))) (node (node (node (lf 13221666949) (lf 12819226795) (lf 972895731106496662) (lf 17249050861)) (node (lf 47832447000599) (lf 279253416822489110) (lf 123709890961617) (lf 102264782405656)) (node (lf 4362346527) (lf 140200686117051) (lf 16040960235) (lf 117660227125306)) (node (lf 127005875298467) (lf 14832771277) (lf 132507192074449) (lf 127005875298467))) (node (node (lf 900812294115631236) (lf 91882494582086001678942224) (lf 14832853203) (lf 141304358756543)) (node (lf 1253401) (lf 101717107974297) (lf 15772442787) (lf 109962437656616)) (node (lf 864779649745617040) (lf 1581121) (lf 132507057873125) (lf 1736788)) (node (lf 128104984289447) (lf 132505178579089) (lf 2056437) (lf 128104984289447))) (node (node (lf 9731940489) (lf 132504104607889) (lf 123709890928845) (lf 141304224555201)) (node (lf 119309428072601) (lf 12819325107) (lf 8707908163813707907236) (lf 123156845821996)) (node (lf 1315106069726691365) (lf 117111478853765) (lf 8855504637150434525356) (lf 126458065109076)) (node (lf 102815948431523) (lf 1744981) (lf 16443416757) (lf 102815948431523))) (node (node (lf 1220629) (lf 12550824083) (lf 140202699612319) (lf 3178801)) (node (lf 2214846491) (lf 138550948823212) (lf 1071984270166769830) (lf 138550545711156)) (node (lf 125906229436549) (lf 5369307144) (lf 1080995317913796782) (lf 139653278580836)) (node (lf 11611185293) (lf 9003002018649834406036) (lf 16980599019) (lf 11611185293))))) (node (node (node (node (lf 1335429) (lf 3288719399) (lf 7919616087) (lf 17114816699)) (node (lf 99516071190675) (lf 29140413874196) (lf 1843297) (lf 3318163)) (node (lf 10805829783) (lf 69823350956091) (lf 132506789404873) (lf 109963377180726)) (node (lf 1368103) (lf 8560262142083443769540) (lf 62129856946257) (lf 1368103))) (node (node (lf 84122371432581) (lf 8781505959783715651750) (lf 123709622509769) (lf 9445872513900345131228)) (node (lf 118207768879251) (lf 4353710854812276670486) (lf 9445746397716005191888) (lf 117657945423896)) (node (lf 6510092321) (lf 140200686117023) (lf 16846282987) (lf 1572928)) (node (lf 1035927981531652258) (lf 15906611405) (lf 132506789224625) (lf 1035927981531652258))) (node (node (lf 112161729912964) (lf 132503030849705) (lf 14698569883) (lf 1153061709118423230)) (node (lf 84122774184073) (lf 106115288703129) (lf 827428) (lf 126455112319016)) (node (lf 11476983971) (lf 12953575601) (lf 139104127639725) (lf 1966192)) (node (lf 128105521225897) (lf 1080987069898653896) (lf 2056403) (lf 128105521225897))) (node (node (lf 14027071633) (lf 3959857203) (lf 1135028616763703500) (lf 3293449)) (node (lf 7969822190145161576584) (lf 12953542829) (lf 7919747175) (lf 139649520484396)) (node (lf 125905692565667) (lf 954875284611965060) (lf 1648386740300070958) (lf 125358687682646)) (node (lf 837765199746654370) (lf 6174711828) (lf 8523800679) (lf 837765199746654370)))) (node (node (node (lf 10000343173) (lf 7449468967) (lf 122610110881991) (lf 8389607532)) (node (lf 117108257235077) (lf 99517816152213) (lf 53332488618016) (lf 3252619)) (node (lf 12819095707) (lf 69823350956079) (lf 132506789388457) (lf 125356540198966)) (node (lf 96218610196643) (lf 8560262142083443769480) (lf 62129789829168) (lf 96218610196643))) (node (node (lf 110512261111941) (lf 62126769446959) (lf 123709622493337) (lf 572024230805094462)) (node (lf 100615985488019) (lf 855785096552530086) (lf 9445746397715736690848) (lf 138548666662936)) (node (lf 106113677910169) (lf 140200551866527) (lf 9224444023324234498218) (lf 123158187999296)) (node (lf 26391030841380) (lf 1712209) (lf 9445818464107209818288) (lf 26391030841380))) (node (node (lf 1433759) (lf 132503030833321) (lf 68725987057749) (lf 141304359002337)) (node (lf 119307817394327) (lf 864792845495992472) (lf 134706081112293) (lf 98967589650476)) (node (lf 15235113123) (lf 12953526449) (lf 139104396091597) (lf 117661166649416)) (node (lf 8560081976655523119240) (lf 14430150867) (lf 1728691) (lf 8560081976655523119240))) (node (node (lf 10403094675) (lf 12550840499) (lf 123710025195735) (lf 3260687)) (node (lf 119857371898002) (lf 16980074669) (lf 131407277777095) (lf 1474612)) (node (lf 125905692598437) (lf 14362935495) (lf 140203907735783) (lf 139652339056726)) (node (lf 1417261) (lf 121510330785941) (lf 7986798647) (lf 1417261)))) (node (node (node (lf 11074117765) (lf 12819243183) (lf 122609976533143) (lf 17249050875)) (node (lf 954846693886673028) (lf 9002839869819446395028) (lf 123710025179345) (lf 94568200896536)) (node (lf 14966841503) (lf 106115691405495) (lf 1049465172316979368) (lf 1523770)) (node (lf 127005338443943) (lf 1925339) (lf 141303419363565) (lf 127005338443943))) (node (node (lf 110512261243017) (lf 35737416572945) (lf 977398781112287384) (lf 141304358985951)) (node (lf 963857191877664914) (lf 855784546461073558) (lf 15369789603) (lf 102265856147496)) (node (lf 123705863905425) (lf 9371810785588751483038) (lf 68727060930605) (lf 138551351017536)) (node (lf 92919941079177) (lf 123709085556937) (lf 974899) (lf 92919941079177))) (node (node (lf 5435957257) (lf 106114751733905) (lf 123709890978005) (lf 141304358772929)) (node (lf 101715094446217) (lf 549473243359494186) (lf 130307497435301) (lf 1409068)) (node (lf 55528357437477) (lf 117111747322053) (lf 139104127590573) (lf 117661971955796)) (node (lf 1400875) (lf 14430134419) (lf 16980549813) (lf 1400875))) (node (node (lf 12013756563) (lf 12282388643) (lf 123710025162911) (lf 3309861)) (node (lf 6241394715) (lf 16980025517) (lf 1071984270166999238) (lf 125356405981236)) (node (lf 99517413499013) (lf 655433) (lf 140203773485231) (lf 126459138850916)) (node (lf 11611234445) (lf 121510330671253) (lf 8389615675) (lf 11611234445)))) (node (node (node (lf 13221798021) (lf 16040452267) (lf 999917878962077846) (lf 17249050845)) (node (lf 47832447049751) (lf 531458844581576742) (lf 141302345474257) (lf 105563317338136)) (node (lf 53330676293663) (lf 106115691372719) (lf 15906726115) (lf 123157785346106)) (node (lf 127005875364007) (lf 15906513101) (lf 132507057856721) (lf 127005875364007))) (node (node (lf 900812294652502148) (lf 97318524526761) (lf 16846135515) (lf 140204578693311)) (node (lf 17593863946260) (lf 106115288719529) (lf 1053968771944571042) (lf 116559507521576)) (node (lf 1008911880453079184) (lf 4362584112) (lf 139104396091627) (lf 1753174)) (node (lf 101716168335497) (lf 132506252353737) (lf 2007267) (lf 101716168335497))) (node (node (lf 10805715081) (lf 7084346957107568115856) (lf 139103322218709) (lf 141303419248833)) (node (lf 6789122479188201341064) (lf 12819325099) (lf 9003056068993060733092) (lf 125355869110316)) (node (lf 95119098552483) (lf 125907571875973) (lf 9298240007368015970476) (lf 131955623329876)) (node (lf 129204227498147) (lf 753749) (lf 1040503) (lf 129204227498147))) (node (node (lf 3556974613) (lf 6863008549520194945170) (lf 140202699579551) (lf 3195187)) (node (lf 4228128799) (lf 138551351476396) (lf 1071983720075411622) (lf 139650057355316)) (node (lf 6641602578041397330052) (lf 114912455614661) (lf 1144046262788374702) (lf 139653412798566)) (node (lf 15906218149) (lf 9002984002601856041108) (lf 16980599003) (lf 15906218149))))) (node (node (node (node (lf 1335443) (lf 4228259887) (lf 64877494984726) (lf 16846250171)) (node (lf 117108257235091) (lf 29140413874196) (lf 53332622934096) (lf 3195245)) (node (lf 12819112095) (lf 35738356211759) (lf 132506789404841) (lf 116560447045686)) (node (lf 56628540153895) (lf 7969930299079227113608) (lf 62129856946225) (lf 56628540153895))) (node (node (lf 92918464454789) (lf 1450033) (lf 123709622509721) (lf 2089087)) (node (lf 100615985504407) (lf 105015642841255) (lf 8302034753247350751392) (lf 123155503644696)) (node (lf 35736342700049) (lf 105015911309487) (lf 16040943787) (lf 109964048269376)) (node (lf 1384489) (lf 14832738445) (lf 9445818464107210014928) (lf 1384489))) (node (node (lf 148437157003280) (lf 132504104607919) (lf 16846119067) (lf 1153061708313116862)) (node (lf 119307280507029) (lf 101716973658265) (lf 7248584740) (lf 131952670539816)) (node (lf 12013854883) (lf 12953575585) (lf 139104396091621) (lf 2064508)) (node (lf 128105521160329) (lf 1008921229187940496) (lf 2056371) (lf 128105521160329))) (node (node (lf 14027202705) (lf 3959873587) (lf 1826911) (lf 3162383)) (node (lf 7969822190145161560200) (lf 16980123835) (lf 64878568857638) (lf 100067638165556)) (node (lf 125906229436579) (lf 1026932878649892996) (lf 132507192090855) (lf 126458199326806)) (node (lf 1053937981860438178) (lf 121510599237843) (lf 8523800663) (lf 1053937981860438178)))) (node (node (node (lf 11074084997) (lf 7449600047) (lf 122610110881943) (lf 8389607516)) (node (lf 117110136316053) (lf 12416622757) (lf 123710025212121) (lf 3187075)) (node (lf 14966579355) (lf 69823350956063) (lf 128108474212521) (lf 131953610063926)) (node (lf 100616656707747) (lf 8560262142083443753096) (lf 62129789599792) (lf 100616656707747))) (node (node (lf 92919001391241) (lf 35737416605737) (lf 119311307448473) (lf 572024230804963390)) (node (lf 118209782145171) (lf 855785096552530070) (lf 9445746396616225063072) (lf 94569274638376)) (node (lf 123705863954585) (lf 140200551833775) (lf 1941613) (lf 125357211287616)) (node (lf 26391030841352) (lf 62128917192777) (lf 9445818464106941382832) (lf 26391030841352))) (node (node (lf 11678236816) (lf 106114751766673) (lf 6510321749) (lf 141304359002305)) (node (lf 119307280507017) (lf 864792845361676440) (lf 130307766132933) (lf 100067101294636)) (node (lf 8338730055520019054755) (lf 12953526433) (lf 139104396091565) (lf 123158724870216)) (node (lf 8560118005452542083208) (lf 14698586323) (lf 1126034062429536434) (lf 8560118005452542083208))) (node (node (lf 12013707411) (lf 12148170915) (lf 140202833862875) (lf 3293455)) (node (lf 119859250970779) (lf 12953493677) (lf 131407277777063) (lf 109963242962996)) (node (lf 99517145063557) (lf 15436677319) (lf 132507192058031) (lf 125359358771296)) (node (lf 26941055082509) (lf 117112149942421) (lf 7986667575) (lf 26941055082509)))) (node (node (node (lf 13221601413) (lf 16040468655) (lf 999917878962176198) (lf 139105067180253)) (node (lf 954862087049461892) (lf 1499191) (lf 123710025179297) (lf 98966247473176)) (node (lf 8191210140627843104918) (lf 106115691405487) (lf 1080992019110232232) (lf 109963645616186)) (node (lf 127005875314855) (lf 15705260236) (lf 132507192107217) (lf 127005875314855))) (node (node (lf 756688309946753156) (lf 62126769446953) (lf 1008925627905540248) (lf 141304358887647)) (node (lf 963870386419859607) (lf 106115288719541) (lf 15772475619) (lf 105564391079976)) (node (lf 123708011454617) (lf 9371810785588483047582) (lf 68726792429613) (lf 139650862661696)) (node (lf 128104447402149) (lf 132506252353741) (lf 1007667) (lf 128104447402149))) (node (node (lf 3288604689) (lf 132504104607913) (lf 139103322218715) (lf 141304224686305)) (node (lf 119307280490633) (lf 549473243359494170) (lf 9003074085041039229124) (lf 116559775957036)) (node (lf 55528894308389) (lf 125907840344261) (lf 130307497500845) (lf 123159530176596)) (node (lf 96218878664867) (lf 14698569875) (lf 16443547861) (lf 96218878664867))) (node (node (lf 14161240211) (lf 12282388627) (lf 140202833862815) (lf 3227943)) (node (lf 6241394709) (lf 105565599989932) (lf 1071984270166999206) (lf 126455917625396)) (node (lf 125906229502117) (lf 598024) (lf 140203773452463) (lf 131956697071716)) (node (lf 11879686309) (lf 9003002018649834406084) (lf 8523833403) (lf 11879686309)))) (node (node (node (lf 1122313) (lf 12819226791) (lf 123709622509781) (lf 16980549869)) (node (lf 1252047979033116695) (lf 531458844581576726) (lf 141302345474209) (lf 1245208)) (node (lf 4362346521) (lf 106115691372703) (lf 16846266603) (lf 125356808634426)) (node (lf 819750800968704162) (lf 14832738501) (lf 132507057856689) (lf 819750800968704162))) (node (node (lf 112711552868493) (lf 106114751783085) (lf 14967070931) (lf 140203773386943)) (node (lf 17593863946248) (lf 106115288719513) (lf 1876069) (lf 117659019165736)) (node (lf 11208532131) (lf 4362584096) (lf 132507057873069) (lf 1835104)) (node (lf 128104984289445) (lf 123709085524113) (lf 2007251) (lf 128104984289445))) (node (node (lf 11879456905) (lf 8855234388183685070992) (lf 139103322218701) (lf 1157564759124345056)) (node (lf 7969714099905612644488) (lf 12819325083) (lf 9003074083391570215076) (lf 126455380754476)) (node (lf 99517145063587) (lf 125908377247941) (lf 1957999) (lf 138552693194836)) (node (lf 129205167038635) (lf 6174711828) (lf 974951) (lf 129205167038635))) (node (node (lf 5704458261) (lf 1482805) (lf 1008928926708973726) (lf 3277119)) (node (lf 4228112407) (lf 1564735) (lf 132506789404901) (lf 102266795671606)) (node (lf 8412526040113757855906) (lf 119311039013061) (lf 1144046262788341934) (lf 138554572243056)) (node (lf 15906218125) (lf 9003002017000365523092) (lf 16980598971) (lf 15906218125))))) (node (node (node (node (lf 10872832132) (lf 7449485359) (lf 7919558678) (lf 16846119099)) (node (lf 117110136283283) (lf 3557064724) (lf 53332622934048) (lf 3285391)) (node (lf 14966595743) (lf 35738356211743) (lf 128108608430249) (lf 117659958689846)) (node (lf 1324087980348211239) (lf 8560226109437932765320) (lf 62129722499121) (lf 1324087980348211239))) (node (node (lf 92919001325701) (lf 35737416622125) (lf 119311441666201) (lf 69826438225983)) (node (lf 118208171548823) (lf 100617327796375) (lf 9445746397716005191840) (lf 125354526933016)) (node (lf 53330676293657) (lf 140200551866551) (lf 15772442795) (lf 116561118134336)) (node (lf 26940786663461) (lf 15906480269) (lf 9445818464107210014896) (lf 26940786663461))) (node (node (lf 1302673) (lf 106114751766697) (lf 9224371956933029675162) (lf 1148555359906676926)) (node (lf 88520954929289) (lf 106115288604825) (lf 130307766132963) (lf 138549740404776)) (node (lf 15235080355) (lf 17248559295) (lf 132507057823949) (lf 2080894)) (node (lf 6789194545579406164104) (lf 1080978823225868432) (lf 1859795) (lf 6789194545579406164104))) (node (node (lf 7674638256168252833928) (lf 1378133375436881971) (lf 69825498701911) (lf 3211535)) (node (lf 120407194820755) (lf 12550840493) (lf 7919689766) (lf 102266661453876)) (node (lf 99517413531813) (lf 1026937276964839556) (lf 140203907735787) (lf 131955757547606)) (node (lf 1053944579064430763) (lf 119311307530437) (lf 8523800631) (lf 1053944579064430763)))) (node (node (node (lf 13221568645) (lf 11879702699) (lf 122609976631495) (lf 68727664902236)) (node (lf 117110136283269) (lf 12416622741) (lf 123710025212113) (lf 3219847)) (node (lf 12819095703) (lf 69823216705591) (lf 132506789159081) (lf 138550679928886)) (node (lf 127004935774371) (lf 1794253) (lf 62129655382064) (lf 127004935774371))) (node (node (lf 110511187435657) (lf 62125695672361) (lf 123709622395033) (lf 572024230268092478)) (node (lf 118209782210711) (lf 828762948696850582) (lf 15504023779) (lf 98967321215016)) (node (lf 123708011454623) (lf 140200551833759) (lf 68727060930661) (lf 126456722931776)) (node (lf 26391030824968) (lf 53331750363153) (lf 9445818463007429755056) (lf 26391030824968))) (node (node (lf 2214731785) (lf 132504104607917) (lf 8389402717) (lf 141304358904033)) (node (lf 88520954912905) (lf 1531963) (lf 130307766132901) (lf 102266124582956)) (node (lf 1351717) (lf 17248559281) (lf 132507057627309) (lf 138551887888456)) (node (lf 8560118009301034123400) (lf 14295916691) (lf 16980549861) (lf 8560118009301034123400))) (node (node (lf 10403111059) (lf 12148170899) (lf 123710025195679) (lf 3277079)) (node (lf 119859250946194) (lf 16980123829) (lf 128108608413863) (lf 116560312827956)) (node (lf 125906229469349) (lf 15436792007) (lf 140203907735727) (lf 126458870415456)) (node (lf 59926672416805) (lf 121510599237829) (lf 2056315) (lf 59926672416805)))) (node (node (node (lf 11074183301) (lf 11745452199) (lf 999917878962176150) (lf 141304224653533)) (node (lf 1237015) (lf 34638307581975) (lf 123710025113761) (lf 100065759117336)) (node (lf 1318945) (lf 106115691405471) (lf 1080992018976014504) (lf 116560715481146)) (node (lf 100617059360931) (lf 14027432133) (lf 141303419363561) (lf 100617059360931))) (node (node (lf 900803498022609028) (lf 62126769446929) (lf 14967087323) (lf 141304358887615)) (node (lf 963870386419851410) (lf 101717107974313) (lf 15504007331) (lf 1376296)) (node (lf 123708011454609) (lf 9371806279240076607646) (lf 1639371844329701420) (lf 1638472)) (node (lf 97318121824393) (lf 123709085556881) (lf 8188248114) (lf 97318121824393))) (node (node (lf 5436219409) (lf 132503030800529) (lf 139103053766869) (lf 141304224686273)) (node (lf 119309428007061) (lf 549473243359428634) (lf 9003074085041039229092) (lf 117659287601196)) (node (lf 55528894341157) (lf 125908377215173) (lf 139104127393965) (lf 125358553464916)) (node (lf 129204361732267) (lf 981902380739747986) (lf 16443547829) (lf 129204361732267))) (node (node (lf 7748434236364146507923) (lf 12550824099) (lf 140202699612375) (lf 3309863)) (node (lf 50579682525196) (lf 138551351525548) (lf 1044962122311188646) (lf 131953475846196)) (node (lf 125905692565637) (lf 5369307144) (lf 1144046262788374758) (lf 138553766936676)) (node (lf 11879686285) (lf 8117540287063797563540) (lf 17114833147) (lf 11879686285)))) (node (node (node (lf 40134926082057) (lf 16040452263) (lf 119311441764553) (lf 16980549853)) (node (lf 87421443301523) (lf 531454995955236886) (lf 141302345441489) (lf 109961363914776)) (node (lf 6509830169) (lf 140200686117047) (lf 15906726059) (lf 131953878499386)) (node (lf 1035923583082487970) (lf 15906480325) (lf 141303419347121) (lf 1035923583082487970))) (node (node (lf 94567664820356) (lf 132503030849709) (lf 16846151899) (lf 1153061709118554334)) (node (lf 17593863929864) (lf 101717107875993) (lf 884837) (lf 123156577386536)) (node (lf 11476967587) (lf 4362469408) (lf 139104127639781) (lf 1867876)) (node (lf 128105521160357) (lf 132505178546321) (lf 2007219) (lf 128105521160357))) (node (node (lf 14026940553) (lf 1466419) (lf 139103053717709) (lf 1157564758318907584)) (node (lf 7969822190145161576596) (lf 9224227823600260169882) (lf 9003074085041038983332) (lf 131952938975276)) (node (lf 125905424130211) (lf 117111747289221) (lf 69826572574823) (lf 139652204838996)) (node (lf 129204361715875) (lf 696340) (lf 974935) (lf 129204361715875))) (node (node (lf 46732801155093) (lf 3557179428) (lf 1144037465621479582) (lf 3293521)) (node (lf 6375858207) (lf 35738356244535) (lf 128108608659657) (lf 105565330604086)) (node (lf 8412526040113556504708) (lf 128107132035269) (lf 1144045712696983726) (lf 139654083887216)) (node (lf 8707655931444491223180) (lf 9003002018649834291348) (lf 17114816747) (lf 8707655931444491223180))))))
set_option maxRecDepth 524288 in
private def p2482640 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2596233840292c7064415549618a320e524afc857055d257617e855d0c551dee2ed877a92b70e741cc838292b30c7418d804c92af055c0a886c092ab0204432c28705020544432495387460e524a8c1511201253e45b8698901f094c407494d865a0cbc026494b8152038a490c047005a24824a4c02d00cd251e0408280928b24dc35b494388920f6a26fc5330e85136626f85bb09b125062998610927f00b4026493d875a163a49dc171000d24e6431827e926f218c3db48a78056229a49ac5f10c19246e257891a926711241ee493184aa0d42497c863050124b604b8465082d24ae29281e49253173c0b884d6924f07640a649258b76064c2b684f4924700c40e7487d8b7621f2490c0e301ca01a405b491f8066073a48ec097080d246e2b584f2923312dc2e649178a96188a40cc2bb1031245620c841b07a211fa067c05b0016033c01b491381020f72488c5f3121f113c306490d8a3216b2485c261053d242622b844690270abc156821d1025241e2ec829307ff172c1fd43f787ee16f41ff490580660e22481c44b07b92406130827e91ff14b426e48fd831a1fd247dc0990bda0a7247cc24d047a013247bc11f091523d6118833e8ccf199c02248f384622372474c13511d123c603c828091df08b419f48ed85fa0d42475c1130901239e2e185b911cd035e2e185b907ea035c1fe48e98b8616e421588e7895a0e5c1fa48e58bee1d1a471c0a300ed238610781e691bf065415548dd82460cfa46dc4fd09ad236603e88ca91af0eb424548d5815a0aba469c11d067923460548418919f02041f148cd81520ab2465c11f1193007c05f477b8bba1dea463c0a9118b0afc15648c38a02135a063c0c7038d2306050800690ef21442fc85c30b7221da45fc18d055522f61ae84dc9177060c273468d8b9e1704258868d0c4522e61ad84da916f098c3db4885895e140444248b5912e05c40e684d709b60e7c0078362916705c440647c3825a1f0a458c0df01c6002c42b4377875a0dda457c0a9055d22b6257836909fe13da455c5eb030a0a6a44fc5330cc9060622b889e82fb05f400181808cfb04c412982c706a10c4602283110cd61a1c33e48a98a5e182a453c1710399229608380610099228e0bb8163000d226e2e1889a91430d741fa489f879a0ff244ec4af06ae13fc26d489b87ea17e42fd889986ba0e5244bc5d502e20d8426d4895814e105a449c567112314ec2d2488f8aca12d4279488d87a21052445c0a500992226184833a910f0f341fa488582be135a441c2430099220629c887f8962135243ec19509ed21ee04583fa90f300a41ac838890ef1e6c43b482d8bee20b243bc35307e921d612c8245009921ce29d88718a960e52437c0a9105121b62af84670c5d21ae131827e8f1f0dbc283836a8c6317c430541a98abe1e3a03fc1a9030d014e1ba805306e5016603f83de801307240e582bf0012016401b462f8c6216c431748698bea0b4a433c5e7061e0a72432c2610d61218e2da860c90c311241fe485f86ae13522c4c55f0b11217625984d690b705bc149432b86520cac026485988e2190a39ac30f0e69215e13987d4862f17f43018780862b0c5418b485588ce18b211dc23b0099214e2e383f890a317e42fd8394909f0c84191804c909b073c09e81d090970c4c1564849831a0aba423c19100992116125816b03a1210e13c8277000d21060af81cc907f12bc26a483d82ea20ee2a984d68d8717742ef86c306d21af241cc54509ad20de0b3824b03a120d619782ac90670e7c1ce8622906306540e6482f8bee188a416c56b0c8120ae30182de90530da420c48278be214d43054825879e0fea411c5f30c1913c62788646904317541ab84da903f063413982ae903b06340e3428384c20a0a40dc31f0c810c5e18b804c9033064440bc31b056120561098813820a0132408c2410322073a407c241009920360af800682ff07440e7813d02fd202e1e683f890130e2c1c4839706cd201e2ea85c709661ffc1fd480586d213da1f1c44d07c5200e401824704961cc2401c6d104aa1b7a400c42d010a03823ffc085000d1ff61e780768ff70b0c16286b48ff314fc3e9410d821a03aa3fbc30f0c591fd615582af021e02ca1f3c5c707ce136a3f9c3cb08311fc604380068fdf113409184868fdb1f6c14947eb879e001a3f4c4af0a0213d23f3c3610fcb09bc3f1c26d000d1f86084806f01611f7e23384048fbb047419f47db82ca05e400347d9810e023c00347d788ca18a23eac275000d1f4e2a883948fa3042c22347cf879610523e6c52d0c151f2e04283cf07f11f261fc83f5010a006400347c589b61f1426b47c788a218323e2c39f06c51f0e099804c8f83007405e47bf830613923dec05f03951eee095813100991ee622784868f6f054413f47b582ae09fa3d9c14303451ec6097813700991ebe2a4817509ad1eb62a484d68f57055413f47a984c60a023d3c45907291e96093833c8f4705bc3cf47a187aa17323cfc50b04ae074402f85ae8f3b0984140479b88ae1e6622f83948f2f0c7c19382f48d1b115422e83948cf3011c02483308ccb17cc3054239808a08e4332868d0cf11e562ff860107291e4e0ae816d000d1e462828195039d1e3e0c284e48f1b020c003478b8bda1e2604c84068f0f0d5c1fa478584620cea3c1c15d000d) (q (ReplayFast.packedGroup 6 0x200257cc0a908421fca57bc44f15eb01ec4974af382ae14d4578c27f15df16d43054aed8a621b3a575c57506421902418c2bf10612ba6045800695cf0afc05280e295cb0afc3c84ae381ca040c0704ae1832a0afc1554adf855e172c20b482d8c9220b256ec4fd15b712bc56cc5cf09a91ebe27e87ae95af095416081c895ab159425a84f4923713f448d4a6d86d229b2569c4710c9e18fa42fc5d510bd2b462b5863f02261902567c24b0b4d2b3636785350e392b061408ac10c192b2e29784be834f09840d3833a959312bc25981a2834f0a6c0d3827e958f08cc094833e958b044405b4ac380f60a1a560c07908920fe250ec52f14391efe2ae87be957f0fdc1fc83590fd52af6005801703992aee08f87b89147228c3674a7d889201e453e46398152234420d85cb0c720ab255cc55f09c52ade224860c956b02344834ab384e606641594ab18966136c26b855106c512261d684888163106420a811100d202c21b3c39d06cd2abe0448006922b106c20c89150b96044c057462f85560bf43174aa195421352556c3cb07e92aae25a85cc9553022c1fd800f01c12a9e22b83f8954b0d6443d4aa38b5e169410a857e919701ec4654aa180360d8a54fc3ad0b19276611789d8953b14ec1ca4a9b820e120254cc08b0ffd2a5e3fc84dc952b09b415b88fc9527047c05d47e785261f9c4834a91895e13da547c5cb07f120e62858838951b10b41fd4a8b8dfa17cc3874a8981d60b7a543c307150b046c19e4a83843a087c3204a81842e050c0f2488384ae220a2c1c58306e5212e138884a94ff05542614a7d817624b42434a7b820602c253cc01906c929de229846d094d29d603d828094e716d43154a71857a256415582ad0336222a537c26905720aba536c0a90fe529ae0f0814c94d325641a8497181320a82128c251077225c2533c5d506ae136c532c5bb0b8e0fea531c5730c8129862ae84e294bf1794233862894bb14d44e74a5b843e067252cc5330c151f7611a87dc94af151c29c839494ab0f5413785cc94a7114449a4a51889624d2527c44b0c1929362ae86288f5f12bc3d740f9860203e419e42d58be61f1a07cc0f905a9292e2f087009493159c2ff863e948f08a4185833a948b140c521c4b7033213d2520c2651155196e32d873c947f0c3c3154a3d8e7a196c3a14a3b8466049419f4a39863e0ab251bc4af09fe135a51ac07907bd28ce08e88f4946312cc26e4a2f8a120d8a516c5d70eed28ae2ee84e29453286c39c4a27846a0cea512c5cf0a8a188a511c22d0fb9282e3e988710ee915362a68a0a8dbf177c20246db8dbe151436d4a21824e0cfa50fc5e10dc928760aa84c081fb03f405d4a1b942a1a7250cc26305a9285e091833c942b01f41ef46598cb21cf2509c5b704ca1c02508c54d0da5283e3268746941b192c32487708ac7011434485629417154c3ba4a09846a0cfa503c6fb0c9a1ba2502c5f504c616da501c5530da52806181862c93ff0c0c4f049fd8966001a4fdc55f0bc618a233dc67b0ced27e604b80ba93ef0d5427f84d493eb0c0c469497982a225e24f9c30b061a19a24f8c5f5060621524f7c5190af127b615582af021e27ae03480b293d301f41f149e7843a067a4f2c5f510a9278e3b181530dad27862fa89dc93bf08542bc48558bca21524eec5e30abe18aa2f5c5eb030a139a4edc10b0226111a4ecc01f035d275e226848693ab155c2a18394898b14c426249d3845a0cea4e8c01f06ed273e0a984c0939b08c42c749cb808e09724e4c5e70535271e2b884f2938b16e42e183f881a7072c06981c89387060c14f8097037703740dd80de938315c425a852a90a716ec429423b849208ea471c5d509621732415c271064e20aa3c3c5d50f0d0e8e04288e2873f0e8c1cf83fc937f009403349b18baa1372484c5bf0b960ff2347c26105391a2e130829a8d0b14f41ca46838bda26d233fc5fb1211011634180448cf71a0c33f46638d06198a33ac68b0ce9099e34782668cdb1a3c34242678cf6099a022c66d008919a63348044908f0afc42348e988b223a2473c45911cd24261e6890890f310b443c48938c92224a433c26510cd2116285884490230aec40847af8bae1eba492c505124924ae19389b0913b175444e41818ba206023d9c2170f65086e10d892a937b0eac2c649bb863e19441a849b98ca611c4253498988a226224dbc36909e526d604c8404920b0da4482466b8cd601124d9c55d0c8d26c63018646935f00940e349ad88960f6a4d5c3ab06e520560308814935312cc0a649a7815a0ab2278c4f105652696128823f0099027e04f83d500ed268e0ed814c934315542a08394933f00b44a480e5074a004402140af815e0ab221dc43b086e190a4cec5c50555266e2b785aa933302a420d4997806603923c7c78f09e926562e385c30a55264e2f8860e93231a440aa86a6931f0e641d185aa931b051c4c5c1450b992626040892e930f05a400349858a9205ac26c43378092011c19b49838ae219024c0c0810f5113a62af84e88ce31a3c338497f83060a6a4bec36908351a1e00e80dc8cd71a1c335497b852e101a4bcc1550db525de411871292eb098445549738bbe178438349718a9e16aa4b7c8430b991eae13087aa92db17cc38f496b8146105a4b4c00f09b5259e2248934908f0ab415580a5108d) (ReplayFast.packedGroup 6 0x654580443b8baa0fec1fc843b1131260e2ff8982986b0d44321805d186711ec0264c3186c205dc4d84acf805e03924dbc505159d24fe30084770c7d019625784fd0db626dc2d285a7106601941e2483b8b9e05ac41d435586aa136a053c0df01ca029c49f4c2f860a08ac19d4c2d8b62293a615c5c50b860ab431d84168f23220c3c84c29832a308402685c90aea1e3a613c5a5184b01942d3491b9236151436d836b06f62fb2611c19909ed30864a6884690830634420413b809204ea471c8e31131008e01180e4983f00bc0264c1d804e0afc0ca82b1055e2d0455e881501b5229e28088a69633009c58e80e1102a005c0e348058576065446a88050a022efc4598b5d163216fc057478f8f1e13ea60dc8a90ece14142b584f8983315c425a84fa982f17743a04c158a7e1372609c5dd0bbe1d925e6c5b10b6609fc5e6860a968306545a088569803042c6004c0f8a0212bc44b8c0e98232e3c1ca4c0f90ae1732606c89909b5302e1e985cc98132cc438947a78f4e17fc2b8863e980f177c39d4bf98bfe2fe2602cb310e2d300e47883fc876f116425683b70099239e20e88e6980301cc07448618b8616e43d4882300f221825ffc36909fe12bc1e883d3000e0e541ad89f70736136c006838697fb11244114bfb8ca215ac40d4bdf823e2f7a5fcc571103529d62d98a7497770d5c25784ff0db6217c3b387f90796115c5dd4bf783020e525fac4b30b992fce1ae855509b12b4e2b58ad297e30dac3b2891b0ecd2fbe034809097db15ac28185a497d705544354be986b20fda5f3c01f06e92f962d884ff095e1f3442f4be382aa2b0a5f0c2fd06792f7e03d80ba97bb0d4c1ca4bdb8bb61d1a5e6c14f17992f66039844697af04f40ce4bd5844a0eac2d74bd38ad613d25e8c5b10b662b02464c07b11912f3e2e383e909b911a63c58468979b14b426b4bcb8b6609fc0aa873e8f5b05ac25787ac8a5314a40a64bc987962eea5e3c3cd07292f16257854910bd2e362d88b8c9787003c1b24bbf8a022efa5e0c3f500320fe253cc3f507f220cc53c4bbf895e22cc4538b5a977b017c03281ce887f10fc2e64b81896a18145c04bbb883e1e1a5dcc0971095273e29889ce806b016c01a4bb78032215a2a6c54d0dc215243be4bb586ae0fda5d9c30306792ec604b8baf84e20aba5d6c2ff06752eae09388f4918f09c4463412982522ea611b833e971b14bc5c64ba782ca05e43f54ba5828606725d1c16f10712e8613482b905252e7e05082ae973b05441434b9b845a28824e4c26513912c4e04687e68ee7142c0b78ad6866b189419a432596261dca150cb55064a013214cc2a10b660a62496c3df0e7118b6496862c895312a439e4927831e249a5ccc6f7046a1aba45ec1630aaa22f25cbc6f713ba1bd25cac1850bda139a4e4c30f13912e4e2e28adc97230d844844b8f8b5a0e6c2d34b8d8896183a5c5c5390ace16aa344c0450d1128be26e84d7073a28ba5c4c53909ad2e1e13c800692d70f4c4b5466f86121c0204ec66b0cde02725c2cb550556053410c833297070af4156492784ee12dc0ad89268d0b153c3424b8183ba14f42b2852a96ff23945bec5d108ae188a5bdc2c7005a036a54ac5cf152929ae25c8a6a96f317944b24b778bda10124b8c5ed12e12cd62f48406900b0aec4024ab18bb22cd254ac003156122d60028a948fcf17543f348a7914e22d2437c42710dd2d7615d8b5c9663098c53a49af849226ba43fc5d510fd00ae286802a95bb194459848db895e236a41cc5cf107129ae13b8a6a93ef12bc4fb43a387a60e8a36dc54515b915362a686da938317fc4e049c7896a271a5bac143033d2dce21b848096e301e40704b6f81122db60b6829296d72b8c05b4b6980b600e25b3c35707f52a4e04c8a9296cb0eb41b94b1396261d8a5b1c397078d2a2616f810915112d860ca8a90964f094c5934b5f86262ce613882aa935f05a44d748058a0e06541b4880509ee094c1208b5e900b06542838b391009229e28688a6967317240ca8507167121fe1ab850d10fd2d665ac86f8952314045484b5f8b9202ba5aec811032209045ae800d03912d760248037102102be4ac80af00992d6e58c803703990c961388191064a0aaa5acc2f10d950096129802503a12c4e2af8b1296af12dc0c784f491fb001447e43af875e04a42454b55855e043c1554b5380320d8a5a8c603064e19025a7c00f038d2d361eb85cc969714c45834b49879e1e4c2e58292968f0fec1fc839d06c92d1617e88be968717a42734b41839200340e745218a42173247ec27311f92cfe0b481d0917f09cc45f4b3d8b8e0ff259dc5330c612ce615581cf00622562015c02b166f05c40e8462f88ce2cdc2af81830c5d2cde2af85e509c92cd63f883f896670eac2424b31864215bc3204b2f8a5e1302596c5e309d12cae13a8959009a02ac1564b2980660742593c03103a12c9623686010c852c8e25a856509f52aa65548006964309cc0cc82ae963f00e40714b1d81be002c0714b1b88a20f7258cc1c900ba073258bc08100f61a8258ac5f1121d235613a88d4962717942714b118bb60c243164b0f8a0e0da427c4b0d843208740a6406b87aa01ac2234b0b8d9a2c260a886b0960f055c2604b0584c21ed2581c5c307f92c061638aff84a609044ac804d15fb02941584afb8142))) (q (ReplayFast.packedGroup 6 0x241622683da91ff233c37a48f193ce29ba474c62709c5239e10b8b7491632c543ae48a78de2233c3a9488d86061c4a42ac19514de028413482b90ba61e4c149484988ce1b7a40dc0a9102f0ab417e8a168b6716cc149480581062aba3d3c72908ce065431485f5080a2ec4388462988ce065442a862905fa157415585c90f1d08a639182290e791cc608c81210cd108a611487310e8d1e461868a848ea3259439d4731884e1b265bc873a84530a5439887490d921d443c081230f72113c46e833d01fe0ebc114891106211d2658a87448e631cc417586b70b621b4a398c7470e13048c5d987128b6308b446e439d873a1a4a1f2c5d108ae117c1f285b08d7f082418846a7830608940d546a5830606aa349c6db0a8a0d8c00d88da8b67011c08280db001a00e22d8c47b072913c615b819504d212dc0ae8b8488f717e455543b7896e308a004c009182d07a640080e10116019642b8849000d0026525800917b61e9c0ca8c0708e2307405482bf084a2b7a004c5e10e02019435f8bdb14ea16c43d3819500120c7c15d82b1055602a440285c50d561a9c5fd88a90d5100263d3819500ca1afc5ed800901520afc61c88d5055e0cbc2df85cb04e61ec43ff88170e561ccc003872d0e4e009c5c687910e6100263d3819500ca1afc5ed8a750b6216cc35583b70d4e22a4354856b0a0a2b5458784f9148613d42e085c915e611ec4a68693064e0cb412b827f0c1607a40a7852d001207fa23dc64708260aca1dbc6bf14ea1aac352874909e230b4350402186ea014c01040658bbe019435e81950d7e1da453a86a317b616c41db83270e3211ec1b58a9118361d8a1dbca750bbe1a8c03286bd057e2f6c1db8c390ece0294614802d0f211b4633e8c330c851afe35f85e117b625cc03286b110361c3453a86970da21c0c5b28708903717dc2b585050c922b444418b8f127e2a742d346d1884e0da40198507120a271c1c58397072a11dc44646c396ca1c0a35fcbdb0bee01942ef8c1d0d86193418f8bfb10360af4575855d05e21eec1a88225186e097402e86bd0d7e1b1405480e3084e2a7c35c46c3983a2f6c60380a90d860cbc3d382bf032a235415782730f62205c003872d004e25343c889af0e621b4442cc531097d205e0ca82bf17b60cb4193832f05fa205c00380270f221d0a40bc785102e21ac19d814f044a001c01381c6902f1b3c02689af000d1ffe054842115511ec62df85c9032a229c42b47a780ca1ada361cc1d180e02a40328bdb187220b435a86c50d7e1e9c0548c3900ca1b0c2138af912fa1aec23287ee8f4f2d9435c447b8066141c418843b829e21aa1dbc5df00ca1af40ca82bf17b630e415588bf014202942e485bf000e30a445389af0ec62d2c36b4065876e01945ed843b0ca6178453a89730d2e11c421281351372250c3828a770f4d0ede0328bdb0876194c2ef8a75063e2c9423d82bd076e02a442c842518550ede0328bdb063e29d42ef843b0ca62c9423d8bf90b660e541db89470ea50ede09a8653063e10ac4748aeb0c8611d41db447b8ca62fe418f86a3072a11c442c86450aea1ec44738a288877292c3ff847b00ca2f6c2d8831f057a22c40548b831566205c2e485bf0b8a09d44378bfb08761d743ad88f111521d5a478c5b10b661d74003875b0502296403c86d501b605dc305800f11fd22c62ef847b0ed216c4487876090df02a421088b08fff11ec0d28a750b661aac3ff8749132209fa3a4ca750d4a16c43a48a7517b6180c34c86010bfe226443047ff94ea2f6c03285e10d2e11ec35586a50b622fec35488a90d4e13c43a4ca4f0d4113c62578a750bc21a5c2ef86a30b6216cc1e585d50b9a09d41398281000e01e41b08ab707f911ee23d84f10e9201940d285e10b6609fc1788b0a8e932f6c032864d0bee2bac2d9831f01520af43dd8c3511e2036a278c06514ea16cc17887b70d2511ee03285df0b660bc43db86d680cb29d40328c0708f6109434e447b8e461cf403284f1183a301c210847b0e7113c65e585cf097a182460380650b6613c42108427050209fc3db814f0e92153446d80810eb51d2639e863b96ca1cda278c5cf14ea16cc352827f0f6e053c349855311b618cc354406597b617842ef85b3183a019427887290dfe11c405484170796251c39344f18bc23074032870117b6301c23880a9082e106c2e585c315a613c417e8a270e8501965e5843b00c911ee6168744887716cc4a343778c92246a032cc1d17b617842ef80650e521bfc21d872680cb30745ed85e10b6216cc5dd863b0e0a1d5405480650eba1ffc2de886f082e1d2423d83770eb615ac27e87b70c161b5429689a5135616a23ffc5e10e0a02a42578bdb0b661ffc3a48377179a13f43ad406581521d542fb85cf0ffe1d241bb80650eb50dde11a8281067e01e408b80dd003a0dda3ffc36910de13fc45689c703322ffa31dcc1d0bc22f6c21d85d5079618ec5e8870e8c7717845ed843b0e1217542fb86330e1a01962b586490a8a0192319c23511b910ee1e5887b0baa12bc054841710ae17342ff86330c7610ec55987fe90f7175443d4bbb97b6177c2ee8753187a2fc45dd8be50ed130f611a85df11ba1d8261dc5411361307653a869c902f0af43dd819b102d257e15f8195183a257a61cc2bf032a0ac243dc36110f520d60528834986f) (q (ReplayFast.packedGroup 6 0xf9a5d2c5bd179d1eb627e87ac96f713f45e24a4b82622dea45ec4b311791a3e004868e8d170024345485d8bae2172453c5cf114d153625e854c8e370e8438d49f3842e2e9241dc4af107501165d8830b175e0cec11882eb01020a042da862b0b0a0204143833d02320cec1158237046206940228673097e0562175c2e905d50c2e33783030e262f6c1388a4b17a20bf40d2830b061227cc33a818709ce2f2a525cbb101020a1c52586b697b722345d882e90dd52f4611b8bcd82420cfa0c4c18913912f2e34e8ae195c21d025ddcacb0e7d059e0b386d285cf0b9c3694bb194a61d125d7ca270d6d1e86303800710861e825c6c5530d1a20ea5c2c9a109ad146e28d84ba96f32af45ad483982de195441c4b71805a03925a4c5cf0caa142c2a2868d09a92c96261873e90731514346883895c7005c00346278806189c2724adf917e001a40dc81b0e422abe17986ce90370ba440d485d82ca2172555c70f056e1b1a00ac01506c52a9e2a485ae815b0f4c0568416938f271c2d54905920a1cf2528c0650d39082610484e4873b28941ce86da946b12c426b49f18e72016434e497d86ae2b4c44e406580ca1d1a4b2c08b100d1f7e2f887de92531724149491b82b6063c0e5491584de020c14948ff92520d8a453c4b1182921062e883cd154d20f628089b8906317645a448098e022006130877084930b1412447ef88ae1fe23efc2610b6d1f5602b848a8f4f0bcc37247838c5a1a3a3b8c7450edf17c42db476d896e09dc53a47658036001a3b0c457113109e613c87a08eb306144e44755920a1ce23a6c20b05350196032873c8e5f174c27f84af1079019603287228e5702043ce406580ca0c2450b406580ca1c0238dc01506c91c2627b84f3027a296a36cc55d030613e2202c15309850a8618483030df9095e5a3801b07f508a62618778835f055c143406580ca1d1a09dc269057e1b643b2824880cb019439581af057e1014114813b15be1e9a09dc06502761caa032c40504d206bc15f822900ca009c01686d904ae065453782a1014213c400346d98066009c04685d9052605740b7862f8fd62d1a12bc1af00ca00b42028269057e08a412b80830142204c06f4257845206bc15f806500660db448a801d080a095c1ba874c84af25940138269057e001c40f80c312f901962028269035e0afc11487650492019415f8269032a0aac3b2824904ae1d543c981c7102a0c9651a80e484af0afc134819515be29bc04b82ab0eca09243ef87530f26071c40a80e500f20f8a124c08d0bb20a4c5b7878280cb019411481af057e10143b28269064a0dbc42082570c5e1db43b8876f0f26157c27289ff03061c6c0e382a1044a09242c585310db118be39d84670e5e09a415f87090c5e1d6a384c269057e18bc4f88a510e3e0ba43be4257908209a415f850f04ae20240b681d0864b0afc05483250e111cbe3f7875880cb0db411481af057e10143b2891500ca1d84203809701c20c9640f8aae80cb08a40d782bf06da2454202876500ca1f5419289650e5d1f5613482bf02de175c1498089000e063445f84b3170a0b6c0a64765810602840704257857e220c12b80a510262b9a032c2bf00ca1d943ac84670dbe0f7c04b8b7080cb0afc3ea88310106019405284e711062002032c2bf00c920c615f8ae301c2220c05084e71003060c3c981c68fab02240b68ae3110622ec0e3472f84d20afc3a984c3029e0f8c55580790ba60a4a11dc18d0475101639e87d5035e08a439788ff0e76101458a86f88e5f1f5436481af057e08a40548709122a207c1b680330e5e20043778a510df1200646788b0827706bc09d891a8e5f2004574413b8e5e0afc114891506da0afc05482290066038c45d813a8c5314044598830880b119c11481af057e23fc0ca86290b6a0a042028079012e04ec06f47d5845206bc45388ff032a0afc39d8467080a025c61c881f055e2c643ea48ff832a0afc05488d51872207c58c8006914f2c942e885bf035e0afc45380a9055e060c47f4b6780660e261ab850d07112c963a881af057e02a41148b250066038c09d8183103e2d9c47fc4e711fd04ee5d7813b05612dd60ab84c2908300cc15f850d10820e2c1c4835b000e215c05080e300c6204a5b3c0a9079620043ff4b25835e0afc114836d122a1b22587c4b10a551216226848485d70bac36549158152245256fc2b904d202a456f8a9c9617074c0a64aeb88860f5a56fcb21100923fe47f875895a705e40b287eb07f52aa60b2800690370b9c37041af8e7a06bc39147098152245454e80e115520db20d7c709035e1d44138881a95670d5c284838295572c543b44aa98052215a453c965114d2a76054805b81c2037c02d8812835f06bc3914a858f521aca53bc7a90e2506be38482b90dd606bc35b4a758bfa17442e64a4f8baa2d9a0d7c1af0e9201e41438a4b82a21a1a0d7c1af01521d420d7c749045206bc343c2eb0da506be116815111de06bc08b868693cf233c37549c78756122a4dcc5cf09b526be36388b70e4108a611487468477056c11d81c693231dfc393cb4b0dc504ee082813b06650c96192877484531cf4114872712371ca4233891a8e4f1084482872692fb1d4c3c98293089a174c49a8768927f0ba4389491b88061ca2114c90504521b24210812317660cf438b82fd118d) (ReplayFast.packedGroup 6 0x64c3a044ef89de1d020c7c18f0e8106660cc874086d30da43a0456d8ada1d02276c4ed0e8115d62ba87408ae315c43a045658aca1d0225bc4b70e8106560ca874089d713ac3a045058a0a1d02280c5010e81141e28387408a27138428944ff89fe1d02281c5030e811ece27087b2834313840d0419f89c2067a2bcc4e10af1068e27081a289f713ec3a044f989f21d0227ac4f50e8113de27b874089e713cc3a0457789c215da2b5c56b0e8115f6270857c896b12d43a044af895e1d021b7c4e106dd15fe270857e8a231384288436d89c20db227ec4fd0e811456270851498a7095428585ae987705d42588c3a98a308842bf4c4f806602a44a588190f750fbe1f783f301c931360bb84dc9897112c624c52f0c2120760af881c81971eec065881896cf10b45b34c2180660b1c0e8494b884e252a5c9c2bb04aa19444dd867d0f762e4c6104b37804e2cda623c3cb08420fe24b2c357085a2592417c649105d3116284885e8fef17d43fb49938a5a264a621c39f0f29310640c87bb01b512fe29a84be91fb23f43ec4bcb87fa0e7c1b243ed879a0fb45e5446988d2285a478c2b904d2001405088f10559019650a8064987f26845184bcb8baa171c5e54af182a214cc57848c3895e230a0f4c03308420afc05481e8804b05c4012441987a6028c20c4c3d889e2502494c5d906c205e449489b0963f2c7458f4a2f8006059451745218bfe14843204a7b818201a453d4c35971a09fa531c5ff14c520364ff850d112e20322efc0090bbe1bc2619c35709ba30be0a78286985b0c3c1854a3f8bea28fa615c151035530a632082190a55308e2f985b6983b01ec5494c1b88160daa60bc3bf0b592c2e132829b05a6060c5854c15937a0e1a607c2630f692cf659e89b090b709a415b885a954f1f4c26e4a2185b608640f141f383e60b7a340c50b154d19ae0008011016e292a234c127089e24d4510820512222aec24580ff00ae19ac188868108d12dae5b580e0980f13dc27d856b0a2d290617f8a4094eb08b453a4b6d84d20adc5b64acd8c1a18442f98acc97ff1f6c44e4bfb820602ca5fcc4c30e392fc60b7850b03a12fa609e814105551a2613482b505551586344856097cb099417f88fa844f0c14113833a8f131e2439d4bdb8a8e16ba0f2c1e5105528d62a08a34934f09d44d34bcf85fe0cf25e6c07b0f391b6644c86d897572eac3a14bcb93421372416c82d0e8128b63a285d30dd506260c48a2d0df12ec637885d30ed128ae2ae8a2a97532b2c3a14b998a7627025c6c26104c61bf2505c7f9141614ec3ba4b4d820a0cc25a4c031070d2b3e15b86b6954308c43a148339066154456d4a8184c21c024f8c2cd0559269617f870e9287282435b4125824a2ea247fc147000a2d32474c465090d054e0a981aa911b1bc4174871881fb03ec07e4839934a16aa25dc26909761d023e1c5f314250436220810c8c07180c3a347a78bae1f12346c5251501161622883da8743014411c41f593e21baa00ac3a10029019602280650e8503ce07980f107b901965d8806505e61a340fa89d30da5019603285850dd51a36446806580ca0bac5d885fd11d2112417489130dd50a3655084d683eb01143a181f517620bac0328339051a1adc32a88390a162e3417a428d8bfa23a4224845d05d20a3448986ae851b151432a868d11fd07d634e806505d62ec43d3842f0b9e0ce42a286550776142434685a50b5e135c10a81f512860bd441c828d0522096c3e18ace928719542fe89430c4523fe5a4850b11fd2e5e4d286d2915b22b43a04b6f804e215a5a3c2c50a1e2d1a175c73905d62dba5c4c081050d2dbe19e8aeb87be03d41ed490585e61b4a463c4bf03de130a175c73906121c0418187130e7e0c0c575869d127e0baa3d3c0450e850bae17586f581020f7a175c5db0dea1abc20282ea8deb09c417e82bf118e237c37887a70de901962ed86250672019448286a0968f00cc41b4aeb97621ce2557c2690572233253ac2310d891db63b68a7494ef099447d4a75970e29d236cc54709a918b630385cc861717d431688668533026418586d9053129ce2588b8893ff0d5c286896590422594533498181162fa2474c655144921561b08854846708cc5e6485581160fda41dc4af09fa236c26a83b70ec91e9e4748bae8f1b170c302860711320fd2011c08b00451cc60198027168d0226044817905251b763b480a90d551b360ca82b289e31c4c2fa8a1289770adc46f414b8a4e052c25d430b8bce29cc47d4045942a011203ac07515d501162ed80448313173c2e986f2808b13c4022830b17620cec19e8c2f0462062455786dd0dcd062636684f10e6219d44ff81888d9b0c2c51344f189e20c2c5d8833b04621b343d386dd810213c4367c79d0e011ab6280883a89e31a74356804506160cec2788585810229da278c2310b022ec427882f30dce17d43158b970aba16140ca87e9097e1bca278c62506721b3c36589ff04d2174c36e8b6f09e21e3442a46ad808a0c2c19d8bb10b0208d411886b30d5a0bcc4c08b98917b175460747838baa22f22d9c0090f05043e08785b2978b00240d34a798ba229e24bec5e315711f7e2ea897c8bcb17943ef47ff87961ffa4afc50112bd1a4e2e78692907b12bc41e4baf8bd2100a552c42d15492dbe1628b6e94db107c53643e78baa)))) (q (q (ReplayFast.packedGroup 6 0x184c359886b0d5d18560b287f08c27173c2fc85fb1132170c428845f07fa01e43e984cf029e23942fe85ef0c260a442ed86150e460a1c3738303144e0cf4315833b0dee157411285ab02460ed230ac5cf0bf217ec44c85c310a2117c1fe82911136277c0df88e50bfa171430a82f1195e1b9c0bd813d1932035c21080c50de20abc23387f70dc9277e2fd85f90b86005c1ca845f07f91f4e2fc85fb11321f4a0dfc5f90bf622642e08cb10bf217ec44c85c10b9e2a9c285850102e2057c0da81bf02de17e43cd85f90bf6226447285fd0b8617142e783fd185e1b9c37b80070abe01a415789df0dc930be03c8c2e99631fe456c4caf8b9e116c657842b113518562fe871304c617e42fd88990b8617042e787a904fe01e40a783fd0c2a1372657c5f90bf622642e185c10b9e116c1fe8395193215444d8801705e205ea3e9c5c10fa62b62222c3bd070910fe21e843e8887110c22285cc8897112c5664cad825e0132655c3bd026e12aa654c4230829109e0b789148717109c239804d183e0ef41c54ca7826a037a652c437087a0fd2651c3b508b2128a650c3c1109d31fe2148c7e90bf13fc257885e98ab0da462a4063894e018c2514a4988e2292264fc3bb0b5d3276238863e9937013443a856d0b59318621781350959189e2f186268617179c18544038bc6100a627c5ed08051b661c786d8818f0b1c06349ff885a27fa3c8c50f0f212dc61638b70947f04c463049df8bce28fa3fbc5e70fed261615e8c4e90ef10a443b49818ca2277a39ec50b130919762168980813b195c04e448389061972218c483086111862418460886b120c21a465f8906197a330c4830cc10f1624183c48793120c1e443c389060f0a23fc48308fd11f6241847c895712ac39e44a5894a1cf2253c4a70e79128e251873c895b12b439e413382661cf209bc1370e7904b6096873c825f04bc39e446b88d61cf222ac4550e79127624e873c88a7114c39e4135826a1cf224ac4950e79107620e873c884b109439e442388461cf2217c42f0e79126e24d873c8927124c39e449989321cf2250c4a10e790f061e0873c892f125c39e449f893e1cf21dec3bd0e790eee1dd873c8923124439e448f891e1cf2239c4730e7911d623a873c88df11bc39e446d88da1cf2238c4710e790ed61da873c88b3116439e445d88ba1cf21d9c3b30e79193e327873c891b123439e442b88561cf222dc45b0e79195632a873c8c97192c39e46538ca61cf2214c4290e7922462b28890813b192432a809c94a314fc42f491f8b9e15444fb47a586d213da3c8c255123d027639187470e7a294409380090f221e9419f820506121d445ef807b080202fc028809c94a30024528480786ae10b44034c99800a000c04840c78f760644063881881630da405842d384ca0a6c169818303a6088a594c50f16512e7e13a8b9e992f09a415b8292992b14d42f984510c1d324e13482b5052532460cf82aa991f09b40ae82c1052532360cc814c9917143445c4c8984ca308a5b8c13116e11f7e21687de990f08445eb4a4b84d20ae4525895905592d9e2e28b8295bb2bbc3db49ff86ae17544ff8b6702be05c41b78007079602141fd4a6795ba013248fc2c7123d0f9e2ea835714ce0f9c1fe4c85895e1732641c0a5163d32061f8829298ff2ffc04387de98fb151446d4089857209a40444c7b8ad618fa414c41f105131e62598ba298ef17e425a85650a5531d629f887e98e7141432b82550a7615942d34c71805a038a637c61b06a131b64ac8846901b10b44064c6b8f76038a48bc657122d31a625b82730b99319e03c818083d307a41b68af8941b160450685f718c53196180811906792cd604b8b3498c715ac28286410c7e169c61381130656084c4a6833097270c7c5c949bb857a26ea615c22f18550d26163834915fa203a433c09910cd25760cc8a4312ba0aaa623c08d188d3186129894898bf0f2c2e64c5d95ee1aa262dc44f0c21316642b80a9057a2c7262bc18f09f1315620f8414969308bc2c543bf8a1e0efc5a44c518a0a065427b49df8ade0c8432244e189c23142478c4e113bd230e27088f0829713840a5474191861d02603cc070e812ffe5ff874097a72f4c3a049ef89c227ba5cccb990e8120ce41987408edb1db43a04ae595ca1d02447c88f0e810a6614c87408d9b1b343a0483b90761d025abcb570e81146e270851a91bf237c3a04b6196c21d02356c6ad0e811f7e3ef8740907b20f43a0491b92361d021cec39d0e810f961f287408c5318a43a047098e121d02397c72f0e811a4e349874094db29b43a04b2196421d0223dc47b0e8130de61b87409827138460947e98fd21d023d8c7b10e812d065a08740936f26dc3a047ad8f5a1d023bdc4e10ef530e661c87409307260c3a0483f907e1d025f6cbed0e81306660c8740917b22f43a0437786ee1d021dbc3b70e81257e4af87408f1f1e3c3a048e789c2239a5bdcb7b0e812efe5df874097032e043a04927924e1d02548ca910e812c8e59187408f5f1ebc3a04aa389c22a8a56dcadb0e812b5656a874091b7236c3a046db8db61d02568cad10e8129c6538874093ef27dc3a04a37946e1d02522ca450e81290e5218740938327043a04925924a1d0248cc9190e8121f643e8740910b22143a0489d913a1d02414c8290e81066e0cd87408327) (q (ReplayFast.packedGroup 6 0x20143af88cf0df5031e67680c6854f0afc1a88ae7101d03360e082a7019a0d240c887bb0b420dbc272818d090a132c274876a8b430afc0548c71015d13a603c82bf1472194c326863901421da4003890301161d4a265c1c10692060c5a144858692064406684e90c4a0704272818d0996332c32d848512fa2a643ad44e9819a0d240c887bb054e0afc27480e3005a02bc39d44e9838217740668349032213943dd818d03060afc05080a50152030c407804d000e074400889bf0b4213a43b344e58f760afc5b8888b01bd0d2615382bf0692071c0168c6c8997332c32c434f8ece1dac4f08718819b070415382bf069e0d1c46680cd006610b42178c21165214340e38183098e28e43268097018a189c26587670ec6312c3b444cb8bba189c36f84cb08ca0a4c2dc89b309c9189e3ad87570eba14bc62d44cb889a233c37b86f318921be2263c33909060bbc2638a07119e1d7a263cb2d0eb6233c37b40cd854e0afc1a388cd069e03341ec84310ca6338432c848583821b845298746819b0a9c15f8347119a0d3c0e080cb0172121426380cd038e07440c1877f0a2226ec32b84cb16862c543b5444b99c2196422544c7868e0a9c4624485868e0d3c15382bf090a07440168846890b0a9c15f8347055a131c28582a7057e0d1c466834f0196070405080a5019a03140e3881d03060644242842b0baa189c1f784dd0da231bc2e084b1090615e432346d1886e11f2313cb3d000d132e5a186dc898f142c15382bf068e23341a781c10c32132c263844b014a033406281c7030606444f784850856120c31385c31885189e2e68647079a11f2242cb430ea5112e4668a390562120c0c1842b0ebe1d743ad87530be2189c4ee42a783820afc2e485bf0b8a09d4138827316de112c0e381d1018e060c0c882a7054a0d4407180db176e1b44286850b09ba14b44f78619090a200c30585f315d21c5a242c619090a194c03c8b1b0dc31df44be8780890b186403c84830c8e1194481877d0e9e0eb424246d183820afc3bf826904e21b8403c877712061c9c32b86d08e4f0704288848305e21c9c61b8cfa8eef09a40e0827104e61b843bd82750eee200c17886570a221c9c2168b250eb5200e574875c8eff338421785108eef001c0458b150ebd1b860e086510ca61934288842d0dc21c5c488875c8dc301e448186d1919e1be2225cb6f04e609c413a82690b8a16fc12f85c903820afc4078b0102560c7405281b915ce036c3bf8bb709b62a6403c8241101e091c12a8225012a006422586f70dce1bcc36586ef0da2325432686f888970904407824704aa089419c88030dc21d5c36886530c9a112c3bb46e196961b5437086d18da2190c320836f08ea157460a84308dc3194c3268c4b0dc11dfe407812b16de0afc05280db00f22c040dc824704aa09a42df85c90382215c00c84db0e4e178c67c47278efe1bec393877899f309a4580818304aa070467c8cfb965a1bda67ccb010306095412f8339164a200e401877502ae0a1261bc8cf085d2c9627481c1857e065461b81c1038e009c016885714e1070661b82bf164a00b40e08b4114e12bb631584c10bea2bb2592c14f0c522c9267bc2bf038e031c0168a6898cf319c1434cc7883a0f2c66343e78a1a0f9a59ec5d502e20d8459e494d826604b402642f583d60bd2195c63f0c8625341958221169933d609983bd0955080e10182388f4b12dc0c787a49217025c4854cf3890212a2678c429077612b2475c38f076a23ac2544cef8856116c3e54997885e265a676c2410f75315e2578501112e315c0034c8b885a1e1a34dc7fb0d360b04348440982e2322a14bc297081133ae25784d68d8b140427e86c499d30b943744ce785d20bbc3884ce5806610b40724ce38cae330a3a8c4010bc21d42670c65b026a0d42605c26f1815337e210887a9217002448549638a1a2082057c95912c602ba250c65b094133760b78a7299b708440d14cd98a1e0eec1c64cd782de175c1628003004e2cdc04481cd0486068a525c0830142292a213c5d7058a109a4afc5d108b6188a314c95f014218a2668c4d5072e1692211c42319a133562368c7a99a704bc23984aa99a30eec2388cab130232b4255483584d220d2531c21314c5333e25383990955333622e86229997119c2014cc98ada15ac1994cc788e21052662c12f026e0132661c1bf144933061e084aa997f17742734cbd80920f12250c3c1094229a264fc50f193d32ee22a8b8188ba0e5220dc4af0aca29cc44085390c0a14ac5c089df027e1d921c5c42f015222b41b4841b03360e2a641c047190532e605482bd026a038c62c802f12b2233264dc65b026e04bc64d4c0d8baa29cc6064cb7879a114c3c34cb586ae2f244408cb0996709a42e64c5587963152658c459195f114c1ca4a6f88da0e5230ac0a114dd06fe0df86150e453266024857f0b5530be09e819e954f0bf418786e5057a0aaa54bc3b50959277e000800502f506fe17781be91372d840ca88d506d51fde13f82630e2e1fdc1ef41bf8dd606fc2fe889b0502098c1ef8716913706fc2fe889b04c61fda4e5c5c518d9226e47285db0bde16da3fbc0810e2d1f4e02589ca8c2b06fc472806580ca1ce2309c0650e4506fe2fd85f90b82173c44c8a97037e17e42fd88990bfa170c2e7814f13be214422f83fd0c2a) (ReplayFast.packedGroup 6 0x6de15c8269084a2a7202dc2b904d2016a014c0a5057209a405c81c1036e00a415641b78bb2175c1754029838200a40468064805304140e081b7014a0ae413480b90526043c06d80df005210b455482ea83830ae441a8746836f0ae4052804704d2000404181b701b6037c01c8817085d06de0238812836b0b442da82d68363111c1ca416d836a06c417e8a1702d906d60d8873b01520afc21281b510ae22bc0c88195036e204c02684e902260db44cc41b7805a04cc07141b58e7610940d880a9057e2c7458c8133054a204a0d8c73b015230e415f82b1030632fa0b6c0130e4504ee2ec8c9681e3102400340cd9766033407887a8821b233c39c40cd8bea0c0c50c40cb8bb22db2063c027167d004e0e08013019a025c05480c70196057c0da40cb818e004c06680a1001a001a009c0c7057e043400980a911aa094c40f8ae28027031c0098285014206dc57181b700260a1405080c71276004c0db813b01960a1405081c1018e053c0f28b93000e05b40d888cf0de1079600982bf01ca045c0638285014206dc3b2813b019607041b7810d0446203c0e78511070a0eac226848a836f031c0af8013050a025c0e081b58bba053c20386268363332c1144169890210dc4ac815b878212b2065c01302760afc09a83248027043415f80cb173e004a065c0cb021a0afc111880f039e04ec1ec80c70382000c0ad815f02d21e445c984310efe128432d8959036e25220b4c0c702ba057c0ad810d057e088c40781cf0382144421788bf05fa0c7c1898577069e05a44f2886d0e3d05a64c886fa8027032c08682bf0446203c0e7813b07b207040638169000e05c400989590efe30dc218401382e2004c1c08431078214420b4c00703821774063816d002e1bc448e8252821b04ec1ec80c7029e070415f8191031a06c40da80a1014a02a41548765009a0dbc0f281f9021a001c0b6817102d21bdc37984c50d9507960638191036a06340508ae309c9043606381b1057e06443dd81b505520d440e080a906de0294026818d01421d9409d83d903f204343298659054d043615f83d9018e06c40c68765032201340e0836f03f21eec1a88183098e09f406381b1057e06443dd8351031a0704326810d08fa03ac0f2898705f10796171882b0d1a24aa086c3930c02001c2bc864702d204340f282f8854f0afc1a880c70906127c0038013802626fa0fccce1077e10c20f4c31f0e8d06d6129818d0b4106ce65d862282770afc09d88110f760a9c0d981b5000e292c13a80a10dde094c071807903f207a415841f9818e053c18981f90e2d07a606381b103060afc51c81c106a2112c3af83490eb6195c45841b5827606cc40887bb018e070415f81710036005c009825309ca0294054880f009a0dbc0e789bf055219f424f8431077e0f220d9c2a710221eec06381c1057e07a424281b30eca06d40b68171002e004c0b4825309960294407804d039e26fc0c182a90cfa0dfc5c983c3071e0e441cc847d0af2191c2dc8b0286ff2d0c378876b0ec61b5c4138b4b0ed2195c3b342a7818e0afc09e8aff1099088e18e8afc836b121400341b3838207a41b7848510221eec15f842d10f22b9c003880f109904ee0e080c7057e06cc4c2850f0a1a0dbc1e48639085a2bec0da83850756088c153800716e201e409d80c7029e07040ad837f05fa0c4c1f785770daa14c42c486e28dab031c0a786f703f21c7a2c4c5dd0abe2bb22bbc7790eea278438e43ef89821de42c4877486ff0afc45f42a792b22b7a142c2bf0509088e15f831f15bd06d615f8afb085a14342878985018e06d40de876510ae0dfc1a9813f02b60fbc111831f117d088e15f8afb130a0704063814f054e04c43dd89cb12b22064111855d0aee0e4c54484c30ef21d8c38e85f514bd0a9e216813b018e053c15f8ce500f2010c51f8959054e120c17284c317f207e437943ef83820afc09a8ae707de12b425280430ca6120451f839312b201342bb82228c7306cc287850d0eb618e43ab465d8902129231cc0c7029e130459785310eba0bc436a43c986de05b400d801702d20f243ad87570dde2d2c36a43c9885a19742658b71070a0e641e441b3818e06d40de81c1057e18e40d986dd02e2005c009851104a62e4c054875f0ea6332c09a8ce101ca256425089488dbb031c0da81bd03820afc003814102b6057c45785110ea62e4c3af8ccb026a338432d8959078206dc51f41b383820afc13a80a111aa20641588a390ea61eec17e83130ebe038c38b8ccb0bea06cc4ee875a8c73121431c86df000e0704063815f0dba144236fc63903820db457c873b090a1b7c21586e1000d1c9e09a8ce10cb633044ac46e1826a031c0de81c1057e056c0af851119c2196c4ac83c1133e12b236fcccb038118e606382bf002e132c0e080c702e2144431c86dd97261d1a31cc1c1018e05c41b68af9029e332c313c4c30ec5132e09a842b01c91216050808504a50a1640c8c6a84a70afc62041f984c60a120d9c95904a6031c40c87bb057e033406d80170cb612844a481f9036d033606382bf036600b44ac82b0818f0afc06384cb031a121406680db0b4301e454c892c836f010c1d288ea819b132c06380cd057e00b40db8a6889d300cc21780e2890b132c0c880cd0909132e06682bf15fe33da242c0a5055219f40264349965a))) (q (q (ReplayFast.packedGroup 6 0x32d21fac72707e9261664084da8e4f2f041b2838f076a328c54d84ac853b0544561409b81360a72183c3070729086e09a88750b46086c2554169826a320c43a8ce102d21c9a3e7c4e70d6e061438043778c4a2dfc1bb40d181a212b20e7c7cf039d12e600282751921076e25c81db0a551b4e2858a7280330fcc00c836682e70b9c176871082c305cc0b087ea842f05843b2417582ea1b4a063c0c70da507ae0f582168e9b1d34369422984521b4a089c1eb022520e641c86d2930730c436947d383d61f4a4c0c1eb13bd0fb61f686d29237246c3694927924e1b4a3d7c7af0da51cbe39786d292f72dec3694979936e1b4a4a9c1eb1441252e0f58acc847708ec36941f383e61b4a47bc8f70da51a0634086d2927728d4369473d8e7a1b4a346c1eb0d1924b65a386d292572e1436946ad8d5a1b4a491cbf30da51eb63d686d28d0b1a14369491d93aa1b4a48cc9a10da51e0e3c186d291f307ac4f148e183d625e2455c8f90da521160f588e0906f21143694797906e1b4a0bfc1eb02fd075e0eb86d283ab075436941f783ee1b4a11fc23f0da508f611e86d2808707ac02141dd83ba1b4a0edc1db0da5156e0f5855a83fb07f436945438a861b4a2a0c5410da515660f5855883b307643694247848e1b4a0bdc1eb02f500fe0f5803e84b707ac12d425d83d609720f1c1eb03c5079e0f581e683ff07fc369403d807a1b4a2aac5550da5155e2ab86d282fb07ac0be454f83d61e5a17bc1eb05ed0be60f582f88a7b14f436943078a9e1b4a0fdc1fb0da505860b086d282e705cc369417782ee1b4a0f8c1f10da5092e12586d2849b093436942fb83d60bea182c8b111560c141838560922f05bc3f34907884a129a47ec2210af10f7603e83dc85530f5c15448f78972268a476c16f04d60a4a0efc4ab094e0e641e3418b8972062c0ef814c91bf0b1c025812b014d1f2621083cb0f91235603c879c82eb05d40468357100e30ec40989b0918f0234294473585fe1cd2034c0e300d20392176c2ed0da523161dd85090b5d201e2ea85c7154a201a45cc94d152d0bce1dd842f0caa116c0468cf1094621040968480841f12c432a88e50ace14ac2e782e905e628bc0f18a21041e19142478b8a916730fc369489b858602343ed89068aa714b42a9889b0b1522c62f084e2913708bc36947a584ea1732152c2a50f490e062e88380910f142c1464761867e08943b04201840208e21aac5d702de0d5243cc4fd0a8e3342128c2510da521b629685330bae1374428c1750da5211e2ec8c5e906b05e427f88b88f0f10a43c3482b8caa28923c0cc3b0da50f261e583cf0fd60dac45983c88ec3112430d89c68a93152436946f38ec61bc438387ab0d791b561dd878086ef1d841ca41538bee195463d8ad10ad611c4236837710e61bcc4af86d50dde1abc1ed84490c4616ec0f28183150601341e085ab107208940a986d28ec3174422f882e80db01b413d439d8db6173c6618761073920761dd8c60902f196c64d85af095211bc43a416382c61b4a409ca4f176a0f344a948118012308a401c6a3142a1d4a0b5c16b0da51fd62d68b8f0fc30f145de804900be1f3e42681a28f6314cc2c547a58f62237a3c9c5e112f62d0a3c8c3bb0c9e128a3c0c94d09550dee2e8845b155a11c432587cf06f6128a3bfc3b307290e760df839c8ef731343694779913606545df4777875612a23bac7f912bd1dae50a8694849f093c369475f88be245a171c2e30da5086e023812b02222c7a109c2130c81085e10d81e3042e13d2178c2f10da51b2e1e586ca8e9b0b8c17887208df71be4371cce90dcd1b86463833e8dbf21444af46dd883a1f3a36bc6bd0d222be435d467582da2be435e41878cea061a104c20d041119de0c380210cc619da36acad10ad61414631880f0b4d1b2e20e8c2c8d1f2534256466d98161f8a326cc250789038606f8b6901c113a613485c707960f3c1e687db09ae137444c835706c2001c1b58515033213a44d44639896e066452281c08c4f057c1e446218ea21d9a2dcc6e50ea21bc22d9c30f161516863db86b6835317840d44589889e23da2bbc3cf079602da298c3cb0b6514a61e5841d07f114963278a488a3710a465b4305860a1d3214ec3070539144604683f685b7159c29582db0c810d3e1628033069d141e50a82ea8493131c12444e98a4a13ea272c0db012e1a3a265c4b304ee1732264c7e1082d131e2df8a8e898b0274661449f8262096403344858cda199a1c6c1bf0719120e3dd8c1f1295112e081804c854b065428382a4881f09cc5fa420b8ca2260466284a8840f0834103833a830f138c273820b030d0a3e1e583cf0bb209a415b87930526023447e414784d217642e6845b0c96257c0a387d90a3613241fe41478bb209a400280030966051c3fa828f17950fbe28387a4879312cc4b1438d8b9e32121c0c457110d050e11288ec822718842fc8393130615c44e0863f022628840a480051232050c60c840f0da2116c1eb437f8856329a1a7c50d03a10d261c6841f06dd0c9632d8cc506a10c7e20e87f285af196416b8cad06a10b5e09b865906a10b465e08bef07f10aa625c85290b9904260848446854f006c5a742a585760c744ac880f12450a1625a852a84a7110c223422984962ca20fcc46d08aa12a20f2cbd30ad6140c0e0c36b09f5) (ReplayFast.packedGroup 6 0x17e44dd82ef0d5e1aec0408b750d8224cc415411385e20b9429d85f91376195417780190e8e0a0c15486e50d62044c0d88b750e150aa600c87470a7617e44dd82ef05ca0bc414185db0672182415482dd0df617d413285b685bb020416dcb8d05010aa632a853b0bf20bbc4dd86ef0d76044c0d88b050ead0a0e109828312a21bba141c2830eb21b9a141c08102a20a0a109c1a5041f1b945c68b0904fd082e29d8c7713e62c8a0fcc081173907962de8473112906c629d83910962173c44341898776140c448411384aa327a02ec05d10e619541ca845d02160b94177811302a71a74604814785de1baa089c65508ba330c17883b5003204d454b84a9084a1204475811117061bac4708c3480bb0bbc02e86ea821716fc2e2862281bb1fec670405d8caa0e5422e8cc310e60b9417883b500ba1acc4ab886a80bb195400c82550b5e16ac28284e1007a0b1c670403d98121a7200cc01900ba152c5378147007a19541058ca101b9017608980191976195401e805d021617dc512820b103a11d443a804d0b5616bc2b5863d0cfa144a0a3c0191975044e01e83c1109e17dc32a8112821700f42fb865502160f04427811381ba11d4533410b821600f42fb89b30032195402e8cc51976082c25684710865042e1dd8655007a01745f684231826042c12c8a610b55042e32a803d198a07e400c804d08ea2e04105405d848a266a01ec5f7007a042c22e83b500ba084c238855d0ad6304c271405d807a17dc32a805c821700f400c85f70caa0e54236845500bb129c031832a807b006402e846d10e217dc4d98a290c12017423886550bee1234512882f0ba600f450685bb03ca060c23a84930ad620e42d58225021620b40a9815704fe06ac1318a19064e1aca085c1890d82255c0d5403d80ba11c432a85f7091a289441785d3007a1a1c085876316ea1bc201ec65500ba123441785d30bee26cc5128493092a11b423a847100321ce40a38763072a044c38c86f10ade098c13f804d02aa055c01e86bd172e25220a3c05d021711945d7405d803217dc32a805d076a0f0424c80dd0c7e16542b7882f009a16f408581b081bb17dc321405d8bee1954321805d0caa006406e8a15028e1a7206ec05d0032195406e8147826632ec25440dd8032195406e83770e71037602e85f70caa31ec00c854b14220e5406e873905ba19fa06ec5f70cf21ce41bd8429079a051c17a405d803232ec2fb8655065612a200cc5f70caa159c31f85f70a7626cc2b385250caa11d410788930b5620e45318883009a01741b8848d05522e64295899506de16ec2e484b10a42144c1c2801906ce006c06e854f0e722e8450d40dd86e214ec2fb8567055214ac25889b30a4a2e641b78655041e16ac23a8a63009a017424688931106144c1c283670002006422488a5016e03741ee42a98a4e11d432a85670a76083c2d5888310ea17dc5318839136614941c986410f22239c35282db12a60cc40028273027e0aa23c8c1e513e606645a881e28d4b173c2e98371091a112432a85670a76083c2d584750bee298c026805d114a220c43a8893107226cc292836f0a260e1400c83670006078c5a882c901ca0f7634e83dd0e710dc632a85670a76083c2d584750bee21d441c882f0b76174c16d82f4841f11d429d85f70caa123c1e0882f009a16ec61441138caa17dc64e820f0e96044c517420f8caa17dc64e83d907760dc429d88930b56142428787630d7a083c23a883911f2130a107c5f7193a191440a820f09550dc632a85f7193a32ec1b8820f0f210dc61dd86550bee327423683950426083e2178802822711b423a86550bee3274304837106d6044c65d8395144a152c1da8763105e16942d588390b762ec4112888302ae1af428986a5180d044e32a85f7193a0dc423a853b0226289441785bb0ba614ac32082db043201341e08c270b5620e444181e30a2618e437941138a7619542fb8c9d08ea1824224848f0b4a16ac41c88830226244c5d84113889214ec1b886250caa0f640898513041e244c3784a2f8caa17dc31f42138caa152c22e85ab152e084c452496991621c3a206c0e501b61034562400d8b7e17240068968944300242f386e4943f002450f42eb85d61c8a50cc6b10d822c143574965811a293c5d38964940f028407049f78796107c52749e586ae146c45949e3833220124f0c87519c1277e0cc80068fdb175c3f6488b8ad6165c44549d599aa1d1a4e5c7510d7922f6172870e872f1d1c25e833787b20b5e283872281af04d458f80e30092017416b82e5066d034622d895f0dbe271406b839701a1222e2568b73095520362ea8357101a02141e78a8c8aef087c0e543c996c2140425788bd112e0f220eac94d01ca037c016888a832f065c0ea89a8860b178418240398072011c2bb49c78d561da453b872093832fac38947fb86720b1c3fd86ae937f05244a949bb8cb2257a44dc26d17e920961ab85d5085a0234412889a936f17545698c9286f7331c20e837b06d926ce325895e9347152446d4829879620a24d0c24b193d267e32d881c8f2b1d1c2f5856b0ca2267c4278251157611943ca8c7a933f15ac328864508ca2aea4ccccbd0b5122ce0b188b293230ed45ed498784aa142c15d8b5d06491c9e21483bb0baa14241ab8ab30a361c9c440839506de151c4fb47278baa)) (q (ReplayFast.packedGroup 6 0x2e413e833911a60a0417e820504be098c1308287035e02fc07e80bb02aa014404b831104721c044be80bc87631a1c604403d8d0e00f21d4c64b0e8d0e862ea83910db10e5e27e84b10aca13d21c3c9e70e710d9e142874485370bfc14d4285935a1ce2103c7b303fd07de3508af70ddd031e1258505018d07760ee8284824b193c3a3407f80f6285439c83670e7e11a409287430e4e1cdc00485d505020a1c3ce85b5029e07dc02984e309ce0dd41b9820700fe19ec1d8412586ce049408e807b0fba234c19f88f5050e03f410281590ce2199a1bdc26310210dde1ba801f0d6d0dc6004876e86cf2bcc565807b050e055408e88d3067e02fc07e820507410d2e23887468693323c00343378c961972195c64d0b490c7e1e6842b08a60fe2017c42f005e04cc072430b92b20d0c1e085ae85e70d241c342eb8966059441042dd88ae131216bc54113050b4632d85d5107e0d8467584af0ada15946628899079a114c40b83c1009a11bc253841d07e20dac3848857107602ac2218076859b321c4cc8bd684b727cc29542179416295c3be41f9811a10ac16187e683ef1f3446d41e58a5a18c20b0c21702c20fea0ebc5d9079a17ec65941c384e218b20dec5f114bd04c600981bd0f7604c40cd8a710b92172c27d84f710f615b428b41bd81160af401180e514e2003c2df83fe837311ac2648446831b06345bc40af857602ba0d8c5f10bb628020c4c5d508b222820bec19b09e905a6187830a82bb0d6c3bd414983ae14aa089c46b120d042e2b685a6820b30241b986ec82070f7c06cc6ef01af1e74382407d80fa01ec37740d188de1f42008c01905de1bac00c82f10022055c030c2e510d61c4a008c01108aa1954661873e8033018432a801108aa330c00c838f0dbe284429686eb160e1cfa05ec6cd13e1006605e86550022115417489050032330c3a380d10e5a27d438e40d18e46030608e86e0817b174c32a801108aa330c00c869d017a0f3421588c705e60fd205ec0110caa115400c874719860baa030c6550022115466180d680bb2c5c3ce40118caa0174089887302fa116c2e881490dbe257c1da85c10b8617f405e80c100c2034406c869d016a040c0308117044a0e4408585d10272012c080801107fa1ff41af8007020a2414125833f0dd21c9446486b4820b0bd4422825b02ba00fe0c7814c80230fc41d481f7002200fa081c4a3020e04e206cc0c1017a0174439865502fa257c2fe845b085625344e2823f011a0bd2068c0bd0182018440a805d10e605f422d86550216044c0b48103020a03640684105820a0b32081c8151106040c366416985560ab40cd844a820b0184482825b009604e2060c0bd00320174439865502fa257c2fe85ef0b82116c36f83b50216052408984ad095210ac20e84651836120434e88eb0096011c08880c118a20ab412d8905059903063a3816909f6060c08280c082d31d1c2ed8a4c820b2c4438040c18e221ca437f873512e102f632a80190e8e0174439817d08b6257c2fe85ef0b861b7c1da810b0ba205a408985db0b5e16ac282855d09da13ac2b681890d3a02f416680c1020a1f5c2544105820a0aac60486e50de61ba45f286e6817b044c32a801900ba21cc0be86df076a16bc282845b0b5615b40c4869d09d613b44af85fd021605242e889050d6e06e408b8105017a02d418f81b0816b040c53d8529016902f6159809714461c9400f80bc820b041466441b98caa006402e887302fa116c08986df076a16bc28286b7120a16ac2b681890d3a13b408584ad09521074475848102220acc0d8ca2319ce1ca437f873514ed062621588b882fb01740b480d68227044c0b4c65500ba00643a38cc308b6054e30987388227044c29d865500ba0e4436f80d68227044c02e8655072a152c0a480d780321d1c06b83970e71052643b895e822719541b6805d0032044c1ca8cbb0a96054c39c85d112be170c0a480c10bfa0ed4551851305ea092c2d5857f0092012c0be40c1883a14a43f98a9701820b420a4c05d0032044c1ca854b0caa054c39c895f0bfa170c2e085d1076a2a8c2898cbb021624140b485ab0afe0124025817d188e10740a4417d8ba2017400c865507ea10ac09c8cf282d3070c0de81b9108a0a4c0a687d882a7017400c83370e8d05261da854b003232ec32a8a970946041c4418c990271044e32a83910a761b7c39c86550a760e4436f801905ae1d1a06bc72d0a0e1d5a02ec2e502a6017417882e500321d1c2ed853b0bf226ec32a82ef072204d40898c7718e615940c4869302fa0f040b48425036227cc1058ad50b46052406b862303ca013410c81f881af04d421281b105e20b943a385db0c3e123c23d896b082203bc06b8341022a01340fcc20f03f21b9c55385f505a5086e5c687b6829310940a4810b04f6123c4b541b198b229c20b4c17d0782062463980190caa0dac0d8849904360af40b4421b83120dac639820a83f3255c3fb41b198e614ec0858a71041505f663982f10caa14ec2fc82ef072226ec0c4869302fa12d42b28c7705ca00643a388910b560d2c122821b03c610940a48639041e06c45c6895704fd06c62ed86e70bea16ca0c4c6550311044e02e82f105ca14ec2fc82ef1376044c00981b103f20aa63778283916e1c5a0fcc05d05de0bc40898013036207e437541b18a76) (ReplayFast.packedGroup 6 0x2412007c00f0e8a19ec13582890e250d7e33d826b0e250a2633d826f04da285439c80070b9616fc5e082690be6285439c8469083a25cc50941d1897e1cfa007c0b90cf609b41378007142a1ce43ec8909001e0d7c3b283590b9616fc5e08b9104d209ac2e286090c460e444828289023a140c21a81d114661c7a21ac5cb0b8a004429d8435072a11dc4ed80e90cfd140e2e286390c6e14642ac8395002211dc21a41d18b8a0cfc19e8225045a08c417e82ff0d621c3431b859103a1127e4e3872105fe1cca24dc5710bfa096c27d443d895e33ac2ad85710bfa13cc18d836a84b3096430283508863104c31b83510aea0972209c56b0c0a18da1f9c1e90c5a0d421e9c01305761aac5988bdf17721c82100c003157a336c59b40f18b7a0f4c07840f987e61d1202ac2630bea0c0c5d9833b01f21ed4434805504010fce1c886eb0e7e0fcc066c0cd0e25102e33d869c87e72dd434343b98542285a1c8c3910e8a0ee448243e393ea1c4a1dcca170676004455043918e8a0c0c49f438f8b621ada10ec3f316a5008e09a865b039e004c0548c59115e320c58f838f119a087443a83c1004607a418585ab072215fc27e43a3839e12ac2d584370902187a1c7c1350cb6073c641887513c2008c185898f0a2613b445785e886cb0af411189e08687073c2d3849b0b510c5617c8043062a0f0451f40af84be02ba18dc34b0c79073e00881cf0e89095e1a586dc841717cc38941cf88920676296861082ff08842bf81cf005a037a082c42b162503b604685d91062095c55a40df86460c8402640d9824a035600289d5072902de092863c80ef196c0f48351064a12442b786348047196c09a801103d2256418e83c1095610dc2408c59153a118c1f5842b026a196c0f48959063a0c4c1e0802301da12ac240846d10de234445783a306da277a02ec5d7095e32ca01dc95906360d0c1e0857f0b59006e0f48638800b17fc2fe83948003195c0a3856b11ca18dc1918875064201340f483190c7a004417882ef06820d1400d8505000211f40028503072a14ec10585ab0816104c1d5805f01c6041402c40058a960ee42d54001803614140a3865711ca15ac31b834506820bbc178832310ea0c840268503073a18f423281e9063200441c78437088210f423b836b00ba0004002804306ca067427d85bb0b92188c2cd8067007602dc379820f16ee025c03b807907c6036205bc085030101761c788e50022195c05b805d14f22dfc21a859b01aa06045e180da81ab022c06a8043093d017621886f3041e1a0c02c80df163a025202cc691129e1a5200dc1470cae23942b58637068a0d0417782f1064621d4190804d0a060e740f4863d0b4e2e3c2d6853b0c3a017c1ca843d08ee0dac27c84b7033a05fc0e880010036005c206818100b2017437540598dca1c1402c86968213272437240e78222042204fc39501ce027a058c41f0161042e122810a896f12dc4c541478d02051a1cec011037e0e742a284fd09d61594195468180120b9450287128a07140c60b467b80321baa338c2ab16aa2c34199423b814a030c11d466b879610741a584168cbf0ca4193819c8cbb114c40546558176192a329c3270c6d194630183270c7d02c61e5882918aa02c4088864f908211fa326c4b50ae218f427d834b06d50ef61de80668c9718f447e86388127000c04946498aba18f2323c53d107119062b78636892710a424985ab0c8216ba322c55d0ada15aa321c3bb19e2143c25181070176220c4868bdc8c83144c2b546258c4a197a199c625066511fe312847e8afb18942be457f8c4a15fa2bdc6250af5120631284808c7f191c3a3463d8c7e1d1a31cc6430e8d18de32087468c6b19143a3447588ea1d1a316c6530e8d15c62b8874688f311e43a345738ae61d1a194c3290e8d0c8e191874686430c843a3432d865a1d1a197c32f0e8d11de23b87468aeb15d43a3431986321d1a2b7c56f0e8d159e2b387468ad715ac3a3462b8c6e1d1a30fc63d0e8d184e31a8746864f0c9c3a346058ca21d1a300c6490e8d17fe30087468bfb17fc3a345f98ec200422fbc27312b917b62ea8c328bcf179c3654337866e12b22f4c5991115174e2eb898489d316f4274405180020142185c347061516ce00989868b4701fc3bc456d8bd2138a20dc4fd0835153e009866a828b051447f429b84ca0a6a293c1bf0ee9026e2f6809a83ab0afc0ea4175885a05d2292c4af10f1148621786d48a2f058c4954483857a120a288c50b19ad0e2e27f838a8a0f17c431544eb8b9e20ca0d7c5d9035d09e6303827883bb18140ee44e1885a2592264c5d513c912ce2eb889a88f717443af419782c6065a152c2bb054911ce2eb88ec88e312bc41a434f82de0d3a236c42f197111ae2178cf488bb142c66e444b89622942219c08f1251108e1258680882317543c643ff8fd62ac207ec5f901f90b5e25882d6842f12f410b43f58bb2311a111c2bd0445032e04780ca87e3174467740898bae02221eec5cf18f90e7e2eb885a86ab14341aa41ed889218420d7c7d9073d03f629f8b0e81ef10ac28840bf80221d0a05ec807101901fe0b68b6108020daa028c085140d006603f8745017a1d0c028833900320ec4262812708920cfc03d80f703da0a1a05ec11d11ea0ec403f8744817711b43a340518e7e047419f811d00f6))))) (q (q (q (ReplayFast.packedGroup 6 0x14bc1768a1d05c61994373428f863207a437e8beb0dc904ce3a286b70e7e29740994249864621d408a413382661d1209cc5fd0ae218da099c02905da00a4316873f026604e43488acb026a10ac3a1824f022a052c1248635094e159c6574249805218b40a580bb072a17f42b386368297116454b4115826a18b4191811501bd04e639a873e826704cc35d89890d5d04ce014873f05c61d1a08ac3c102660d2c1d140eb81760e52073c62d026a0af40f483510d260be43e9860304e2212c29d85a9014203aa072c0df0861032e23a8114816b107405a40c187e622ac23a80a516ce006a05ac34b0cd602d425340538c0617a2014c73f00521c8c197805300221d0c06080cb14661a72065c0110e862d2c22d83f108561bac046824881832414037809b807a1baa037c8e50752257c2ab85430d0e0cb2029c32f0e4600a40d280530032003c04d80c10df21c3c2ec8aab01960a3c08e80e505ee180c19385590b9a12ec45f814b000e01bc16f40e58bb202e40b38329192e19ac03c89f88183014c197873f00521c8c04d80c1017219ec5658743024a039c05c816706521c0204dc09b0e89035614a87088137014c391873f097e234c17f867b05ce1c4a029c69d00521cfc07280530dd6026c5a58743024a2bcc387816d0c8a1904607871281370394029832f0bbe1d1419780290e7e2b2c3a181250136049412581a5040604e4202839b0a7a0352101c6770e6d0396197842b00521764162808d10621cc41fc80e51962253424e84910bfa15cc31e405380a61bac582873e80a71d1439f87590dd61c8c197842b00521cfc56587430136014c1a582570d9a328c1b680d4813710ac32140538e86092c1b5873b00a604e4202839b000a138a029c26101361cdc3c9805304050cb61ca80bb065a19fa271c9d50ad614144478c10865f0cbc00887430e7e21641978739120a1bd4375449381021b3a205c451128110162b585050b590cbe2c28744826704cc660432d88b610ac1f886608653032c09d88b50fe109460c8854a827315ac4bc40298d6e00a4202873e805300a4128869d0e4604e41d481250fba1df209cc02904a21a7439186f3081624143ee877d01ce1da432282510e4600a420589050d3a0ca43ee81390ef90ca6391802904a2102c194869d023a0b9c4828289067909463918029065a0944092874284a31c8c0148251065323bc08e869c84a31cfc3918029065a0cbc3a182510bba15ac09cc329027109463918029065a1a7408e8743067a0bf409c855d09c615aa09cc0290de618dc31a800508ea124c22c8a9704a204e2197c40b065e2974173432f8d3a234c38082ff0e250cb63ee869c86530cb4197804d07821a1405d868280531cfc39180290de61cb411a89cf0e8a23941d4895f0a5a24742c580bb0c9100a637987230e7e0ca40148759824a2ea2014c5d9011a0c7c304842b00521c042f08a5d0eaf0b9c36ac7c30e2500a604685d900b600a45d080a102c10ca6379873f15961d0c092873f0e8e10ac39a87010c820ca44a6856719621b523a3c9c10dd51cd63d586ea8053023413482b90052016c05082f701d614ea379c7390e461614379872d817e1d1238ec34b0c060c6c31c855d0ad60c9c4b4470b8176128a384c2e705111bee2328c4e8de72bac50445858b0a1ce229dc6030c820c9c29d82de82c317640b040e7869619ac1e5841d19461b341ca85ff08a6039c253806302711b362fe856706351a1632386cc8d0702dc31a85ff0bfa0cbc341449388ea02ec5cb868509251b7e2b38475091e191a36ec5c306351b661b5849a8dab049425684a7078211d4194804c8d070c1c41c464d8bfa19322efc5df0d06287a366c25107291b2e39f865394fe1baa320c6030ca50ca630183290c8102ce0f4862d0576004c0978cc503222064155899d04ea006c1a580b28d830c9c59c4643934200cc0e7864319b11a962ba894c8d270af44f082f9014a212a345c2bd19c103d6116833f173a03d449c423f847e2e5c23a85208d0702a4335468184e22cd42ac435f84aa1414316835e8cc3129c09680e88c3b0f2c21081688c2f0c6431b45fb81be18e22f4c3190c7116ee2fd8b7c8b5302ec00d43a3874612b22cdc61f0951164625481cf0b5515962ae88b10ad50a7e2f08099053d0d7e2b585ad171e0f041af4559864e0ab22a5c32d055514ee34682aa84072f1434582030675015639180f90e7e18c42968565104e077453f858100aa1c4a289c6e5136a1a52281c1350cb612aa24fc62d026a00b406f835104aa0906407824108ea18d42bc84358bfa18e2209c1e90c6d0fa61f4836110ae238a1c8c11f090d0d7e06f8303800a104a10cc475101d078e1a58638801f19ec1358269001e11241af830303c6252c14488d283c70d7c007811d142a1ce433d826d089209ac2e285c90c12116c22f845707220e5421a849f0a56078c10c88e90c7d127e2b38a330e8510d62e286170a322f8431b4303801e19ec136826f000e285439c85c906c205e44d887ef06050d7e33d89050607003c33d844904d209ac469897705132694390400f8cf609a450a8739017209b413780070b9616fc5e0800f04d61f645c8835f051210d408e833d05fe0c0c3878469024910d619c8661083a1cfc21a849f0e1d10d6332852f0e850a26007867b0c120e441d486011756) (q (ReplayFast.packedGroup 6 0x2edc55640679776015635b872d0e860184014873f04960dc42ed83a70856030c06383bb0a1e00cc66c835306b21c8c076891b000e02140b38055072a114c40584c7138a249404f894d066a12940338465088206c40f9871282cf0e9c063874300c224b437540ed8986053c45d81ca818f030c1d3842b00c21d0c125872d075e031c2ec808d02ce0b14076822310620fe438d8797038e073c0ff87b30a09031e06380290dd61c042f2873a818f00a421585f10dd61c04184853081870e9c21580610e86092c15f80c30a1e00cc1148afb051e3362061c3a702da100415f806108561d0c125836b040614145728195018e21f41db8b41055e030c3174203852a02e401485db04050ebe1b8872284b3096415088d284b31bfc12c8710874f0dc434e8061074e0b9c1d243a780521a741f18722874b1bac00c872286e31cb41d2806105c6004c1968b8d06e200a21d2c3a5065b018419643a58d3a0d9e03082e318110d362ae850685a70b4c17882ed0df10b4e39989050dd1096643385e70e5106de15c8269036e278c45741d18fa60d42030c73f10b207440304223811a20c4398415b82b62c7a0e2c6210e19018609d806102af0bbc3a2406183a21cb43758061038a1cfa030c02901f21cfc0ab872300c21d120a3c029028e1d1209dc02901f21c8a088c5ff08ee18e206ac1d30446012c20982590c6900a6169802901aa04ec071c44f05c625da016c35105fa037c01681c70222038a183c1e9117d0c0625a857109e90b4e3a280d502760bc2153c6030c2d0a8e35d80130e0909662e285ff119a11f20dac47d0d1a194209dc0290e7e04ec0da423984aa0b0456b87bf0fe904ee06a82ef027508ae4728a0f045508de12283508457104c111c56f03a70af40f487bb04b2088c0264111812e04420e2c53518b5035639180290e7e035409186e0836b06d429a8744836b316c3a2413b82761cfa0c3c69700321b9209dcb750dd504460c182a281ab07140d2802901aa239439181110e862414508860102460e1c2e886870c461c4c224833d067e3194102823882231c8c06a81c5005204ec482809b120a048c0d286eb070e0cfc19e8225045608dc17e86870e261ea41808079030e04443cd8701057e2b840ca8909054e215a088c5d111ca0e4c2a184b50ae204e40ed863f0c361f24232847d0f1e041c0888195037612242168702830f00240c3866882771c8c01480d502461a1c5e78712824f074c0da40d585a600a4183872300321be40e28167142a1ce409381a501aa1c3c555813b0fb22d1419e40d585a61c8c18380190df200a409380d506790c1e391802908d20b4e3a28723038a00a45dd83670d3a1d0c16981a5060e0d3437581670bb202344968ba10e050d36091833f142e0814227834c860f113c3a1886304fe053c1d28737060e1c021d2c44f02460cfc50b8205034a0d3654382398faa08e2183c2bf04510b4e0d2844f0246237450b87b9075e081414bc0ff04710a3e42687648433235c35c41c5838a1ada0fecb9b0e45071601487230b62071448281c50e7e1a1c3a341dd8ae207720e2c6b7038a1d120e0c5c7079607020e2c6cb00521cfc52e82e702ab113c4bb4067809a307c03341378c5a006c10c83f28267004c09a828f0932123409b4029805204cc17786eb0e7e04cc01482e50e26098c3da82f0826704cc3a24137826e28fc254854f074a010a099c13300521cfc0aa82bb01660fcc12a8ba882ab055409980290c5a1cfc5dd874304aa07141928351009615bc31a8497097e18b412a85ab0c6a02ec18341c58e7e00a40998bbb0e8605541d38029069a00a4316873f09761c4c2f9835f038a0d2c26041c5805218b416382c1038a07f431a41c580520d7c2ee825505820b1c3898465038a15bc14b8c0908610a5e351869705a60a5c5a141c588ea00a416382c104aa18b402683c1038a07f60fe8c090c8a1bc20fec6450d45071641c85ad03fa071403344bb84aa0d7c31682e109c60b8c1928ce10ade12ec31a44e38c5a0b8416382e306be12ec260ca2b0c6912ee29a84c102ae1774232834b0863144c37842df8c5a0d44112880f08ea18d42ae87b082ab074416f802901be04dc0998323101e0c64316815507821644254856705da32c41cd415580520c643a181550e7d0e9e1608af30dd50b7e01480df026e04cc191880f03d20c6417e873f0c5a0d2c30f843105be1d0c1e085ab074e1a7439d871314ee1c021d3c80f1292153c1d3804285bf0b7c45485b50be62a2c47d871885bf14d424e873905be101609b8404893b114430844318052037c316832306321cfc0aa82ff0e851016215828e82ab0554389439b87361b9c16a87388737262439c406b8bfe114c1e6865d00d603a4223428f858e2482099c7450d6e0a3c35b802905da1bac39f8be302650cb617686ea860f191c18342ff878202ec30f8684826704cc3a242df913e1a62099c6b702660a3e52e873e82ab17cc4544133826600a406081550e89088e0528223033e09cc5c140c18c5a1ac434881e9057a04d4060415582661a74014873f05da0a3c16f81550dca0bfc37b415585be04d43168155065a10ac1cd8635094e0e8c15e801b07e617142fe824d047a093c2bc8a7087471c342b38cb0873704d4316847511560d4417182bd18690cb65c487050eb60bfe127868a85bf) (ReplayFast.packedGroup 6 0x42c2ea84b10a320d742ad44df89be18c2398c10b096214dc27d460782a22762265c6070995168e0f284c2896712cc003451d856e168a100c4fb072a10f426141af8216190c2b984ff05d611c434187eb00ba06bc28e855a83fb1a740fe810b159e168c35b4029840200a2397cac900510fa61f48028873b0e74014472d93fa00a2394c7a7005103c6078802880bb01740144105820a00a2393cce3005107e60fc802887430e840144189831200a2293c52700510b5e16b802885bb0b74014471b8e4e00a2207c40f00510036006802885a30b44014415d82ba00a210bc217005103f607e80288e132e440144397872e00a203fc07f00510bae17580288de7314c01446d38da600a2370c7ed00510f261e48028817b02f401446db932200a22e9c5d300511b3e4db80288d9727dc01446c5904a00a2264c4c9005116ce2d98028896712cc0144197832e00a20bbc17700511ab648b802882d705ac01446a398ea00a2349c807005105d60ba80288aa7154c014468d8e5e00a2342ca0300511a0e42880288cf71ab40144669918a00a2333c9830051149629280288cc3248c014435586aa00a2239c4730051145e28b802882c7058c01446538f0200a2328c86d005119263c380288c8f293c01445a38b4600a2238c471005119163d68028898b131401444cb899600a2313c62700510d3e1a78028871b0e34014464390be00a2274c4e9005106fe0df80288a231444014462f8d8a00a228dc51b00510e2e1c580288c53258c014462198ae00a230fcc0d0051117622e802887cf0f9c014461b991600a2213c4270051106e20d80288c2f18a4014444b889600a2204c409005117de59b80288bdb27fc01445e998fe00a2044c0890051179663c80288bbf311401445d9923e00a21eec3dd0051140628080288baf1fa401445d58e8200a2257c4af0051174656d80288b9f221401443ed87da00a2275c4eb0051171651b80288b7f1ebc0144579952200a227fc4ff005115ce44e80288aaf2ed40144555915a00a22a8c97b005113f627e80288a9f26a4014454d916600a22a5c83d0051152656c80288a8f236c0144545907600a2219c43300510e7e1cf80288a872464014454197e200a229fcbff0051108e21180288a7b17b40144025804a00a229cca31005114de49d80288a6b1e8c01445318e7a00a2146c28d005114be42a802888231044014451390ba00a21c4c3890051143e3ed80288a1b1f14014450b914e00a2284c9b90051141e43d80288a0b2e9401444fb913200a2271cbc9005113862a6802889bb1dcc01444db90fe00a226cca570051135e3c18028805700ac01444d5974600a2269ca95005113464518028899f1b6c01444cd8ff200a2261c9b10051130644b8028897f20dc01444bd8a7200a225dc541005112d629f80288963136c0144499899a00a2244c4cf0051057e0af802882e305c4014417982f200a20b2c16500510d6e284802882b30d6c014405580aa0562221c0550a6d11062a38028887b155401444318aa200a21aec35d00510f8e2698028876f1344014436186c200a21d7c4d500510e9e26b802886ff1374014437189b200a21b3c4b100510d662a4802886af142c01443538a8a00a20b7c16f00510d262eb8028866b173c014432f86ae00a2196c50d00510c363cf80288217175401440ab805209a415a85d50bb62c54014865b09fa17c42fb86310a5a236c085883f06160c943b282ad015621d2166c02909fa17541ab885f085a220440942af990622aa153c8f70af613ea152c029095e175427e83a112f615241b589831076215c447808501421ff42218394851f18b42ff85a8838700a42ea83cd038507b601482a50576168a07bc029011a175418f853304d6094c25780ed06d607b407b88990ae2126c26684f284d700a404687de84cf00a425784fd0ad607cc27084f30b9609bc136836b19be001a129c029011a12bc2ea8501112e0b140b784270fc60a4a07cc029095e140444b87e501f1092e22782ed05c2244430885330e3d08a6014808d095e17542808897084e0d22111c029095e175427e85490ad6268c1d082cd09e9080e2b58605054e0be20f9c029095e175427e856b074200142798c5f0b9a0dac1e78bfe81f300a425785d50a0205bc07c84db113a0dac1ae8005108d059e01485d50bfe02ec22983cd04a5018601484af0baa01820a3c029095e13f41d0888f01b103e601484af0baa14040b7874109b613cc1ae856b0ae2156a076c029095e1754135860318bd018626d835d0879015625e802980c21cfc02a872300520bb437580ed0d3a004c0a386b681db0154030872305da0d9c375402980521c042ed806109e203b437582610d0e1dc202ac05500522c5407c416180260af42108a6d0152014459087fe82770f1c254405580aa0cba063c0bf0df1015609d80550e7e0584215869d14fe031c01485db0c1227d44698a3b148e0c24186866704ce1dc20b0c029027601540b389670e7e194c01485db00c2176404687cb02c20b9c5d084f082cf0154014869d0e7e29fc375806102cd06c62ec83ff011e2afa0b3c2e707c6031e06387228277031c09d414785c62702063c0c7065903b603082e6818f1cfc53f805480cf0214050837e80ab0154033873f00522b2c07c406780ce051c39140c385e21d1204fc5bf098e))) (q (ReplayFast.packedGroup 6 0x1c4a0d7c0bb08a6129a004c00905c62e3410585b682832e1c62f40f9895e13dc52d84f280e3003c21684ff0ae61cf40b18177079a001c0428646803f1bac380874505ce178436a40198032007c03880f90e8902c608584af09fa0e8405840f9816a033413e80f902821d0c0d3caf10d6d0506007842b019a042c25784fd0e3606ac1b584f709e6026c0cd85950b26073c34740f9816a137c066827d021603e40d38141035713f425783a1019a003c08580a90796105c2838857087e187c1ca817b03320e5a0d3c0cd04fa003c0858421028318c41b5852d013503e6321844f1325033600780bd00fd02d6007810b0dd61c8c129808d0d6e02241168ba1029e059400381ab03061852038c745001e006401e86eb003e042c2578b1508561c8c318852d0cce215c4b3826f0b9a1044066403d821602343418ba0803f1d1400c801f007a01c40f2800f04fa004c05a84de80e3079413e810b001e0584009864306d601c457887430137151c4c0854480e312bc35e81bd0aba2cec31784f2807b079400c800f02160584152864306d612bc33382e3003e0af442b8b1500ce01c404d401f8216003c15e86eb0e8a023404485f1192605944878067000d006638085db00321c8c184801f0d6e00f40d386ea807b1c0418485db09e2274c173401f801e094c40086ea8033176c38084f10ee2098417086ea801f007c01e80f90d3a003c00c8723028200643918a0f037e257c2d484cc8283007c01e80f90d3a003c0df83c9095e07a40008a0f05e204e431b86390aba11940a0852d08621d0c5a48258828306fc085862300c311241c8400f807a03e400784af0281003e00f803d01f21a7425781af00c210c425a800e80c3007c01e80f9037e0f243218217053201820d7c167037e0f241778a0f05161abc209822f0aba2a7c2a986430dd903e601e801f02161a743a281af0dd6006439181ed0d6e07f4321852d15ba1a7400f803d035e1bac08580190e4607b435b81fd0c8603e421e84bb051e0e520d7c10b04d207cc0d787370a3a0dda06cc71b01b103e6085801f03da00f40eb82cb01f212ec21e810b095e15cc0b181770fd60e5400385ff0f490b2e08581ed03ae190c07ccaf701f227443a741d7821612bc36381d70cce215c13785cd0bfa17fc30184fb10c21aca137c3cd0fd6135c0cc816311ee0e520ebc52d087a12ec332839503861aca01ec01f0d3a00f40df83c90d6e075c375826f03f9075e01e801f015712bc0eb84cd042d00f6085801f0d3a02ac00c872303da1adc01e81fd97ce1cda055c7450d3a007c08586eb059602ac3188b3b0a5a1d0c321854703fa17a2055c01f0d3a1bac16587450be202ac52c87428597042c17685bf0e461d0c0d7811d0a3a250a153c29d16621aca12cc39500f6070c542400f872a0f340eb838d001e1ba210bc1bf079201741e784e90a1e0f720b3c1bf0216059c26b82730332058c47b8bc718d1059e25786850cce1fac0038275071902d6321810b095e13f41688547075e290c4c087648163106c1ca409b895e001c0cb8199054d01c621d84d0807b190c29686310e89007e085801f0e8a1a7438085e1007a01c422d83a9016a1e2201ec69d003e1d1401e80b10022026c17781670e8502c634e8701003e1d140df810b095e1d4439d80b118be1cdc007872300022d943a1416794661c8a0a0c1bf0752257c26680bb02ce18e433f82d9180101c634e8259042e01c40a0807b10c909be19784ff0ae61764225814f18ce0e520a0c14100f61e743614141895e140426085730c4e053c3f5827f04be0e32038c21704b201b4038814114660bbc35a89d10e4905060df810b095e1404260816f0baa152c25a84fb079a2954259407180da01c410b406d821613fc036847105d61fac1c6826f0a7d01b62b98643065e13341e68181071a005c0a0806c842f007c10b8743053318041ce428b80020bbc37b4217865e190c2b98217079a06041c6801702820a2c036c84300d909661d886850c8619ec111890500c103e6257877d0c0a15ac27e8525000a0cac31e84f3042e11dc1b5409b807a1a7404d814f01f22b0c37241b98c86146c2ec8187896a0e5204dc0110d3a15cc04d80f90dca2c24358870313b21c3207ccbcd0dd5026e34e857308b606fc08585010a96175425a84fb013603e4372818700f61bfc14082e5171903e61b580ed0532219c1848bcd0dc503b65e686f081370f3420e81b880e32d94376403d807a1a0c04d403d8d0a06fc01e869d13761a1c12c403d87ba19ec3428643120a00f4030c6af0d2a1bb44e886f6803f1a7438080ed0d9a007c25880ed0d3a18242b9873717ce1adc038806101f20b2a00fc7010d3a007c0a786830cd5007e2f0810b095e15cc39b8c890e260dd400f86b70a02249c39884c10f4112c6076869d0e0212c4366c14f0bd219ae48086ea8bd317a40b783770e6d12c62f8810b0ae61cdc1bb87cd0ba903b638085e10d3a32243c587130e762c540768af70dd5051e1ab874281b312bc1d08125028e0364366836a80e315cc257810b0a0213045ad84b1031e0d743f5800706be0dac335800500e217321afc501095e051c2ad84f280c318b42b9850106be018239ec16b095e042c2a183af09f617f42b8825b06011cd626184bb07291b66257810b07ee0fe427d849907961b622adc501095e) (q (ReplayFast.packedGroup 6 0xd1c007836b1706025c42486f10cea02c645b8718813706fc26686230136189204fc00f021612bc210809f18bd01ae0df800f02160f3422b8c69071a006613a80b1000d0006004800f021612bc00c800108560ea429381af01760794096806a80e712bc25a849a8003006400480e90532007c03980010e4629d43a18129067e0cec08d8737075a163410685628163022c38440738032002407480b106d612bc28084f30ae201cc27d85d108620e52039c019001212bc28084c1016203a41b58579031e1fac1c684f30aba000414c8743003e001c039867f0c2603dc29687230462162a058c009037e003c08584af08420f2c28380b1181612ca058c00f001212bc21083cb0a0e042c0df8c5f0002007c42182f48033002400c81b900220004058836b017a007c3918a7511121c0201cc52f02160fe45b5803901c102f6007845b085614bc00883f1021612bc28080bd099a17542e787650a9102f6280800f0856042c1c9865d000e18840c7815f01a502c6007800908b6007c0df810b095e317c1fa87c904ee0bd200cc6c9001206fc007810b095e10841e58c5f0a0e19b405e84af021600240df8c5f04be0064007801f0b4202c205ec0090032003c000801f04a60bd2000c009001e038c5078001085604d4036c1af0a4d000600482ef0012038c06c800105ca283c0df810b095e01b45c680e906d602f421884b5072a0f3422b8c03093213dc25b80f8817b00240df810b095e02f2074c009001e0cbc21684ff0bb2112c1c0839480db038c06c80010012283c00f81bf021612bc145806d0dda1abc1b583ad045e163c29680bd8c462dfc24d8798800300245078001003e06fc00784af017a1404260836b09d613dc02184f30786087c51f857101be01341ca84790c71036600480e3141e06fc007810b095e108462f80d901ee10c425a839508ae11dc08887cb0cfe0c8c07440f7803e00240df810b095e188c5bf845f072a15c409c89bf0a55038e0048001067206fc007810b01b2038c22d842b0372196417789bb026a149c2568113096a19741c08b6306d601e424c80490af613e40c182db02121b8a071c0d90012007c07180f701460bbc10d85b881ef038c00480d9003e06fc007810b095e10841e58c5f04be0bbc07b87b70d6205a435940f78dca05a437340e381b2002407b8431096a1b24280800f045200040df810b095e108462f80e3072a09ec420815f020103de07b810b0baa05060a78c3481c7003c042842101c503de280800f0452000408585b9084203dc25a84cd08ae21041c087c907c604065ab818f01a715ec10a80d281ef003c2108501021612bc2ea85cf0a921d9454c80e392d6237c32740d985ca0022051c9cb0d61006600784210796141c00c401f8012059c00486850c86003c00f80a3053201bc33d81f30e85028e00489051442028c27840b5813a0e72058c6e50dce1d4430e86f081471a1c004401f85e2002200cc4af0ed9002600c8009003e028c05880cd0e4609f40388a75052a1d0c05a82cf067e1e1407d81a70d8e08cc35f8c2a816b1d0c0a089ae80e3033400784af0ad613f452184f3016a0dac2b98071059902d60078421035502c6051801f016a0022051c74500320024007803d0dd606f408584af04e2070c30185cd04de0b5c333843d0729007e00480cd0032003c15e81e9003e10ac147862d026a04e41a884fb0146039c04686ce8147003c15e80cd01460aba00fc7450032002405880d9003e07a407180cd02f5038e25784fd07420c0a06cc1e90216003c0b082bd095e09c40e186030d82212c05080a5036a2a22058c0e30e89028e32181fb0ae5007e004801903d2042c00786eb011a02241348c931706059446040098032002400f80f701b2040400c801f016203dc0048b8d0e02036400789010146053c4a6855b0327064c2eb40a3895e1404260800f017a036421589010502053c03c855b06be175c5ab836b000e028c0dd419d8c9a13fc180417b8e860506578819c81b313f406c40b181ee002400c827d01620504080c743034e1d1207bc01f0012006400786eb0e8a099c3a185330cca03dc3894071802e05ea00fc0090032007c3a2807104fa077408081ed0e86075e29981d683db003c08584af0ad613f41d084f309ea00141b584210796317c25b81eb04f602144b583fb08ee187c1ca83e30a550776038827d01621d0c57886b70283180c08584af0a0213040a0855b02be07b2058c603001e042c257856b09fa13cc27a814101620f3426581e50cbe10b460d863e828312bc279800f021602f42608b5702820daa038c00f0dd61d14391826b04a6099c53a87370e8614cc49e401f8e8a002400c801f04fa080c038419d913e1aca080c643089e0672038cc3d0e85007e00c800f0dd6099c12586ea80131d1400f8019001e042c25780090856040403881dd171a30d4140814f00f20c7c39886d917fa1c4a0eec00f085612bc0f28543095e003c21581e50216199c0ee84fb0a9a1fac0c4839483cb042c1e682790996141c0034101801e10ac08584af017a14040b5864503ca198439883cd0bfe02ec229806b088e011c08083c70949002600f8019001206f20ebc6650e25002600481d70e8607940f9c7230c661ada0f6c7eb12dd079608584af0a0213040b589270f421cc20ebc10b0c8a154411141bd86f6) (ReplayFast.packedGroup 6 0x1b9c23284670c06006c30286f7187a0b8a04cc07300e32bdc34e402b807e0004313832f065a113c05e836f01320aec03889410e8609541df802b000e09d458a825116550266197844f01321a5c34a826104fe18440a7852d06e10266000832f023e2bdc2c486f10dca0eac04c87c105e502f63a280bd01970b840aa40c582de18a205ec0c50dd62c5c05e40c58d9601e437580bd889e24ba056c10b134e02b418e81e9194a11fa01fc03f0dd502962f58000814306a4380409b800207a415e801303a6181411b40838a5a14cc2ef86f680ff0d9c1ca407380021b942f586ae80e30aec313832d048e05ac01581c9164e001c0c88b2a80bb189c197810b07ce0ff40b887ea80a31464146400f9156002607780a5019500060048001095e036c19a800f05de01c4028809b01120ba403f83a900860d8c039805d07520cd40df850f0522122430a805b0c4613b4246863c80bb0cd40db82b9037e01740008ba1122a20141eb8b21018a034203fc269057201fc041850f05221854050819b055a043c1994083857209a42578ba1017a2012038c009001e036c0df805d04d20cd41778001095e11c4038809b057210bc1c5805b01060f5c287800701a20ba405ec1990ce1016e5d0805b0142143a04dc001145101ce2a48509017a143a038c00f01b60cd423885d90d1a13fc00481bf00ba09a41778001095e01c4075815300e60ba407e8623096a02f404d40fd85d20ae419a84710bb21a3427f8269037e12bc30c851303d6001c0508a55055a0e5431580fc81d7000404fc73913d21a7204dc00703ce143c646407f80fe0402007c0db037e0024000809f00fe044439c800f01360204086872300ca0ea43d4804302120c9c075409b837e0004374838700ca02fc1d48043013504360008386801f000408887390012027c06d81bf066a1a14089811b0102043400783a9016b24cc311400f816a0004007410d8002043208dc68500021ce403f81bf066a1ba43578387017e01141d480430c461154513839505fa04e2089c685000206fc19a84af0bb217140ae816310ae001c1c683d5072a1c8c032857103e214aa088c009013e01fc00080db052a0b9417886eb01d2042413185a0821302045ce86b2820f0ae413480a10ab20bda080c2690692065428e839f056e15544f6407f80fe00cc30b40f98dce250417140f7916e1c7a074c283054501ce257857502f900fe467802583ee1d7200fc60305f1006631685ff017611ac2fd400980a2036c00f80bf05de002401283a9008600fc00c8395075202fc0df80bb0c721adc17e8a26807f0ea4039819d09de00fa068c3a9037e115405d84a70d4a18f200cc3a900861ad400c8394807f15c418089f301f900661d481bf066a115405d86230c7a15742a9400980a2036c00f82ef002206fc19a84af0cf6002421884b5004a0ea400c82e903ce00fc05e800708e20e5422a80bb0c7219e45a6813a817b06fc19a8a55099900fe0b784af04da00fa012c0db003e000402882ef01f1007e02880db01d2007c01280d105ea0ea40df83350d0a02f40d940d1804a000400887430e720ea402181bf0d0e255404dc6af0dd2026c51340258752010c00881bf066a12bc00c802502020cc433c8b4d08ea18f42b8839508aa034425484a707aa0f1c204837d000e057c2a5402587520064280867b000200443a1873900860cd42578025051a124c29683a90dd21dac266894d08aa02ec3bb89cc804b0ea433d80110e86010c0df80250dfe08c419d809b85fa03aa012c09b07520b3c00080110e861ce4395867b037e1ba4446823106760bf437d8638803f014406d80e905e20094172820f0dd61cac1788b8d004a000400f4043837e0cd42188ccc804b0bc41d481bf066a00042578501003213ac66281010646037c407804301ee0a3425a839508aa02ec1a08025000e0f545ec838c808710240218031077904061d481bf01d718e409c80ea81370fbc04d40e98002014406d801101d2003a07cc011001d03de0af84d281d303a406d40f18d620b9410940e9943e039617284f080d301a404a40e385ca1bf206dc7450002161206cca530e71035e163865b04aa1b6c67085f70629034e58b80d6819b1c3c4a886c6817b12bc2b885fd0976096c0ce405584c21682010c0550042198c33940ab943e2024375409f800207d204dc4af06960da40788ca880e310e4230406b9216036a028c0010ea9011e13088cf003f1edc35d40198aea064a007c7390e8601143914009869205bc2ea4001803e00240df800f02160004066806b008e0144074801908b610ac1f880110a4e14bc32c87430e4629d40038273033231a40e0855d067e045c19d858d05fa0eac15980a5066d01460558008808f003c08584af08420f2c62f850710ad0066000801f003201c402380cd0e4629d446e4047801201ac066801f037e003c08582bd02c2283c00d847d020e011c0724019801200040df806b00320fa426780510e86112407480cd0e4618cc091821880a3000400481bf00d600641f4845f00a2097c1ca850b029e09fc375405181d2042c007800102c20dac15e80cd001201ac00c83e5071a133402881310a0a0fac003814f01c2066404b8b5f0dd62124435871880330004007809b04e6006204dc009000201ac085801f019a03a40df809f06d6026c17284cd0c46)))) (q (q (ReplayFast.packedGroup 6 0x3c376805d8e9e2bdc34f402f93ce00ba018c2c7006101661d586f30d5d0056000800f058e1d0c0a3825502d614c41ac81c9002a081a017c7390e9200bc02c86eb0002003c1b68af9199619d417882e5016101663a4802f00ba1bac17882e500b2018659880a280bb00042f186eb157200ae0df8743028e1c9c16e83e9005500ce0078736806300040078743028e195c1a9872704aa16bc1cc87e0805f000405585e301c900a60008a810bc61dc2007c00f05de00a200bc017012900a60198091006204d4217800f0cb20bc4014829500260af417280bf005e01840748081173a000435985f500ba050c4ee40618d5e1b9c117805c805f0004018803308da0dbc15e8013026a10bc048800f0cb20bc400881bf03d2104c1f9807d042a12e412e8c1f005e11140ac809480bb00042fa855f13f611944de84aa805300cc048800f05e202fc375802905ca00d4395820e806b000438286bb030a30aa014c001006200cc09a842f012200a2019c05d000200c400781bf066a00cc00982bd006a16040308a0f05e207a4209801b0aba119403e806b013e11f436883930c4623c429683511692045c4eb86ba813f0af40548483043e0ac2035c00f066a0cbc2168ca500d611f203ec12b03a101ae15e81bf066a0f2c056840f0ffd01860348035806200d4019404784561d0a01ac0350026003c37582f1119e003c35d82e5055100d601a8742806700c4007806105e200cc0398047017900ce00782e50dd6233c01982c7065a1c1438b879d00f221ac0a78c21039a203c0c1812b00d501860008031001e0cbc2f6842d0d260e04030807900e6133429e40618002003c197842d070217b41fb82e508be01cc1ca81410a1500c600782ef001e00c434e809100fa018404f80a1037e19642d48335099a02d2051c6e7053a1aca050c6ef05ca301204fc001001e00c44be80be80c300c434e80610123003c32c8043037e146c0c389ba806300c402ec2ef001d00c634e805d001e00c450781bf00fa047c048801b08ca121c22682e50dde1ea438b409180ba018603e810280bb1a740078031006a1d0c1978a0f037e0184200805d0826006c23282e5000215740df8335072211243118431096a154c4f78bf7009627ac40c86b316621aba02ec061001e01745988c1d01c5017619786e500e62a4c351807903021e6402e4061801e00c450781bf0122006c23280610de201ec17287a90e31018603084e28123047c04880ed0e0d02461e584e30d96107c53e40318062027a034c97d000100c600780310d920cbc0df83350796138c365845708be01fc1ca85cd0a16005c42b4031806a00c403481c5000202840514069806a00c400784e30d961d0c03c80690f360d9c25a853c80d3036c0004035865e003c1ad802a8063003c36486a30f36138a015c1bf0cae0d4c23d85490b7601fa007c00f0e89006605982bb026d003e018800f0056000417686c500320dbc06587430a66127439c402b8062003c04880010d8a00d2007c03100d2003a004c13500260af40f480e7051e0fcc171823d049a22ac5958008801f003c01580c50026039c07540c5818a1ce44c48072818b00040158135085e00a619682c700510066015862d026a10bc1a584a7199e0064231400f800200ac2f6851b018a04d415e81e900ce039c1f982e3001d031600085ed0bba1f3a034c031018a034407740298066265c014806881df2cec075c2e30735036e35781a90dc90346349832f018a00ac59d84c90b4624d40bb84490fd61922062c0010056031401ac03506de1d0c065c02b085e267c1dd835b12b6140c21b8462806b00ac2178743133e0eec32d8034818b1c6c3a140318062161204cc94105d9024659d82ec806b334c0e78034811f087c2bf40838002196c2f184a3095a11940978875149a16b201ac8750cd100c6000802b0a361c6c214808306de00c404c80c5006a112422c809108920cbc068808f010e1cb406540d1865e2994065c6510c21024619786a90ece0e541b38091010e143c261852d05c225b4307409180020cbc367870d05c2061438f8265053d00d631680910852146c197810b0c92155c0d885c70b96170c1e7850f011e14e4065877f070a00d425640cb8002147c28c814d082618dc19081a0818b17c455b802b085200c432485570b8e032a04cc0310d6e0246160809880630004041836f005610a438d851b065e00c406280910892116406880db15e224bc49c8079029e299439a40db8d520e5403d8367053a0a1c2a1814f0985034637b882301f10246015862d0852146c19786490aae171c2e183cf0122002c00b8445070a130c06f83b312c218da018c00101060dbc01580c501a21124375803115ea1a42018c02b08b218b4214851b065e0cb41c483830062123c06f8635072a146426d40d188520cbc08586490aae171c1e780790122102400b86af09860a042968aee818b00ac2f88ab70be210a419786490aae171c1e78091002e1f3426140838056031404140cb810e0cbc28785a2818b259c271408388520f2c0c4851b0c5a0d2c655839501be10d2015c7450056020c3628284810700ac1c38693065e113c48786110be614b4261814f1272020c17186e6817b233c382402b8e8a032c015409982de0d2431380c50b921f64149402b8e8a02f4015891101321a7457b8abb0de2) (q (ReplayFast.packedGroup 6 0x40df862d058e04d4007832301be0c8400b81330c4613344f780bb0c7900be3168043001e0b1c2c081350cfa0d441e3880f08ea077c254842b08920f6c37740178002010c0df836d04ae0d2c21280a700c6192c20c8017043a142a016c0010c5a003c1b6802d005e00c438780110e1900c600081851162157401580310696109436e841480631da40088766805f1d0c00886c6803f000401280190006003c00f803f0b0200bc28a81a70e0204d431682610e561ce413f810b085606bc0a785370cc20e52017c02f00620c640eb402f80020b1c24f81a5026a18b4007836d1312091c1a882fd01be011c01782a2808f1e7403c84e4807f007c016803f008e1ac454087b6808f007c0168055007f04d4316803f0646037c45580470e1a0bfc1e0805d0b21011e000803f064622ac17e8975005a1d0c08a872b08561aea01fc001026a18b401f804d0e1a093c023805d08ca0d2c5d7870680bb2624382842b0746129a023c3590c6a16ac05d8475008d013600081851162157431a80bb069611d42a1804d00561d9a026c839008f0f041da804d000a0e541b38148807f00b409a80b90c5a1d0c06083590e561aec085842b035e052c1ca85670bfa0b5c0ed8635000e1b7c3e5402d826a18b40a382c70e86008c498401f803e00b4039403b80561bc2016c609005a00c418c82f880630b1c09a82de805b000437285dd048e05ac171802d0dcd00be12b8404805b099416381350c5a00b416a842b0ddd007e00086e50c5a1bdc00f86af030a159401586f106961094124863480572d0c000401f826a06940a382550046037200cc003004a003c00f869d005601740188019005e00ec17282a6807700ec36340198032011c0df831705f100c6015801f000600940188743002200fc363405d80020094147862d001e1be451681bf0022010c266801900fe26ec28a828c8057007c34e86eb00f62cc43ce88bd0df9007e01280030c1200ac02e8019003e011a02ec00f00b3005435b404783d218b412380b305760d4200dc1e90c6a006c2b385c109f6130a020c4410b5500fe00781e90b6500ae3758701179a1a72011c2550c5a037c1e086f30b5a073c2cd400380020094001802b004625f406380c3007e1df417280f6807f00440a881a5135e254438783130d161a9c1b240238056000c012800112fa069401f86eb02a225441438743126a112403c8135001e196c4c487390e02042c215831f057a008c2538c830901008e32d8135001e1094054802302b500fe02c86ea80771be4303874e8063009434e8031053a031a018c2f10df21a74017cb310e9900ae0018029801e00560fe869c800700040128003002a25f400085dd0e86004437580290d8e051c12a8013058e33843878a8105fa09fc0a7897f039100a600087430cb604d400780290d7224d4224840308ca26ac25440298cb6051c12a82c719c20bf400085dd0c6214b41a685a6802b01a400187430d6e00940a38015002200a434a878b0dc90076000810b06c21b4c01b85770afd000e000897d0dd60094001801d0e7600043a18011001e0db4212802f0d8e00ac52986ba805717c40858af9079600ac358402f8022051c06b401d8e761d0c37586b7004a051c00a8025002200fc52980d3004a107400e40158cb6003c00a85b280570984560401d8be2003c39b860d089226ac0414015800200ec25e830a8007000401287430cb600443758359049e000c09a80150ed21af44c4814702d6004c16387530b4e00ac1a84015800204d405c87430cb600442ee800f06da109400a86c713121b5c17184f0802b00041278359001e0db40a3816b00260b1c2d385f7083200541a881c902fe001c08583cb0a462632001c6eb0e860094007801d0e96000c35e401d804a1d0c01786b70007000412783590cb6051c211816b0b4e1b6c1d583c106f2007425f81cb05761ecc10f81a303fe000c020402f8cb6003c34f86b900f6108c3ce8281078202bc381402b82fe042c3694025804a003c31d402580020094017802b0062004c0234031804a00ac01886eb05ca2e342d082f0805700940178a0f05e206fc3a1872705ca017434e84130036159c21b806b00c21c9c1a9802b0de60e64230406b8e4e0d4c00786ed072a117c1cc86ef0de62364357405d804a00bc178874305ca1bac5c6805d04fe05445848bcd0d210176507835305ca1c9c0a382550b4e159c02e869716621bf202ecbcd0f361cac350405389f60dc2012c02f004a014c3a1800103d20af4009860501a9014e012802f0dd61d0c029805d019a113c4a2405d8dd61d1402cc2e30379014e0008605001e0b1c0a3825500a61fd42b787ba80a70004302800f058e051c12a83510fea159c0bf4025805e009402c874300a60174355829d07a6020202ec605089e243c49b86110bde0204296801b0de611945994059805e014c038803f8d562f343874025804a0f6401f4025805e014c0128c5d0ef90096007802f00b2014c02e80250c0a01ac04088cb0d3901ae1ac800f0576051c0b58423061a19841e240538df21bdc34a860512222aec373846500a50166007802f00d6009402c87430c0a093c03e808111961aac48882e30d3102063638af70d2101f61ac810b028e05ac21186610b4e0e9c1e2856f0e5e1ef202cc6f90dee1a5437285890c0a1e541ac805880d7) (ReplayFast.packedGroup 6 0xfec22484fb120224e438781d5048615a41a1402983b2060c2a7401f800a0034215810b0f9614a401c400f8e86051c002800d02160c7c21586d30c3e13ec532400d801a003c00f890511e6002a00ec2c50d59003e006801f120a002c09188ef000a0074006c00d001e18cc005400d801e002c2d8800100161d0c2ee800d09c2048c375801f098a29842fc400f8d6e00a4002800f000100a63a1800b003e0d4c37584c5013a112435b8123028e0cfc5ea848a804b0014216855680470afc4be8680803f1d14006c01f004a18cc00f844f1282000c00682e70045009600f844f12820014006801f004a048c0ba82e7089e244446b8714804b00140048003011a1a6c35a847300472444388401f800a0004006801f0016113c0918911126a218c4778ac7007a0b9c18286fc803f0014006801d811a1adc00cc001000a1d0c2138511058a1f8c370400f8bda18ea006c00d0016113c0918c5b11ba161c245400d801a003c00185b10e45003e00085dd001a002c091833d0466316c3dc820901fe1214221400d80160034375890f11ba16d413f81ef18b50036005844f0246285c19f848b00ae081414b87b8801302e4002ca290d3a002c00c811d11de1adc007800b023a006447a8743001a049446982fd067e08940048349028e117436d8005072a02ec31c4019801e002400c8905003e1d3c00e8be70d8d00760008009120a003c00c801f001a0db412b87690d06002c19482e70039007e00780090032016400085dd001e0034004801906da095c34183290ead0076390870f051229da007c69d00120d24005800d001e16c447987430d6e05bc0a3845d003a18041a98b7f00a5007600584690e89003e0058469001e002200dc0010be6082418840198d060cbc28d84290992194c3ec8a650401005e2998aef0501004e2b385fd016d00360068016801f24143a2400d9452003438d80590016003438d8011001216040b781470026006415b800e80331a74387830911a5004e0048581028e002c34e86310a5a144c3ec839f0cde234a007c39f031a1f62006c009001a002c007838f0d3a0024006800b13ea206a007c7450bca1f641cf82e90771003634e84690017000c39140098d3a0e94001c02900020064001800904d20ad4007800b0112004c09a800d003607a41f9809b0556230c10885150e5a30bc394401b80160364006c0190006002415a808d03f210ac03386cf02ca1d92005c00b0006003400d873908a202643a1401b8016006c0008019001e0db412b800d0012000c13482b503d20ab4176801d010e27ac5fd87d307e50076000800300120ad413481e9055600643168349192605940bc8c2f0fd6084410f83f30c6a124424a83f88037002c0048003056a0e7c18387d8801b00040018019001207a415a826905560d242c0800d00360074617819f0972024c649401d8012000c15a81e900320a3c31682450ade0fcc20986350bfa125c0208394803700042c08019001a00240018269056a07a4156862d051e003c1b68257003e0074148808713d61cb45fd84750c3e0fcc2ce801a803f000c00482b509b210ca00ec0010006002415a826903d20aac00c862d0692324c0b28c2f0fd6091403b800900060d246498019056a0fe41fe84a1076e0f8c2d7400b804a1d0c00e803300161adc5f3869c803b009451e8019800217740018009003207a445d86888033000c58a81568017000c00482b50692003c0b786d309ba09541ab8541073e007400585ad00be00da00bc0690e85005600083930ca9002638080010bd600240148003002a0b0c35b816f020a1ce4176840b002d00260018157002a005c22789410011005600182ef0e8a0054001802d003e1c4a00ac00f002a00643a1802f0d6e003630280030692003c0b782c1028e09542a08023064a0d4402480cf006e00341494023868a008a017c7430d6e000400c86050bba000c007816f028e08e200cc0190053055c0014019962a006400182c30be2182c49a852d0892114439c81f9085610cc0b283fe803300a400c8025002d00660128018805b227c17640258be22964004401d811e000200ccb150e86196c2f88003001e0064358816f05c20b040a382550dfa182c16a852d0e0a14d42d3801d06e100663a18b15003e009434886b314a60c3c53b80190d75009658a865b028e095400182c102de17c4007860b0c1a14b422885350b4e0dc400e8738803f0b8400140198bce1af200bc00100060b0c35b842702de0d240078743028e1444396850d000e0234356826d0ba500261768003800200940078003003204d400b8013013614540048001026a0af41f9809b051e18b40078335037e010c023841300fe014447840178002009400c8135000618b4007836d003e00b42c080170a2a00bc01d803504ae0d2c2128415199e171c2de85c307a20e541468519063500ee00f80170e1e03c41784035826a18b401d82f1008e1cac01a403b80021b1c5ca8768805f000437c86e50d5e06fc0c288b10aba0c6c01d4017804a000c00c801f005e000431682c7007e037c191880f06322e3419082fd093e06940168581026a003c026870f002e10144a382a2809b000416385dd04fe053c4bf81c6807f0004163802d0b0204d4316824106a100be01280030032007c01685810df228b45ac803f005d011e215806c807f))) (q (q (ReplayFast.packedGroup 5 0x3200bc005024a0d6411f866880270024032400d8e72002600280010012004c04685dd001a10ac085805b0f9d004e002808d001a10ac00e400f800208b419d80fb1162061411381ad009e1582004c0010bba002c0048079001e004c11a86eb0f521e7419f81190242289c1048ab90621004e007800900f21bac5ce8005001a1d0c00480790116021400886eb00021774140825f050e053c3a281bd09ce00a4003400f8d6e000400586eb001201e4006800f00221d0c5e885dd0f3a1ea400982310f0a0cfc10480fb12fa0c42009c0050002002403c800d001e00443a186eb05021a1c0378b8d0abe15b40b6400f800a00040048079001e1bac3d488d500261b1c390870f004605b2009c0050002002403c800f0dd60a1c0a782810b6a1604042808b0e5a042c00b892f0c160fb4224852d0c360e9c28a8737002605b42c1856c8027002437588d50e01003e37586b70e8a00140a38009010a022c396807902160a042da860b050e14b40a783a680130004002800d0856042c18f8009034a003c0df801107e2116c29380250a5e14a41fb84c710a6007c1d48515000e0d7427d84cd074e04fc09e852b0afa0884024804b17d20acc1e380c9066d003e0048013001e1d14000800b046a177419d833f01f62f4422489670c1a139c0c2801a801f000c00480130b02069417d800e802700843a28005005a00343a181cf08920024085831f001610ac4b3802f024a24e40a7850507f613ec36f8012805b0014000800d08b211243a1800902160c7c00580c7072a259c092856704662ff443183050dce19043724021800a00343a1871b00120694085831f001610ac3e5852f138a0fdc2638853000e13ec010801f005a1d14017c15101e900b600284bd001a10ac08581970a2e076c4a685970b3212b200fc0030592007a010c00100060014085800d08561f2c2978007098e14a43a1871b0012069400585dd0dda1bc45d78465080e0dcc04b83ab01c212941648117129a23bc0cb4009800a0004006810b063e0024008845b0a4e1d0c29483a90abe00842b686bc80430004002800d08b6042c18f842b07ee13ec00887430a4e0ea41fc84c7099a0fc42978007037e002c0af818b03aa15f44ca81db03c208c4150833a8013002435b400f800a0004006810b063e10ac01287cb0a5e214c28a8517000d00260078005001200042f687370bba19da007c745000a0004004800f0dd624040a785ed005a11244a080210e6d00b6000800504c20034085831f0bba10ac3e5852f07ee131c00384fb031625344e18a6b0379003e35b8005001a1d0c085831f0856051c007814f02be05c437587eb07f2) (ReplayFast.packedGroup 4 0x1cb403c84d500820e9c3a2805b06aa167c01f824311060e54237805c801b007c4828017001a007c010802500d21b1c11a80a506761c3c17e802304d20aac025818300561da2012c2e7003d008600f8021006205ca00bc01f120a00943a1800d003e1a0c1a4803d0d8e00cc0098125002e00bc002870f003a017a019c00d007a1b1c012801f0d060d2401d803305ce017c39080530e1d00ce03c8032807b00a401e400d803e241400f803705ce0094341800d073e0164032881e801b00e40348721003e00dc02a870f05122eb414d833d044a060c0e380270fca001c00681270a9d01a6014897680cf013c56f4025803e0b9c13e82d3004a00c60148822800b00c400240038006041c002406584760012031c00305ed0186206800480bf2e84002405d8a420012006c0f30019016e1a7800480b320140024001800a14440004057932e001202ac4270009014e520800080a310bc002404f81120012026c00511860002004c0090289012e55780048093002403a4045808a0032023c7c700190106004850c807f240c006403d87b6003201dc44d001900e62ee8000804f009c0024037858a001201ac00906c500ce1f0800c805f0db4000402d830a0002014c45100190096001871080470ae4002402180061cca00fc6eb0dea003200ec07907be)) (q (ReplayFast.packedGroup 3 0x1adc02a803700ce000c00f800b001a000411888dd008a0ea435b816f037e0cec17e8043067e045c00e834900aa00dc37080570b9218dc31c855d00c2162c013852d006a0dfa001c00d00021d140148940800300343a18001000600441c7800a800700043a1800d003e0d240058013001e1b1c11688dd024a0014387802304d2013c001872d00c6180c38e80190a750016006800b00261d0c000800f0d8e08b446e81250aca005c0178004802f04941ad83bb00a2169426c81cf0e15003e00b800b001a004c01c88ef0232048400789d30036011a00cc0490b99005e35b80018e86007c1a4805502de051c36980010032) (ReplayFast.packedGroup 2 0xd003e0d240008581000606fc0058045046223741d4833b05fa078c00281a505d2003c0118269009e013400a82ab0012001a007c701001a00040058231000a011446e8003075206fc19d82fd03c600b4029802b0e3100160068001001608c419d82fd003e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2482640 : (runProg 6 (evenMask 217) (s2482640,get4 s2482640 0) p2482640).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h28 h33 h44 h52 h58 h64 h94 h123 h124
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := posOk (f:=f) (i:=33) ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mpr h33)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u33 (R u1 Z7 1) 33)
  have u9 := (R u33 (R u1 Z16 1) 33)
  have u17 := (R u33 (R u1 Z17 1) 33)
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u30 := (R u94 Z1500 94)
  have u97 := (R u33 Z1659 33)
  have u37 := Z1871
  have u101 := Z1872
  have u38 := (R u37 (R u33 Z1874 33) 37)
  have u45 := (R u37 (R u33 Z1882 33) 37)
  have u53 := (R u37 (R u33 Z1883 33) 37)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R u33 Z3911 33)
  have u67 := (R u33 Z3913 33)
  have u39 := (R u33 Z4081 33)
  have u103 := (R u33 Z4082 33)
  have u60 := (R (R u33 Z4097 33) u124 124)
  have u34 := (R u37 (R u33 (R u1 Z1666 1) 33) 37)
  have u35 := (R u37 (R u33 (R u1 Z1672 1) 33) 37)
  have u41 := (R u37 (R u33 (R u1 Z1677 1) 33) 37)
  have u49 := (R u37 (R u33 (R u1 Z1678 1) 33) 37)
  have u188 := (R (R u60 (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) 60) u64 64)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2482640 := ⟨⟨⟨⟨⟨(R u65 Z21 65),(R u7 Z1132 7),Z2170,(R u121 Z3143 121)⟩,⟨(R u14 Z459 14),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z2434 u103 103),Z3754⟩,⟨(R u71 Z733 71),Z1556,Z2677,(R u33 Z4036 33)⟩,⟨Z916,Z1861,Z2859,Z4167⟩⟩,⟨⟨(R (R Z162 u2 2) u3 3),(R u71 Z1175 71),Z2253,(R u94 Z3204 94)⟩,⟨Z522,(R (R Z1366 u28 28) u155 155),Z2479,Z3951⟩,⟨(R u14 Z772 14),Z1588,(R u101 Z2738 101),Z4063⟩,⟨(R Z968 u67 67),(R u101 Z1938 101),Z2902,(R Z968 u67 67)⟩⟩,⟨⟨(R (R Z295 u69 69) u78 78),Z1213,(R u101 Z2317 101),(R Z3259 u123 123)⟩,⟨Z573,Z1431,(R (R (R (R Z2563 u49 49) u52 52) u58 58) u178 178),Z3993⟩,⟨(R u65 Z845 65),(R u94 Z1633 94),Z2786,(R u33 Z4093 33)⟩,⟨Z1012,Z2057,(R u121 Z2939 121),Z1012⟩⟩,⟨⟨(R u71 Z368 71),(R u57 Z1239 57),(R Z2377 u78 78),(R Z3316 u124 124)⟩,⟨Z596,(R u94 Z1527 94),Z2594,Z4015⟩,⟨Z895,Z1758,(R (R Z2830 u39 39) u53 53),Z4140⟩,⟨Z1067,(R (R (R (R Z2142 u34 34) u41 41) u58 58) u170 170),(R u60 (R u57 Z3003 57) 60),Z1067⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u7 Z1146 7),(R (R (R Z2195 u35 35) u44 44) u171 171),Z3158⟩,⟨Z480,(R u94 Z1315 94),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3824⟩,⟨(R u71 Z742 71),Z1560,Z2685,Z4043⟩,⟨(R (R Z940 u3 3) u17 17),Z1868,(R (R (R Z2880 u52 52) u64 64) u184 184),(R (R Z940 u3 3) u17 17)⟩⟩,⟨⟨Z182,Z1187,Z2260,(R (R Z3232 u64 64) u191 191)⟩,⟨Z529,Z1384,Z2485,Z3956⟩,⟨Z778,Z1594,(R u101 Z2746 101),Z4071⟩,⟨Z973,Z1957,Z2908,Z973⟩⟩,⟨⟨(R u71 Z321 71),Z1220,Z2329,Z3292⟩,⟨Z578,(R Z1442 u124 124),Z2573,Z3998⟩,⟨(R u65 Z854 65),Z1641,Z2792,Z4105⟩,⟨Z1018,(R Z2061 u103 103),(R u121 Z2943 121),Z1018⟩⟩,⟨⟨(R u65 Z415 65),(R u121 Z1265 121),(R (R Z2408 u39 39) u45 45),Z3385⟩,⟨(R (R Z646 u69 69) u78 78),(R u94 Z1533 94),(R (R (R Z2619 u35 35) u52 52) u179 179),Z4019⟩,⟨Z902,Z1799,Z2836,Z4145⟩,⟨(R Z1075 u69 69),Z2148,(R u57 Z3013 57),(R Z1075 u69 69)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u71 Z1161 71),Z2211,(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R Z487 u78 78),(R u94 Z1331 94),Z2465,Z3940⟩,⟨(R u71 Z749 71),Z1579,(R Z2694 u124 124),Z4050⟩,⟨Z948,(R u101 Z1892 101),Z2886,Z948⟩⟩,⟨⟨Z186,Z1197,(R Z2270 u124 124),(R (R Z3236 u64 64) u191 191)⟩,⟨(R Z540 u67 67),(R Z1392 u123 123),(R u121 Z2519 121),Z3982⟩,⟨Z801,Z1600,Z2766,Z4075⟩,⟨Z997,(R (R Z2035 u38 38) u39 39),(R u57 Z2919 57),Z997⟩⟩,⟨⟨(R u7 Z340 7),Z1224,(R u14 Z2348 14),Z3299⟩,⟨Z584,(R (R Z1468 u30 30) u157 157),Z2583,Z4002⟩,⟨Z875,Z1657,Z2796,Z4113⟩,⟨Z1022,(R u121 Z2102 121),(R u121 Z2978 121),Z1022⟩⟩,⟨⟨(R u65 Z427 65),(R u121 Z1274 121),Z2414,Z3489⟩,⟨(R u14 Z653 14),(R u94 Z1541 94),Z2639,Z4026⟩,⟨Z906,Z1818,Z2843,Z4149⟩,⟨(R u94 Z1107 94),Z2158,(R u57 Z3106 57),(R u94 Z1107 94)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u71 Z1169 71),(R Z2220 u123 123),(R u94 Z3199 94)⟩,⟨Z503,(R (R Z1362 u28 28) u155 155),Z2472,Z3944⟩,⟨(R u14 Z761 14),Z1583,(R u101 Z2729 101),Z4057⟩,⟨Z958,(R u101 Z1933 101),Z2891,Z958⟩⟩,⟨⟨(R Z190 u67 67),Z1205,(R u101 Z2307 101),Z3247⟩,⟨Z546,Z1423,(R u121 Z2532 121),Z3987⟩,⟨(R Z805 u78 78),Z1606,Z2780,(R u33 Z4085 33)⟩,⟨Z1003,Z2053,(R u121 Z2931 121),Z1003⟩⟩,⟨⟨(R u71 Z361 71),Z1228,Z2366,Z3306⟩,⟨Z591,(R u94 Z1474 94),Z2590,Z4010⟩,⟨(R (R Z887 u2 2) u17 17),Z1753,Z2802,Z4135⟩,⟨Z1054,Z2117,(R u121 Z2982 121),Z1054⟩⟩,⟨⟨Z440,(R u121 Z1280 121),Z2424,Z3545⟩,⟨(R u7 Z707 7),(R u94 (R Z1551 u78 78) 94),(R Z2645 u123 123),Z4032⟩,⟨Z910,(R (R (R (R Z1844 u34 34) u44 44) u52 52) u164 164),(R Z2855 u103 103),Z4157⟩,⟨(R u94 Z1119 94),Z2166,(R u121 Z3136 121),(R u94 Z1119 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u7 Z1135 7),(R (R (R (R Z2191 u35 35) u41 41) u44 44) u171 171),(R u121 Z3144 121)⟩,⟨Z469,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2435,Z3756⟩,⟨(R u71 Z736 71),Z1557,Z2679,Z4038⟩,⟨Z917,Z1865,Z2862,Z917⟩⟩,⟨⟨Z178,Z1177,Z2254,Z3205⟩,⟨Z523,(R Z1367 u155 155),Z2482,Z3952⟩,⟨(R u14 Z774 14),Z1589,(R u101 Z2740 101),(R u33 Z4065 33)⟩,⟨(R Z969 u67 67),(R u101 Z1939 101),Z2904,(R Z969 u67 67)⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z1215,(R u101 Z2320 101),(R Z3260 u123 123)⟩,⟨Z574,Z1432,(R (R (R (R (R Z2565 u34 34) u49 49) u52 52) u58 58) u178 178),Z3994⟩,⟨(R u65 Z849 65),(R u94 Z1634 94),Z2788,(R u33 Z4095 33)⟩,⟨Z1014,(R Z2058 u103 103),(R u121 Z2940 121),Z1014⟩⟩,⟨⟨(R u71 Z369 71),(R u57 Z1242 57),(R Z2380 u78 78),Z3357⟩,⟨Z597,(R u94 Z1528 94),(R (R (R (R Z2615 u35 35) u49 49) u52 52) u179 179),Z4016⟩,⟨Z897,(R Z1760 u97 97),(R (R Z2832 u39 39) u53 53),Z4141⟩,⟨(R Z1070 u69 69),(R (R (R (R Z2143 u34 34) u44 44) u58 58) u170 170),(R u57 Z3010 57),(R Z1070 u69 69)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u7 Z1148 7),Z2201,(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z481,Z1322,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3854⟩,⟨(R u71 Z745 71),Z1562,Z2686,Z4044⟩,⟨Z944,Z1869,(R (R (R Z2881 u52 52) u64 64) u184 184),Z944⟩⟩,⟨⟨Z183,Z1191,Z2262,(R (R Z3233 u64 64) u191 191)⟩,⟨Z531,(R Z1389 u123 123),Z2486,Z3958⟩,⟨Z790,Z1595,Z2748,Z4072⟩,⟨(R (R (R Z992 u28 28) u52 52) u148 148),Z2011,Z2909,(R (R (R Z992 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u71 Z330 71),Z1221,Z2341,Z3293⟩,⟨Z579,(R Z1443 u124 124),Z2578,Z3999⟩,⟨(R u65 Z856 65),(R u94 Z1643 94),Z2793,Z4106⟩,⟨Z1019,(R u121 Z2093 121),(R u121 Z2944 121),Z1019⟩⟩,⟨⟨(R u65 Z418 65),(R u121 Z1268 121),Z2409,Z3386⟩,⟨(R (R Z647 u69 69) u78 78),(R u94 Z1535 94),Z2626,(R u33 Z4020 33)⟩,⟨Z903,(R (R (R Z1813 u67 67) u97 97) u103 103),Z2837,Z4146⟩,⟨Z1076,Z2150,(R u57 Z3014 57),Z1076⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u71 Z1163 71),Z2214,(R u94 Z3188 94)⟩,⟨(R Z488 u78 78),Z1338,Z2466,Z3941⟩,⟨(R u71 Z751 71),Z1580,(R Z2697 u124 124),(R u33 Z4051 33)⟩,⟨Z950,(R u101 Z1901 101),Z2887,Z950⟩⟩,⟨⟨Z187,Z1199,(R Z2273 u124 124),Z3240⟩,⟨(R Z541 u67 67),(R Z1393 u123 123),(R u121 Z2523 121),Z3983⟩,⟨Z802,Z1603,Z2768,Z4077⟩,⟨Z999,Z2048,(R u57 Z2922 57),Z999⟩⟩,⟨⟨(R u7 Z341 7),Z1225,Z2356,Z3300⟩,⟨Z586,(R (R Z1469 u30 30) u157 157),Z2586,(R u33 Z4003 33)⟩,⟨Z877,Z1749,Z2797,Z4132⟩,⟨Z1023,(R u121 Z2106 121),(R u121 Z2979 121),Z1023⟩⟩,⟨⟨(R u65 Z430 65),(R u121 Z1276 121),Z2415,Z3495⟩,⟨(R u14 Z656 14),(R u94 Z1544 94),(R Z2641 u123 123),Z4028⟩,⟨Z907,(R (R (R (R (R Z1839 u34 34) u35 35) u44 44) u52 52) u164 164),Z2847,Z4153⟩,⟨(R u94 Z1110 94),Z2161,(R u57 Z3112 57),(R u94 Z1110 94)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u71 Z1171 71),(R Z2221 u123 123),(R u94 Z3200 94)⟩,⟨Z512,(R (R Z1363 u28 28) u155 155),Z2475,Z3945⟩,⟨Z768,Z1584,(R u101 Z2732 101),Z4058⟩,⟨Z961,(R u101 Z1934 101),Z2897,Z961⟩⟩,⟨⟨(R Z191 u67 67),Z1209,(R u101 Z2310 101),Z3253⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z1425,(R Z2537 u97 97),Z3990⟩,⟨(R Z808 u78 78),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z2781,(R u33 Z4087 33)⟩,⟨Z1004,Z2054,(R u121 Z2932 121),Z1004⟩⟩,⟨⟨(R u71 Z365 71),Z1229,Z2367,Z3310⟩,⟨Z593,(R u94 Z1475 94),Z2591,Z4011⟩,⟨Z891,Z1754,Z2803,Z4136⟩,⟨Z1056,(R (R (R (R (R Z2138 u34 34) u41 41) u44 44) u58 58) u170 170),(R u60 (R u57 Z3000 57) 60),Z1056⟩⟩,⟨⟨(R u14 Z452 14),Z1282,Z2427,Z3555⟩,⟨(R u7 Z713 7),(R u94 (R Z1552 u78 78) 94),(R Z2646 u123 123),Z4033⟩,⟨Z911,Z1845,(R Z2856 u103 103),Z4161⟩,⟨(R u94 Z1120 94),Z2167,(R u121 Z3137 121),(R u94 Z1120 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u7 Z1137 7),(R (R (R Z2193 u41 41) u44 44) u171 171),(R u121 Z3149 121)⟩,⟨Z470,(R (R (R Z1313 u30 30) u58 58) u154 154),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3811⟩,⟨(R u71 Z739 71),Z1558,Z2680,Z4041⟩,⟨Z926,Z1866,Z2863,Z926⟩⟩,⟨⟨Z179,Z1182,Z2256,Z3211⟩,⟨Z525,Z1378,Z2483,Z3953⟩,⟨Z775,Z1590,(R u101 Z2742 101),Z4067⟩,⟨Z970,(R u101 Z1940 101),Z2906,Z970⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1217,(R u101 Z2322 101),(R Z3262 u123 123)⟩,⟨Z576,Z1434,(R (R (R (R Z2567 u34 34) u52 52) u58 58) u178 178),Z3995⟩,⟨(R u65 Z851 65),(R u94 Z1635 94),Z2790,(R u33 Z4099 33)⟩,⟨Z1016,(R Z2059 u103 103),(R u121 Z2941 121),Z1016⟩⟩,⟨⟨(R u71 Z370 71),(R u57 Z1248 57),Z2382,Z3382⟩,⟨Z598,(R u94 Z1530 94),(R (R (R Z2616 u49 49) u52 52) u179 179),Z4017⟩,⟨Z899,(R Z1761 u97 97),Z2833,Z4142⟩,⟨(R Z1072 u69 69),Z2144,(R u57 Z3011 57),(R Z1072 u69 69)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u7 Z1149 7),Z2203,(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z482,(R u94 Z1325 94),Z2462,Z3866⟩,⟨(R u71 Z746 71),Z1563,Z2689,Z4046⟩,⟨Z945,Z1870,(R (R (R Z2884 u52 52) u64 64) u184 184),Z945⟩⟩,⟨⟨Z184,Z1193,Z2264,(R (R Z3234 u64 64) u191 191)⟩,⟨Z535,(R Z1390 u123 123),Z2487,Z3980⟩,⟨Z791,Z1597,Z2753,Z4073⟩,⟨(R (R (R Z995 u28 28) u52 52) u148 148),Z2028,Z2910,(R (R (R Z995 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1222,(R u14 Z2342 14),Z3294⟩,⟨Z581,(R Z1446 u124 124),Z2579,Z4000⟩,⟨Z859,(R u94 Z1644 94),Z2794,Z4107⟩,⟨Z1020,(R u121 Z2096 121),(R (R u121 Z2945 121) u123 123),Z1020⟩⟩,⟨⟨(R u65 Z421 65),(R u121 Z1270 121),Z2411,Z3388⟩,⟨(R (R Z649 u69 69) u78 78),(R u94 Z1537 94),Z2627,Z4022⟩,⟨Z904,(R (R (R Z1814 u67 67) u97 97) u103 103),Z2839,Z4147⟩,⟨Z1088,Z2152,(R u57 Z3015 57),Z1088⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u71 Z1165 71),(R Z2217 u123 123),Z3192⟩,⟨(R Z491 u78 78),Z1341,Z2468,Z3942⟩,⟨Z754,Z1581,(R Z2698 u124 124),Z4053⟩,⟨Z952,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2888,Z952⟩⟩,⟨⟨(R Z188 u67 67),Z1200,(R Z2274 u124 124),Z3245⟩,⟨(R Z544 u67 67),Z1421,(R u121 Z2525 121),Z3984⟩,⟨Z803,Z1604,Z2771,Z4078⟩,⟨Z1000,Z2051,(R u57 Z2925 57),Z1000⟩⟩,⟨⟨(R u7 Z342 7),Z1226,Z2358,Z3304⟩,⟨Z587,(R (R Z1470 u30 30) u157 157),Z2588,Z4008⟩,⟨Z879,Z1750,Z2798,Z4133⟩,⟨Z1050,(R u121 Z2109 121),(R u121 Z2980 121),Z1050⟩⟩,⟨⟨(R u65 Z431 65),(R u121 Z1277 121),Z2418,Z3501⟩,⟨(R u14 Z665 14),(R u94 (R Z1547 u78 78) 94),(R Z2642 u123 123),Z4029⟩,⟨Z908,(R (R (R (R (R Z1842 u34 34) u35 35) u44 44) u52 52) u164 164),Z2850,Z4154⟩,⟨(R u94 Z1113 94),Z2164,(R u57 Z3118 57),(R u94 Z1113 94)⟩⟩⟩,⟨⟨⟨Z141,(R u71 Z1172 71),Z2250,(R u94 Z3202 94)⟩,⟨(R (R Z519 u3 3) u9 9),(R (R Z1364 u28 28) u155 155),Z2477,(R u33 Z3946 33)⟩,⟨(R u14 Z770 14),Z1585,(R u101 Z2734 101),Z4059⟩,⟨(R Z964 u67 67),(R u101 Z1936 101),Z2898,(R Z964 u67 67)⟩⟩,⟨⟨Z289,Z1210,(R u101 Z2313 101),Z3257⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1426,Z2541,Z3991⟩,⟨(R u65 Z840 65),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z2783,(R u33 Z4089 33)⟩,⟨Z1009,Z2055,(R u121 Z2933 121),Z1009⟩⟩,⟨⟨(R u71 Z366 71),Z1231,Z2369,(R Z3311 u124 124)⟩,⟨Z594,(R u94 Z1476 94),Z2592,Z4012⟩,⟨Z892,Z1755,Z2806,Z4138⟩,⟨Z1058,(R (R (R (R Z2140 u41 41) u44 44) u58 58) u170 170),(R u60 (R u57 Z3001 57) 60),Z1058⟩⟩,⟨⟨(R u14 Z453 14),Z1288,(R Z2430 u103 103),Z3610⟩,⟨(R u7 Z722 7),Z1553,Z2674,Z4034⟩,⟨Z912,Z1855,(R Z2857 u103 103),Z4163⟩,⟨(R u94 Z1122 94),Z2168,(R u121 Z3138 121),(R u94 Z1122 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R u7 Z1139 7),(R (R (R (R Z2194 u35 35) u41 41) u44 44) u171 171),(R u121 Z3150 121)⟩,⟨Z476,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3823⟩,⟨(R u71 Z740 71),Z1559,Z2683,Z4042⟩,⟨(R (R Z938 u3 3) u17 17),Z1867,Z2875,(R (R Z938 u3 3) u17 17)⟩⟩,⟨⟨Z181,Z1184,Z2258,Z3231⟩,⟨Z526,Z1381,Z2484,Z3954⟩,⟨Z777,Z1592,(R u101 Z2745 101),Z4070⟩,⟨Z971,(R u101 Z1941 101),Z2907,Z971⟩⟩,⟨⟨(R u71 Z320 71),Z1219,Z2325,(R Z3263 u123 123)⟩,⟨Z577,Z1437,Z2568,Z3997⟩,⟨(R u65 Z853 65),(R u94 Z1636 94),Z2791,(R u33 Z4101 33)⟩,⟨Z1017,(R Z2060 u103 103),(R u121 Z2942 121),Z1017⟩⟩,⟨⟨Z386,(R (R Z1256 u9 9) u17 17),Z2388,Z3384⟩,⟨Z638,(R u94 Z1531 94),(R (R (R (R Z2618 u35 35) u49 49) u52 52) u179 179),Z4018⟩,⟨Z901,(R Z1763 u97 97),Z2834,Z4143⟩,⟨(R Z1073 u69 69),Z2145,(R u57 Z3012 57),(R Z1073 u69 69)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u71 Z1158 71),Z2207,(R (R (R Z3183 u30 30) u58 58) u190 190)⟩,⟨Z486,(R u94 Z1326 94),Z2463,Z3868⟩,⟨(R u71 Z748 71),Z1566,Z2692,Z4048⟩,⟨Z947,(R u101 Z1891 101),(R (R (R Z2885 u52 52) u64 64) u184 184),Z947⟩⟩,⟨⟨Z185,Z1195,Z2267,(R (R Z3235 u64 64) u191 191)⟩,⟨Z538,(R Z1391 u123 123),(R u121 Z2516 121),Z3981⟩,⟨Z794,Z1598,Z2764,Z4074⟩,⟨(R (R (R Z996 u28 28) u52 52) u148 148),Z2029,Z2911,(R (R (R Z996 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u7 Z339 7),Z1223,(R u14 Z2345 14),Z3298⟩,⟨Z583,Z1447,Z2580,Z4001⟩,⟨Z864,(R u94 Z1647 94),Z2795,Z4112⟩,⟨Z1021,(R u121 Z2100 121),(R u121 Z2977 121),Z1021⟩⟩,⟨⟨(R u65 Z424 65),(R u121 Z1271 121),Z2412,Z3427⟩,⟨(R (R Z650 u69 69) u78 78),(R u94 Z1539 94),Z2630,Z4025⟩,⟨Z905,(R (R (R Z1817 u67 67) u97 97) u103 103),Z2841,Z4148⟩,⟨Z1089,Z2154,Z3105,Z1089⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u71 Z1167 71),(R Z2219 u123 123),Z3198⟩,⟨Z493,Z1358,Z2470,Z3943⟩,⟨Z758,Z1582,(R Z2699 u124 124),Z4056⟩,⟨Z954,(R u101 Z1932 101),Z2890,Z954⟩⟩,⟨⟨(R Z189 u67 67),Z1202,(R u101 Z2304 101),Z3246⟩,⟨(R Z545 u67 67),Z1422,(R u121 Z2529 121),(R u33 Z3985 33)⟩,⟨Z804,Z1605,(R (R Z2776 u38 38) u53 53),(R u33 Z4079 33)⟩,⟨Z1002,Z2052,(R (R (R u57 (R (R Z2929 u41 41) u49 49) 57) u58 58) u185 185),Z1002⟩⟩,⟨⟨(R u7 Z344 7),Z1227,Z2361,Z3305⟩,⟨Z588,(R (R Z1471 u30 30) u157 157),Z2589,Z4009⟩,⟨Z882,Z1752,Z2799,Z4134⟩,⟨Z1053,(R Z2112 u97 97),(R u121 Z2981 121),Z1053⟩⟩,⟨⟨Z436,(R u121 Z1279 121),Z2420,Z3505⟩,⟨(R (R (R u14 Z678 14) u30 30) u142 142),(R u94 (R Z1550 u78 78) 94),(R Z2644 u123 123),Z4030⟩,⟨Z909,(R (R (R (R Z1843 u35 35) u44 44) u52 52) u164 164),(R Z2853 u103 103),Z4156⟩,⟨(R u94 Z1116 94),Z2165,(R u121 Z3132 121),(R u94 Z1116 94)⟩⟩⟩,⟨⟨⟨Z161,(R u71 Z1174 71),Z2251,(R u94 Z3203 94)⟩,⟨Z520,(R (R Z1365 u28 28) u155 155),Z2478,Z3948⟩,⟨(R u14 Z771 14),Z1586,(R u101 Z2736 101),Z4061⟩,⟨(R Z966 u67 67),(R u101 Z1937 101),Z2900,(R Z966 u67 67)⟩⟩,⟨⟨(R (R Z294 u69 69) u78 78),Z1212,(R u101 Z2316 101),(R Z3258 u123 123)⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z1428,(R (R (R (R (R Z2562 u34 34) u49 49) u52 52) u58 58) u178 178),Z3992⟩,⟨(R u65 Z843 65),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2784,(R u33 Z4091 33)⟩,⟨Z1011,Z2056,(R u121 Z2934 121),Z1011⟩⟩,⟨⟨(R u71 Z367 71),Z1235,Z2372,(R Z3315 u124 124)⟩,⟨Z595,Z1499,Z2593,Z4013⟩,⟨Z894,Z1756,Z2811,Z4139⟩,⟨Z1062,(R (R (R (R (R Z2141 u34 34) u41 41) u44 44) u58 58) u170 170),(R u60 (R u57 Z3002 57) 60),Z1062⟩⟩,⟨⟨Z456,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z2432 u103 103),Z3694⟩,⟨(R u7 Z725 7),Z1554,Z2676,Z4035⟩,⟨Z915,Z1856,(R Z2858 u103 103),Z4164⟩,⟨Z1125,Z2169,(R u121 Z3142 121),Z1125⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2482640 ok2482640)
