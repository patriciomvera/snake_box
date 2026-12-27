import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s2478469 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3375457) (lf 286739) (lf 286739)) (lf 22542605918217) (lf 1958095) (lf 132507057873125)) (node (node (lf 1433759) (lf 12080701492) (lf 1433759) (lf 1433759)) (lf 7583703081) (lf 15101239497) (lf 1859795)) (node (node (lf 100615985504407) (lf 109963242962996) (lf 100615985504407) (lf 100615985504407)) (lf 8120508441) (lf 1585320401457348688) (lf 7449862207)) (node (node (lf 270361) (lf 126457259802696) (lf 270361) (lf 270361)) (lf 1630279) (lf 57731273269289) (lf 3375401))) (node (node (node (lf 10000343173) (lf 3457383) (lf 10000343173) (lf 10000343173)) (lf 1044931881915941000) (lf 132506252353681) (lf 7449960551)) (node (node (lf 14027071633) (lf 15033491552) (lf 14027071633) (lf 14027071633)) (lf 12148170915) (lf 6107586587) (lf 8121147479)) (node (node (lf 2214797321) (lf 13893025846) (lf 2214797321) (lf 2214797321)) (lf 16912982202) (lf 8634112179769926238370) (lf 3227907)) (node (node (lf 2886000675) (lf 16643981391) (lf 2886000675) (lf 2886000675)) (lf 44535120437257) (lf 136905372803303) (lf 3277113))) (node (node (node (lf 1122313) (lf 3391859) (lf 1122313) (lf 1122313)) (lf 7315267597) (lf 46734814781461) (lf 13577312605488242360368)) (node (node (lf 14161207443) (lf 13087473688) (lf 14161207443) (lf 14161207443)) (lf 103366241173652) (lf 68725987057749) (lf 1007675)) (node (node (lf 102815008776339) (lf 123157785346106) (lf 102815008776339) (lf 102815008776339)) (lf 516145) (lf 1062977070778040516) (lf 3162383)) (node (node (lf 55528894275619) (lf 138552827412566) (lf 55528894275619) (lf 55528894275619)) (lf 1679555) (lf 8855486620552901755048) (lf 3227975))) (node (node (node (lf 1155085) (lf 3441021) (lf 1155085) (lf 1155085)) (lf 11879702695) (lf 12618104419007622332438) (lf 958547)) (node (node (lf 117108257235077) (lf 13087604776) (lf 117108257235077) (lf 117108257235077)) (lf 104465886920854) (lf 53332690034775) (lf 141304224768221)) (node (node (lf 4228128799) (lf 15301640259) (lf 4228128799) (lf 4228128799)) (lf 46734143692805) (lf 127008828350631) (lf 3424537)) (node (lf 1026913085091496068) (lf 5167947789) (lf 1941613) (lf 3342673)))) (node (node (node (node (lf 1335429) (lf 3490145) (lf 1335429) (lf 1335429)) (lf 97318121824421) (lf 44535388905489) (lf 132507057823949)) (node (node (lf 1187857) (lf 12483354682) (lf 1187857) (lf 1187857)) (lf 132503030800529) (lf 14295834777) (lf 8389599349)) (node (node (lf 118209782145171) (lf 117659824472116) (lf 118209782145171) (lf 118209782145171)) (lf 11585104751532957909034) (lf 9445746397716005126304) (lf 1720442135247568958)) (node (node (lf 794657) (lf 14227767375) (lf 794657) (lf 794657)) (lf 98531217821735768159698950) (lf 66527500738633) (lf 3440941))) (node (node (node (lf 13221666949) (lf 3359083) (lf 13221666949) (lf 13221666949)) (lf 7181000739) (lf 6107603027) (lf 132507192090855)) (node (node (lf 1543675923) (lf 15436144742) (lf 1543675923) (lf 1543675923)) (lf 12282388627) (lf 14967070875) (lf 7986798679)) (node (node (lf 10268893321) (lf 125356540198966) (lf 10268893321) (lf 10268893321)) (lf 4228341791) (lf 107598678076773038304280644) (lf 3416479)) (node (node (lf 11476967587) (lf 117661971955796) (lf 11476967587) (lf 11476967587)) (lf 12101532530700077023240) (lf 128108608430249) (lf 3440955))) (node (node (node (lf 40134926016521) (lf 3375481) (lf 40134926016521) (lf 40134926016521)) (lf 1351139265060618252) (lf 12544308434414017740820) (lf 141303419363505)) (node (node (lf 5704425491) (lf 116558433779736) (lf 5704425491) (lf 5704425491)) (lf 1499191) (lf 8389402717) (lf 16980598971)) (node (node (lf 119859250970779) (lf 136351925076026) (lf 119859250970779) (lf 119859250970779)) (lf 565315) (lf 1062977070777794724) (lf 3293455)) (node (node (lf 55528088969221) (lf 136354475212896) (lf 55528088969221) (lf 55528088969221)) (lf 1925327) (lf 7315742763) (lf 3408201))) (node (node (node (lf 630797) (lf 3359103) (lf 630797) (lf 630797)) (lf 12819226795) (lf 14430036119) (lf 974931)) (node (node (lf 954846693886673028) (lf 116559507521576) (lf 954846693886673028) (lf 954846693886673028)) (lf 450585) (lf 53332690001951) (lf 139105067049149)) (node (node (lf 6375596055) (lf 16107044931) (lf 6375596055) (lf 6375596055)) (lf 97926681079912863791333380) (lf 1071984270166769830) (lf 3391773)) (node (lf 88858040197222780681601030) (lf 14832771277) (lf 68726792478821) (lf 3473749)))) (node (node (node (node (lf 1335443) (lf 3391845) (lf 1335443) (lf 1335443)) (lf 128104447402121) (lf 62127843385361) (lf 1135039063399416012)) (node (node (lf 5435957257) (lf 13422878792) (lf 5435957257) (lf 5435957257)) (lf 3959857203) (lf 16711950489) (lf 8389566565)) (node (node (lf 7896026205551422750854) (lf 131953475846196) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 138001528627387) (lf 6778806307) (lf 141304224686305)) (node (node (lf 123705863954585) (lf 15033172047) (lf 123705863954585) (lf 123705863954585)) (lf 8486466157489704943750) (lf 66528037642281) (lf 3375413))) (node (node (node (lf 73735) (lf 3309935) (lf 73735) (lf 73735)) (lf 128654538793122) (lf 14430150867) (lf 1076488969238724782)) (node (node (lf 1812127763) (lf 16644104312) (lf 1812127763) (lf 1812127763)) (lf 3557187621) (lf 1810525) (lf 17181909224)) (node (node (lf 720660063086346376) (lf 138550679928886) (lf 720660063086346376) (lf 720660063086346376)) (lf 516127) (lf 107598678076771388835266596) (lf 3522821)) (node (node (lf 15235080355) (lf 131955623329876) (lf 15235080355) (lf 15235080355)) (lf 13490495625) (lf 136904835899593) (lf 3375425))) (node (node (node (lf 92918464454789) (lf 3473785) (lf 92918464454789) (lf 92918464454789)) (lf 3288719399) (lf 14295916693) (lf 9445818464107210014896)) (node (node (lf 5704425477) (lf 126454038577176) (lf 5704425477) (lf 5704425477)) (lf 93696104730988573316399126) (lf 8389369933) (lf 2072701)) (node (node (lf 6241394709) (lf 1597519) (lf 6241394709) (lf 6241394709)) (lf 1614019) (lf 108203214782563847118798918) (lf 3227925)) (node (node (lf 55528894275589) (lf 136354743648356) (lf 55528894275589) (lf 55528894275589)) (lf 1053962173398220994) (lf 109412288176133265261609002) (lf 3162443))) (node (node (node (lf 647215) (lf 3473791) (lf 647215) (lf 647215)) (lf 1450033) (lf 16711868629) (lf 1007667)) (node (node (lf 47832447000599) (lf 126455112319016) (lf 47832447000599) (lf 47832447000599)) (lf 434217) (lf 105784551419033653416149022) (lf 1153060609606910172)) (node (node (lf 10671579287) (lf 16912449603) (lf 10671579287) (lf 10671579287)) (lf 125908377247941) (lf 66527500755045) (lf 3522847)) (node (lf 127005338443943) (lf 15906611405) (lf 62129722662989) (lf 3408215)))) (node (node (node (node (lf 1089541) (lf 3539301) (lf 1089541) (lf 1089541)) (lf 792726454291169416) (lf 132505178579145) (lf 7584211051)) (node (node (lf 10805715085) (lf 14228185172) (lf 10805715085) (lf 10805715085)) (lf 3959840803) (lf 1117015867253129368) (lf 7852564533)) (node (node (lf 2214797335) (lf 12214362166) (lf 2214797335) (lf 2214797335)) (lf 9224218816401005428890) (lf 15772459235) (lf 141304157569248)) (node (node (lf 123156108083344) (lf 15435874383) (lf 123156108083344) (lf 123156108083344)) (lf 40136939708425) (lf 132506789404901) (lf 3424567))) (node (node (node (lf 1122439) (lf 3457393) (lf 1122439) (lf 1122439)) (lf 7315267627) (lf 14430134419) (lf 62129856913489)) (node (node (lf 12013707411) (lf 98966247473176) (lf 12013707411) (lf 12013707411)) (lf 103915996995749) (lf 68725718605909) (lf 8389615707)) (node (node (lf 3959644179) (lf 12482895930) (lf 3959644179) (lf 3959644179)) (lf 105015911309487) (lf 125909316706469) (lf 3211529)) (node (node (lf 1351717) (lf 125358687682646) (lf 1351717) (lf 1351717)) (lf 876623) (lf 136905372803241) (lf 3506497))) (node (node (node (lf 110512261177481) (lf 3219847) (lf 110512261177481) (lf 110512261177481)) (lf 7449468967) (lf 990909030104334484) (lf 9445818463007429755056)) (node (node (lf 99516071190675) (lf 98967321215016) (lf 99516071190675) (lf 99516071190675)) (lf 855784546461073558) (lf 139103322218701) (lf 1711436586065690716)) (node (node (lf 1279072873855795212) (lf 14362001475) (lf 1279072873855795212) (lf 1279072873855795212)) (lf 1613893) (lf 108203214782563297027211302) (lf 3227927)) (node (node (lf 99517145063557) (lf 138553901154406) (lf 99517145063557) (lf 99517145063557)) (lf 7315529805) (lf 16040943843) (lf 3342667))) (node (node (node (lf 1433745) (lf 10201653272) (lf 1433745) (lf 1433745)) (lf 7583703081) (lf 15101255833) (lf 111830139851395718072385586)) (node (node (lf 84023517546408279781031942) (lf 100067638165556) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 8120606745) (lf 1843297) (lf 1153060608667254972)) (node (node (lf 14966841503) (lf 116561655005256) (lf 14966841503) (lf 14966841503)) (lf 8412670172896167502018) (lf 62129454243913) (lf 3227943)) (node (lf 6715398561535624495238) (lf 909391) (lf 7584194637) (lf 3539287))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3408225) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 2751782921) (lf 1712209) (lf 139104396091627)) (node (node (lf 1695903) (lf 12214255623) (lf 1695903) (lf 1695903)) (lf 62125695639569) (lf 16711950549) (lf 1859763)) (node (node (lf 118208171548823) (lf 12080242740) (lf 118208171548823) (lf 118208171548823)) (lf 11511308763640348606488) (lf 1585320401457348640) (lf 1720442135784570974)) (node (node (lf 6509830169) (lf 131954818023496) (lf 6509830169) (lf 6509830169)) (lf 56630687899719) (lf 66528037642341) (lf 3522857))) (node (node (node (lf 11074084997) (lf 3506535) (lf 11074084997) (lf 11074084997)) (lf 1400875) (lf 8265082710607389065360) (lf 7449960495)) (node (node (lf 14027202705) (lf 15301640199) (lf 14027202705) (lf 14027202705)) (lf 12148170899) (lf 104576584825608357357961242) (lf 974951)) (node (node (lf 10330320810210796666888) (lf 116560447045686) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 16912982196) (lf 1876069) (lf 3252619)) (node (node (lf 3422904355) (lf 16644694136) (lf 3422904355) (lf 3422904355)) (lf 12101532530700077023300) (lf 132506789404841) (lf 3309881))) (node (node (node (lf 40133852209157) (lf 3473779) (lf 40133852209157) (lf 40133852209157)) (lf 7315169293) (lf 12544308438262509879364) (lf 13577312604388730732592)) (node (node (lf 7748434236364146507923) (lf 109961363914776) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 99517749035156) (lf 6510321749) (lf 8255135803)) (node (node (lf 120407194820755) (lf 125356808634426) (lf 120407194820755) (lf 120407194820755)) (lf 516129) (lf 1062977070778040484) (lf 3211535)) (node (node (lf 3557105701) (lf 125359358771296) (lf 3557105701) (lf 3557105701)) (lf 1794253) (lf 9150666052579047833768) (lf 3260743))) (node (node (node (lf 139277) (lf 3473789) (lf 139277) (lf 139277)) (lf 12819243183) (lf 12618104422856248573974) (lf 958515)) (node (node (lf 117110136316053) (lf 109962437656616) (lf 117110136316053) (lf 117110136316053)) (lf 450613) (lf 6510338139) (lf 141304224768189)) (node (node (lf 6375612447) (lf 15302418532) (lf 6375612447) (lf 6375612447)) (lf 55530236715013) (lf 1071984270166999238) (lf 3522841)) (node (lf 1026919682161262724) (lf 7315628109) (lf 62129722712165) (lf 3375445)))) (node (node (node (node (lf 1597573) (lf 3514795) (lf 1597573) (lf 1597573)) (lf 92919941079177) (lf 62128917192781) (lf 139104396091597)) (node (node (lf 3288473613) (lf 1597447) (lf 3288473613) (lf 3288473613)) (lf 97318457376912) (lf 16711852185) (lf 8121131109)) (node (node (lf 118209782210711) (lf 123157382692916) (lf 118209782210711) (lf 118209782210711)) (lf 11585104751532957909018) (lf 1859683) (lf 1720439936224313406)) (node (node (lf 2214797329) (lf 14228774996) (lf 2214797329) (lf 2214797329)) (lf 127008023060679) (lf 66527500738601) (lf 3457325))) (node (node (node (lf 13221798021) (lf 3457387) (lf 13221798021) (lf 13221798021)) (lf 7181131819) (lf 5704933395) (lf 132507192058031)) (node (node (lf 1812111379) (lf 16107044871) (lf 1812111379) (lf 1812111379)) (lf 12550824099) (lf 14698569883) (lf 2039929)) (node (node (lf 10805780629) (lf 126456051843126) (lf 10805780629) (lf 10805780629)) (lf 516155) (lf 107598678076773038304280612) (lf 3449251)) (node (node (lf 12013838499) (lf 123159530176596) (lf 12013838499) (lf 12013838499)) (lf 12101532530700077006856) (lf 136905372803301) (lf 3506491))) (node (node (node (lf 40134926082057) (lf 3408249) (lf 40134926082057) (lf 40134926082057)) (lf 1351139265060569100) (lf 102762974726246480931749908) (lf 141303419347177)) (node (node (lf 46732801122323) (lf 117657945423896) (lf 46732801122323) (lf 46732801122323)) (lf 3691405335) (lf 68725718556749) (lf 16846250171)) (node (node (lf 2214813709) (lf 138550948364346) (lf 2214813709) (lf 2214813709)) (lf 581699) (lf 1892455) (lf 3326223)) (node (node (lf 3557072901) (lf 138553498501216) (lf 3557072901) (lf 3557072901)) (lf 1794243) (lf 7449960547) (lf 3424585))) (node (node (node (lf 253969) (lf 3383707) (lf 253969) (lf 253969)) (lf 12819226791) (lf 999917328870719638) (lf 974899)) (node (node (lf 954862087049461892) (lf 117659019165736) (lf 954862087049461892) (lf 954862087049461892)) (lf 991287) (lf 6510338079) (lf 141304224653501)) (node (node (lf 86441664369572614550798358) (lf 16107724912) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 125907840344261) (lf 1071983720075411622) (lf 3440925)) (node (lf 100616656707747) (lf 15906513101) (lf 7315742821) (lf 3490133)))) (node (node (node (node (lf 1597587) (lf 3424613) (lf 1597587) (lf 1597587)) (lf 97318121808009) (lf 62128917192721) (lf 1135037413930598604)) (node (node (lf 5436088337) (lf 1105999) (lf 5436088337) (lf 5436088337)) (lf 3557187619) (lf 16711753881) (lf 8389566549)) (node (node (lf 1253401) (lf 136351522422836) (lf 1253401) (lf 1253401)) (lf 7010609527555859234970) (lf 7181492323) (lf 141303956250849)) (node (node (lf 123705863905425) (lf 15034081376) (lf 123705863905425) (lf 123705863905425)) (lf 1646665) (lf 62129453998121) (lf 3522869))) (node (node (node (lf 188423) (lf 3375473) (lf 188423) (lf 188423)) (lf 128655344124075) (lf 14698586323) (lf 1974385)) (node (node (lf 3422773267) (lf 16912449543) (lf 3422773267) (lf 3422773267)) (lf 3557187605) (lf 53332555817045) (lf 2056315)) (node (node (lf 1269787) (lf 12482797626) (lf 1269787) (lf 1269787)) (lf 4228341815) (lf 107598678076773038304034852) (lf 3547567)) (node (node (lf 12013887651) (lf 136353669906516) (lf 12013887651) (lf 12013887651)) (lf 8560226109437932765320) (lf 136904835899561) (lf 3408193))) (node (node (node (lf 92919001325701) (lf 3506553) (lf 92919001325701) (lf 92919001325701)) (lf 7449485359) (lf 14832804037) (lf 8892402629997261095088)) (node (node (lf 5704687637) (lf 131951596797976) (lf 5704687637) (lf 5704687637)) (lf 105015642841255) (lf 139103322218715) (lf 14020088513050675347548)) (node (node (lf 6241296397) (lf 1695939) (lf 6241296397) (lf 6241296397)) (lf 1630403) (lf 108203214782563847118798886) (lf 3326229)) (node (node (lf 99517145063587) (lf 138553766936676) (lf 99517145063587) (lf 99517145063587)) (lf 1679437) (lf 16040960235) (lf 3195211))) (node (node (node (lf 9961593105864873607174) (lf 3506559) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 401455) (lf 14430150809) (lf 811091)) (node (node (lf 47830836371475) (lf 131952670539816) (lf 47830836371475) (lf 47830836371475)) (lf 434201) (lf 123710025195735) (lf 1153060609606910140)) (node (node (lf 12819095707) (lf 16913031292) (lf 12819095707) (lf 12819095707)) (lf 117111747289221) (lf 57731273498697) (lf 3359011)) (node (lf 127005875314855) (lf 663631) (lf 7584194661) (lf 3424599)))) (node (node (node (node (lf 2483200005) (lf 3359079) (lf 2483200005) (lf 2483200005)) (lf 1044931881915957412) (lf 132506252353741) (lf 7584211047)) (node (node (lf 11879456905) (lf 14362001415) (lf 11879456905) (lf 11879456905)) (lf 3959840787) (lf 1117015867118911640) (lf 7852433461)) (node (node (lf 1677910025) (lf 13087719478) (lf 1677910025) (lf 1677910025)) (lf 9224227823600260169882) (lf 15369789603) (lf 141303889133792)) (node (node (lf 1335331) (lf 15436734566) (lf 1335331) (lf 1335331)) (lf 57729796874311) (lf 136904835916005) (lf 3506487))) (node (node (node (lf 1237127) (lf 3482023) (lf 1237127) (lf 1237127)) (lf 7315218469) (lf 14698569875) (lf 62129856716849)) (node (node (lf 14161191059) (lf 100065759117336) (lf 14161191059) (lf 14161191059)) (lf 103915996995733) (lf 6241869909) (lf 8389615675)) (node (node (lf 6107127827) (lf 13893058618) (lf 6107127827) (lf 6107127827)) (lf 105015911309471) (lf 130307766132901) (lf 3227913)) (node (node (lf 55528088969251) (lf 126458199326806) (lf 55528088969251) (lf 55528088969251)) (lf 876635) (lf 132506789159081) (lf 3522881))) (node (node (node (lf 110512261243017) (lf 3375485) (lf 110512261243017) (lf 110512261243017)) (lf 7449600047) (lf 1761367) (lf 974965)) (node (node (lf 117108257235091) (lf 100066832859176) (lf 117108257235091) (lf 117108257235091)) (lf 104465887019174) (lf 139103053717709) (lf 14020088513050675347548)) (node (node (lf 1279072873855746060) (lf 14362894422) (lf 1279072873855746060) (lf 1279072873855746060)) (lf 46734412161093) (lf 128108608643239) (lf 3277079)) (node (node (lf 125906229469349) (lf 136355548954736) (lf 125906229469349) (lf 125906229469349)) (lf 5436448781) (lf 16846282987) (lf 3178833))) (node (node (node (lf 1695889) (lf 11274616839) (lf 1695889) (lf 1695889)) (lf 401425) (lf 16711868617) (lf 2056419)) (node (node (lf 87421443301523) (lf 102266661453876) (lf 87421443301523) (lf 87421443301523)) (lf 335897) (lf 53332690051153) (lf 8255299679)) (node (node (lf 1318945) (lf 117661166649416) (lf 1318945) (lf 1318945)) (lf 7822338331541218279556) (lf 62129454243881) (lf 3260711)) (node (lf 8486285992611741450374) (lf 1712335) (lf 68726792429645) (lf 3359067))))) (node (node (node (node (node (lf 1106053) (lf 3440993) (lf 1106053) (lf 1106053)) (lf 3288670245) (lf 53331750395977) (lf 139104127639781)) (node (node (lf 1695919) (lf 12214919222) (lf 1695919) (lf 1695919)) (lf 7583703057) (lf 15101239449) (lf 1728691)) (node (node (lf 118209782161559) (lf 13893009460) (lf 118209782161559) (lf 118209782161559)) (lf 1531963) (lf 1585320401457250336) (lf 1720442135784570942)) (node (node (lf 270353) (lf 136352864600136) (lf 270353) (lf 270353)) (lf 98530627489893313900199942) (lf 62129454227529) (lf 3195179))) (node (node (node (lf 13221568645) (lf 3539303) (lf 13221568645) (lf 13221568645)) (lf 3959808043) (lf 1728595) (lf 7449927727)) (node (node (lf 7674638256168252833928) (lf 15301927012) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12550856883) (lf 16846135515) (lf 974935)) (node (node (lf 84122774184073) (lf 117659958689846) (lf 84122774184073) (lf 84122774184073)) (lf 1564735) (lf 57731139018789) (lf 3326211)) (node (node (lf 87650737709102135901454371) (lf 16912449615) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 12101424440460528091144) (lf 136904835915977) (lf 3359035))) (node (node (node (lf 40134925950981) (lf 3506547) (lf 40134925950981) (lf 40134925950981)) (lf 1351106279309082636) (lf 12544200348022960848916) (lf 141303419363565)) (node (node (lf 1220629) (lf 10201194520) (lf 1220629) (lf 1220629)) (lf 846776247694688404) (lf 68725987057741) (lf 16980599019)) (node (node (lf 120409073868947) (lf 126456320278586) (lf 120409073868947) (lf 120409073868947)) (lf 401441) (lf 1044961022799544484) (lf 3244303)) (node (node (lf 6778331173) (lf 126458870415456) (lf 6778331173) (lf 6778331173)) (lf 1925325) (lf 9150666052578913616040) (lf 3342663))) (node (node (node (lf 5167521805) (lf 3506557) (lf 5167521805) (lf 5167521805)) (lf 16040468655) (lf 14430134471) (lf 1007735)) (node (node (lf 117110136283269) (lf 11274936360) (lf 117110136283269) (lf 117110136283269)) (lf 3691421721) (lf 53332690034719) (lf 139105067180253)) (node (node (lf 6375596059) (lf 15435874371) (lf 6375596059) (lf 6375596059)) (lf 55531042086981) (lf 1071984270166999206) (lf 3195163)) (node (lf 1368103) (lf 7315496973) (lf 68727060930667) (lf 3391829)))) (node (node (node (node (lf 1204359) (lf 3539297) (lf 1204359) (lf 1204359)) (lf 128104447402149) (lf 62128917192777) (lf 139104127590605)) (node (node (lf 5435957261) (lf 1597575) (lf 5435957261) (lf 5435957261)) (lf 131953275027600) (lf 16711950537) (lf 8121131093)) (node (node (lf 6715326495144419672198) (lf 125356405981236) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 11585104751532957843482) (lf 6913040483) (lf 141304224751857)) (node (node (lf 6509830169) (lf 14362001487) (lf 6509830169) (lf 6509830169)) (lf 7896134315035445444742) (lf 57731139051561) (lf 3522861))) (node (node (node (lf 7231862348606289805445) (lf 3211631) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 10994736881380318601250) (lf 6107619411) (lf 1080995317913796814)) (node (node (lf 3422724115) (lf 16107233392) (lf 3422724115) (lf 3422724115)) (lf 12550824083) (lf 16846119067) (lf 1693419988264583272)) (node (node (lf 10268876937) (lf 131953610063926) (lf 10268876937) (lf 10268876937)) (lf 516151) (lf 107598382910851810972958756) (lf 3482023)) (node (node (lf 15235063971) (lf 125358553464916) (lf 15235063971) (lf 15235063971)) (lf 13490512069) (lf 132506789388489) (lf 3522875))) (node (node (node (lf 79790579942186610048679940) (lf 3424633) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 1433647) (lf 12544308438262509764628) (lf 141303419347121)) (node (node (lf 5704458261) (lf 123155503644696) (lf 5704458261) (lf 5704458261)) (lf 4228309015) (lf 6241820749) (lf 16846119099)) (node (node (lf 6241345557) (lf 13422362691) (lf 6241345557) (lf 6241345557)) (lf 680003) (lf 61029942616163) (lf 3440913)) (node (node (lf 6778429477) (lf 126459138850916) (lf 6778429477) (lf 6778429477)) (lf 1925315) (lf 8255299691) (lf 3457353))) (node (node (node (lf 647185) (lf 3408255) (lf 647185) (lf 647185)) (lf 16040452263) (lf 15101255893) (lf 1007715)) (node (node (lf 1237015) (lf 123156577386536) (lf 1237015) (lf 1237015)) (lf 3691323417) (lf 6376087639) (lf 141304224522429)) (node (node (lf 10805829787) (lf 16643981379) (lf 10805829787) (lf 10805829787)) (lf 125908377215173) (lf 1908841) (lf 3490077)) (node (lf 127004935774371) (lf 14832738501) (lf 8389501035) (lf 3539285)))) (node (node (node (node (lf 1597603) (lf 3457381) (lf 1597603) (lf 1597603)) (lf 128104984289445) (lf 101553901283135817486237712) (lf 1957999)) (node (node (lf 5436219409) (lf 1695879) (lf 5436219409) (lf 5436219409)) (lf 3557187603) (lf 1117015867253227720) (lf 8389566517)) (node (node (lf 13745439023113) (lf 138550545711156) (lf 13745439023113) (lf 13745439023113)) (lf 9224227824150620029098) (lf 6913024035) (lf 141304157634800)) (node (node (lf 123156108132504) (lf 15301640271) (lf 123156108132504) (lf 123156108132504)) (lf 44535120453701) (lf 66527500509225) (lf 3359031))) (node (node (node (lf 319495) (lf 3408241) (lf 319495) (lf 319495)) (lf 3288686629) (lf 14295916691) (lf 62129856946257)) (node (node (lf 10134659219) (lf 16912539772) (lf 10134659219) (lf 10134659219)) (lf 3557072917) (lf 68725987057755) (lf 1024123)) (node (node (lf 2080595987) (lf 13087752250) (lf 2080595987) (lf 2080595987)) (lf 4228341807) (lf 128108474425509) (lf 3383707)) (node (node (lf 15235113123) (lf 138552693194836) (lf 15235113123) (lf 15235113123)) (lf 647245) (lf 128108474212521) (lf 3440961))) (node (node (node (lf 110512261111941) (lf 3539321) (lf 110512261111941) (lf 110512261111941)) (lf 7449468971) (lf 14832803989) (lf 9445818464107209818288)) (node (node (lf 46732801122309) (lf 136349643374616) (lf 46732801122309) (lf 46732801122309)) (lf 100617327796375) (lf 139103053766869) (lf 1711436586065756268)) (node (node (lf 1279039888104259596) (lf 14227767363) (lf 1279039888104259596) (lf 1279039888104259596)) (lf 1728707) (lf 108203214755541699262988326) (lf 3162391)) (node (node (lf 125905424130211) (lf 131956831289446) (lf 125905424130211) (lf 125905424130211)) (lf 5436448837) (lf 16846266603) (lf 3244363))) (node (node (node (lf 1187975) (lf 3539327) (lf 1187975) (lf 1187975)) (lf 7583703087) (lf 15101255881) (lf 811059)) (node (node (lf 84022336846697872777953286) (lf 136350717116456) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 991285) (lf 1008928926708908190) (lf 1153060609606779068)) (node (node (lf 14966579355) (lf 13422420040) (lf 14966579355) (lf 14966579355)) (lf 125907840311429) (lf 57731273498665) (lf 3457315)) (node (lf 127005875298467) (lf 647239) (lf 68727060930637) (lf 3473751)))) (node (node (node (node (lf 4630814725) (lf 3408231) (lf 4630814725) (lf 4630814725)) (lf 1044928033423917192) (lf 132506252353737) (lf 62129856897071)) (node (node (lf 14026940553) (lf 14362402902) (lf 14026940553) (lf 14026940553)) (lf 12282405043) (lf 6376104027) (lf 991351)) (node (node (lf 2214797333) (lf 109963377180726) (lf 2214797333) (lf 2214797333)) (lf 139100906021045) (lf 15772475619) (lf 3187075)) (node (node (lf 2617548835) (lf 16107044943) (lf 2617548835) (lf 2617548835)) (lf 44535120453641) (lf 128108608659657) (lf 3211577))) (node (node (node (lf 1368199) (lf 3506545) (lf 1368199) (lf 1368199)) (lf 3288637453) (lf 8043744303020015894674) (lf 13577312605488510992464)) (node (node (lf 10403111059) (lf 102264782405656) (lf 10403111059) (lf 10403111059)) (lf 103915996881045) (lf 8389369947) (lf 1007723)) (node (node (lf 6107389979) (lf 116560715481146) (lf 6107389979) (lf 6107389979)) (lf 105015844126878) (lf 128108474179749) (lf 3293449)) (node (node (lf 3557072931) (lf 131955757547606) (lf 3557072931) (lf 3557072931)) (lf 12175328519692063703106) (lf 136904835670185) (lf 3547567))) (node (node (node (lf 7379382255801213173892) (lf 3391869) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 91277957943850287122169894) (lf 12618104422856248672326) (lf 1007733)) (node (node (lf 117110136283283) (lf 102265856147496) (lf 117110136283283) (lf 117110136283283)) (lf 104465887019158) (lf 1135030266232520908) (lf 1711436585663037532)) (node (node (lf 1302559) (lf 15033172035) (lf 1302559) (lf 1302559)) (lf 55530505183301) (lf 128108608413863) (lf 3326231)) (node (node (lf 125905424130181) (lf 138554572243056) (lf 125905424130181) (lf 125905424130181)) (lf 6241755205) (lf 16040943787) (lf 3211601))) (node (node (node (lf 1302663) (lf 11275395112) (lf 1302663) (lf 1302663)) (lf 925745) (lf 14430052505) (lf 2056403)) (node (node (lf 100615582834835) (lf 12080144436) (lf 100615582834835) (lf 100615582834835)) (lf 991273) (lf 53332689952801) (lf 7986864191)) (node (node (lf 270367) (lf 123158724870216) (lf 270367) (lf 270367)) (lf 8412634141899923931268) (lf 66527500755017) (lf 3309863)) (node (lf 8486322024707295297670) (lf 1695943) (lf 8389501029) (lf 3318163))))) (node (node (node (node (node (lf 1204357) (lf 3473761) (lf 1204357) (lf 1204357)) (lf 89464347790445215167578120) (lf 62127843418185) (lf 139104396091621)) (node (node (lf 927837191354318982) (lf 12482723847) (lf 927837191354318982) (lf 927837191354318982)) (lf 132503030849705) (lf 16711852233) (lf 137454121795762)) (node (node (lf 100615985488019) (lf 116560312827956) (lf 100615985488019) (lf 100615985488019)) (lf 11584834533905444192282) (lf 1585320401323032608) (lf 1720442135784439870)) (node (node (lf 6509830161) (lf 138551887888456) (lf 6509830161) (lf 6509830161)) (lf 98531217785703672605851654) (lf 62129454227497) (lf 3391789))) (node (node (node (lf 11074183301) (lf 3228009) (lf 11074183301) (lf 11074183301)) (lf 3959775267) (lf 5839167571) (lf 110620845065368920025317422)) (node (node (lf 1204243) (lf 15435874311) (lf 1204243) (lf 1204243)) (lf 12282388643) (lf 14832853147) (lf 974903)) (node (node (lf 10268893333) (lf 123157516910646) (lf 10268893333) (lf 10268893333)) (lf 4228341815) (lf 59930162274341) (lf 3350935)) (node (node (lf 11208532131) (lf 16913129596) (lf 11208532131) (lf 11208532131)) (lf 12101532526851584983048) (lf 136904835915945) (lf 3391803))) (node (node (node (lf 40133852274697) (lf 3252619) (lf 40133852274697) (lf 40133852274697)) (lf 1351139265060618276) (lf 12544308438262509879316) (lf 132507192107185)) (node (node (lf 46730922074131) (lf 13892780056) (lf 46730922074131) (lf 46730922074131)) (lf 103366241058964) (lf 6510321741) (lf 16980599003)) (node (node (lf 119857371898002) (lf 131953878499386) (lf 119857371898002) (lf 119857371898002)) (lf 175926021586976) (lf 1062975421309026468) (lf 3260687)) (node (node (lf 55528894308389) (lf 131956428636256) (lf 55528894308389) (lf 55528894308389)) (lf 1794255) (lf 7449976939) (lf 3375433))) (node (node (node (lf 106501) (lf 3539325) (lf 106501) (lf 106501)) (lf 11745452199) (lf 14430134423) (lf 974947)) (node (node (lf 810731505810817156) (lf 13892911144) (lf 810731505810817156) (lf 810731505810817156)) (lf 450601) (lf 6510338135) (lf 139105067180221)) (node (node (lf 4228112407) (lf 15436636262) (lf 4228112407) (lf 4228112407)) (lf 55531042021381) (lf 1044962122311188646) (lf 3277083)) (node (lf 56628003282983) (lf 14027432133) (lf 7584194667) (lf 3424597)))) (node (node (node (node (lf 1335431) (lf 3375461) (lf 1335431) (lf 1335431)) (lf 97318121824393) (lf 53331750363153) (lf 1080994218402152652)) (node (node (lf 3288473609) (lf 13422362631) (lf 3288473609) (lf 3288473609)) (lf 1466419) (lf 15101141145) (lf 8121131061)) (node (node (lf 7895918115861830975622) (lf 126455917625396) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 105016045559979) (lf 7181475939) (lf 141304224751841)) (node (node (lf 6509830161) (lf 14362992726) (lf 6509830161) (lf 6509830161)) (lf 8486430125394151096454) (lf 66528037642313) (lf 3522863))) (node (node (node (lf 1105927) (lf 3285391) (lf 1105927) (lf 1105927)) (lf 102816082649251) (lf 5839151123) (lf 1080995317913600174)) (node (node (lf 5570207763) (lf 16643981319) (lf 5570207763) (lf 5570207763)) (lf 1482805) (lf 9224371956933029675162) (lf 17249018089)) (node (node (lf 10805780617) (lf 136351656640566) (lf 10805780617) (lf 10805780617)) (lf 516143) (lf 107598678058756990325784612) (lf 3514795)) (node (node (lf 11476983971) (lf 126458065109076) (lf 11476983971) (lf 11476983971)) (lf 13490512009) (lf 132506789388457) (lf 3350935))) (node (node (node (lf 79791760605864921497911300) (lf 3449251) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 3288719403) (lf 14295916741) (lf 9445818464107210014928)) (node (node (lf 46732801155093) (lf 125354526933016) (lf 46732801155093) (lf 46732801155093)) (lf 3691307031) (lf 8389369941) (lf 1135045110511911098)) (node (node (lf 2214764557) (lf 13423370312) (lf 2214764557) (lf 2214764557)) (lf 811075) (lf 61029942616135) (lf 3490065)) (node (node (lf 6778298373) (lf 131956697071716) (lf 6778298373) (lf 6778298373)) (lf 1925339) (lf 7449960491) (lf 3490121))) (node (node (node (lf 647199) (lf 3441023) (lf 647199) (lf 647199)) (lf 16040583343) (lf 14430150857) (lf 1007699)) (node (node (lf 47830836387863) (lf 125355600674856) (lf 47830836387863) (lf 47830836387863)) (lf 8120623129) (lf 6376054815) (lf 139104127525053)) (node (node (lf 12819112095) (lf 16644595832) (lf 12819112095) (lf 12819112095)) (lf 125907571875973) (lf 62129454243941) (lf 3522845)) (node (lf 100617059377319) (lf 15906480325) (lf 68727060930661) (lf 3359063)))) (node (node (node (node (lf 873787397950718084) (lf 3506533) (lf 873787397950718084) (lf 873787397950718084)) (lf 128104447385737) (lf 101553901350691461298487312) (lf 62129856929895)) (node (node (lf 82209907429036952849055752) (lf 14227767303) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 3959873587) (lf 1008923978503880856) (lf 7852564565)) (node (node (lf 1677910037) (lf 102266795671606) (lf 1677910037) (lf 1677910037)) (lf 9224227824150620029082) (lf 15504023779) (lf 141304157634784)) (node (node (lf 123156108132496) (lf 15302516836) (lf 123156108132496) (lf 123156108132496)) (lf 57729259987013) (lf 108807751488355205487591464) (lf 3408183))) (node (node (node (lf 581639) (lf 3441009) (lf 581639) (lf 581639)) (lf 3288686605) (lf 14698602707) (lf 62129856946225)) (node (node (lf 10403094675) (lf 92369177608216) (lf 10403094675) (lf 10403094675)) (lf 11363716796102272647188) (lf 6510321755) (lf 8389615723)) (node (node (lf 3959676955) (lf 109963645616186) (lf 3959676955) (lf 3959676955)) (lf 4228341791) (lf 130307497681093) (lf 3178761)) (node (node (lf 8338730055520019054755) (lf 123159664394326) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 745551) (lf 136905372803273) (lf 3473729))) (node (node (node (lf 92919001391241) (lf 3187075) (lf 92919001391241) (lf 92919001391241)) (lf 4228243495) (lf 14295802005) (lf 9445818464106941382832)) (node (node (lf 83418980840614172431630340) (lf 138548666662936) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (lf 105015642742935) (lf 139103322218709) (lf 1711436586065756252)) (node (node (lf 1279072873855795220) (lf 14228676692) (lf 1279072873855795220) (lf 1279072873855795220)) (lf 1859779) (lf 108203214782563847118569510) (lf 3211543)) (node (node (lf 125906229436579) (lf 136354877866086) (lf 125906229436579) (lf 125906229436579)) (lf 6241787981) (lf 15906726059) (lf 3293515))) (node (node (node (lf 1302673) (lf 10200743943) (lf 1302673) (lf 1302673)) (lf 401449) (lf 16711950551) (lf 679987)) (node (node (lf 84023517438318590189256710) (lf 138549740404776) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 3557105689) (lf 1008928926440472734) (lf 1139548160517701820)) (node (node (lf 12819095703) (lf 13893173320) (lf 12819095703) (lf 12819095703)) (lf 125908377182341) (lf 66528037642343) (lf 3211559)) (node (lf 127005875364007) (lf 778319) (lf 8389533805) (lf 3490135)))) (node (node (node (node (lf 78582687194285503361908741) (lf 3424615) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 1044931881915957384) (lf 132505178546321) (lf 7584210991)) (node (node (lf 11879587985) (lf 15033171975) (lf 11879587985) (lf 11879587985)) (lf 12550840499) (lf 6376087579) (lf 8121147495)) (node (node (lf 1677893641) (lf 12214460470) (lf 1677893641) (lf 1677893641)) (lf 12685099188) (lf 15504007331) (lf 3195139)) (node (node (lf 2885984291) (lf 16107823216) (lf 2885984291) (lf 2885984291)) (lf 57729796874309) (lf 128108608659625) (lf 3227961))) (node (node (node (lf 1630343) (lf 3359091) (lf 1630343) (lf 1630343)) (lf 7315267621) (lf 1744981) (lf 13577312605488510992432)) (node (node (lf 12013723795) (lf 10201096216) (lf 12013723795) (lf 12013723795)) (lf 103366241173668) (lf 53332555767885) (lf 1007707)) (node (node (lf 10404369013426501148690) (lf 117660227125306) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 105015575691422) (lf 130307497435301) (lf 3326217)) (node (node (lf 6778298403) (lf 136353804124246) (lf 6778298403) (lf 6778298403)) (lf 1695949) (lf 9150666052579048063176) (lf 3178821))) (node (node (node (lf 7379454313395251101828) (lf 3416479) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 11879702699) (lf 12618104422856248672278) (lf 958563)) (node (node (lf 99516071190661) (lf 11274838056) (lf 99516071190661) (lf 99516071190661)) (lf 100617260679318) (lf 1826911) (lf 141304224768237)) (node (node (lf 2214846487) (lf 15033983072) (lf 2214846487) (lf 2214846487)) (lf 55531042054213) (lf 131407143526599) (lf 3408153)) (node (node (lf 125906229436549) (lf 138555109113976) (lf 125906229436549) (lf 125906229436549)) (lf 7315497029) (lf 15772442795) (lf 3244369))) (node (node (node (lf 1433735) (lf 12080021511) (lf 1433735) (lf 1433735)) (lf 3288670225) (lf 16711868569) (lf 2056371)) (node (node (lf 118207768879251) (lf 13087703092) (lf 118207768879251) (lf 118207768879251)) (lf 991257) (lf 53332555735073) (lf 7986733119)) (node (node (lf 6509830175) (lf 125357748158536) (lf 6509830175) (lf 6509830175)) (lf 8412670172895966150788) (lf 66527500754985) (lf 3326247)) (node (lf 1384489) (lf 1827023) (lf 7315693645) (lf 3342687))))))
set_option maxRecDepth 524288 in
private def p2478469 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x24dc34b897f064e197432d8a730d6226042d985ab11c6260c13b832b14b928ee51483468eab06040c488c3092225f229dc7bf10ae1d52176c61712f21a5c4bf8327112225dc4a78a730d620e3c4c085b30b56238c4c18a61129e22444bc869712fe29443498987064e197432d897705da19fc36282bf147614ec30d80b501b21be446184b113f625f424b818308d6137c2818a558e06293652c880085db253c44889790d2e25fc3498987064e1bcc29d82bf053a0a8c150891d002e037c17688c2944f1a0c2a24a178a36151230bc47112f6296c4a78891144e185c089845b146e0a7453c82bf0582069c52649eb90d620ca30ec3330e0d185e4a78a27112229dc072801701c6230c15d82bd064e1ac4241847108ae25f44bd81830c2e261c18e8937064e1ac42b6832b09ce295450b89828c2f15b4193865d12ea25344478691099225fc539851b0b6616ac4c0854711c6260c2f082810db221743948803106a27a428389eb0a0618fc20984e90c3a185c53dc073077a1d0c42c87d294ef289c448894f14ee247414e82c3091627d452788c294f30b6c16f8177021d29de1748a5a944f037421a8a27130e28e418e893705460b0c0088007064e120c245847112fa230c4bd8a7703c21ac4502856d13060cac2738a5494ef1ac429e853508b21ba43434a738b361ac2513c2a301ba0b0c3488a7312fd0c9e19389870d122614348897f0d2625e45138695120229ce0ed8a7311c529d63dc880990162022539c48b05f6230a538c50314df217451fc85f1005289e4a78891064e261c34489850d2225fc34989790d2a240451f82c301ba039400b851b144e29b622b8544944f0c9c4c3869112fe253c34989790d2a24044488689130a28fc16180e3144e230a535ca0f10691cb63968839147929a652c8832947f1a0c15182a1002e0ddc357854494730a8c06e82c0903f1a0c37582be864f0c9c461881f05fe261240fca39064e230c40f8a278b66293a40fc327118628dc19388c3103e240451c829d144e076c5274a279472207c4808a3f064e230c387897d031a1c344c1865d0cb622444a78a270a2e260413e8a5d8c360d1c5148704947f22444a78325065624dc364831d05820afc18b80b7147528a65148868903f0c9c17988c2864f0c9c480868f0d36261424589788e6b213c40f43278e6a28e4448894f064e297406c8a3b147e0afa52ec327058228fe18e832b126d0c9e14e829f064e247239aca3f0e6a25f251fc70f130a1a3424289788e6b1cd451f89850d1a11cc4bc4a3f88fe1cd632e865b12f6139c38388690e6a1ec451f89010d1e29744c24a6784fa0d1a52fc5b30a8528fe4bd8a5f0cba196c273870710de1cac3f9886d0e521e9c4348735100213e451f848b12f229962618a638312140a530c2c1058e0a8c51d4a3f92f628e4330865b1122253c4c2871b0d1a181c4bc845f01c603b4530868305460a8451d8a3e94c3198c32e8891129e0b04161831d147624dc06181330615297e51c8891129e1a1452f89850d1a1a3c4bc8901086a038c51d82c294bf197432d84e70e0e21a439a87b114bb1c344c1827d14af06241a34a518d0a0b0415f80bb147528e64bf86990d161a5c480898512f21c34387898312fa294433e8685086210d451c8a5714b7122c4614a5990d621a252bc97b09ce224408982e9123a2954192832b05ba24dc087831d02e20c5a52ac2e9123a198432e865b0e0e21bc39587f308be03b416f8a55149d29464bf868b130a1a5c4bc848b118628dc527897f0d162614387897d031a1c344c1869712f21a64480865d0cb6294413e83470f621cd4434870709ce11c44bd4a558cbe197432d81e503e6260430d85530e0a294e40f884f10dd294614e894f064a0cac16d893703e607ac364831d062a1a1c2ef8520949f0bec4714a4d804e005a525c29d05b929263648686948f213c4264a45886a1a1a51fca3f0a8d290e28b859f0ac929065058848947f0ddc00b410d82e202f40864a3d8c3618fa51dc1d703be005a513c5450a861bac15f82c705460a845134a398ada22444bb894f0d221a6434b8987120225e438689830b0e15bc4718981091611c4461838d146628de174891c946b21bc3ccc84f0f3128ce14e81f305b6159c2b4851d04de18ba4ffc9ff088928c622f8a2f90de28b642787f2945710cc3434a2990d61ec23c9c7330f2520fe33c86d7107e21ac42d4a278052005a511c891129e038c06f80d9002e146c2a28a230a85289626786d694470fbc1bd4a218326021a50fc83f0cf1013e039804f0e82215c39b47c58f8a1d2e03987270e952876264850294370d642244a198e5e1faa50bc2fb140a238a50ac477088e109c4bd4a1390be1eca508c7b3141f217c42e4327864e24da506c80f141721ac40d479590d61e52504c5af0512088404e8658940f06b42904a058b721ac2501c15b02ae019c09c81370e47000c039871f10b21d0a390c0030e461c82500c83b10291eee39987ba93ff1ecc4fec85f0fc927ee26984d907a127e600183bd0e42211c3ea442188420a2432b49f790ba217c42549f583a6076400b49f38b4607cc10f49f1926e250c49e89ef86be110a4f6c1a904620f361e68016888b1114330844c93d7102c263850693d312dc270850293cf0b8c175891293cb22144f1c2eb1161278617182e91171) (ReplayFast.packedGroup 6 0x1321c4c03707110e1e01b8386870b00dc1c2441787e6105a07cc03301f103de01980f6971f10045c7437b86a20dea02fc03900bd017601c805c88470fec211410f8076043a088c03b022107ee01e81fa83f300f40fc41fd807a07f227ac3ff09e910f61aa843c86f30d441bc437d86a20df2316c4010c5918be200862e940f0d5c503452186ae148227bc3ff09ed0e461a98390871b0d4c1c64631880218c21c7c353071d05d61ff8174821b00ec0864bcd8c3614342a94bcb928a15f449b47478e8e01ca38fc71f00052f2618587ad8f7a1eb23d2c86b0f492a3e04f8a8e978f146c0db4bc582120b7250fc57d0d5920b64358a1e8fa70ef431387d310b220b2568ca591091213642686b515a12f0e08582dc9783003401d8005007203ac0984bbf96d61b5a16ccb91010e0a9401d803d05b12e4649d8b90977b1a7c2bb86ac9777051c18b4bb989de13b453d4bb783ca087a5dac501072a11725d9c61b128920be35a86d68e8f20bc3a34bb19282139c49f437f86a20dfa5d7c673088214ba5d6c427088d2eae20083fd0ad12abe0768af690bb2abc42e4acb85ba0b6c0808aca975303f40984ba7864a2e9630a8704974703b422f4ba1807a00fc2b44b9f973e16542be88f0973f238c2bf8980973b1fbc4244a9188020fec32b47eb8fd62a4436e4b9b8dae19bc2214b99884e11825cbc5fd0bee273a5cac02302612e4e28b8562962301545884b919112021a568cad10dad2e3e28b85190c610ace33b82b308912e360ee854297170a2402c821e89c310b4270845c971321843694b878d6a1c1a5c2c6a10b061ab239dc8470e752e0e2bc8383074611743f787c68fe7140c395c72b0fe52e0622c843109312dfe26486d68fb31f641de4ae58cc62b925bec4d5095d2dee20783a8951b0b7c16e826b15192de61d7846a96ef2dc457386d696eb109c1af8449152a14a25b9c5130a2a27e25b8c6930982111a5b7c66f088d2db60f282de96830d7c5a04b6b95ce111a5b4c1f514f12d9e36a8b6594d6190a5b1c1eb14f12d861c18554953b14a440aca9d10291d8e2f786d48ec3213c3b047338e661d8a3a1c74300e52d7e1c18b5d8a1a15425adc45906b20e9a5acc41500e61f6c42b874096af1fb45aac7bb068d2d4e12f823296a307cc16d4b4f8b32150a5a6c32505b929d653a850696971c3450246e38cfe1ac437182c0969310342834b478702159a5a2ca9508912d0e08482de829305cc0a447d58faa0ef25a0c50d0a512cb6362867b0d62158c2b3870d16592cfe1af85850a652cf60698b3b89862cd259cc52f0ce6112259bc35f15052cd61af844496670c9416d4b318cf616d42a14b2f820a0b72596c26d0c5d2cae2cf8542965307ac16d49fb8cf614644fd86f0964f0dbc2a24b098a2e167c5844b23961a07745914b25853a0b7a591c21d0a8615141f7802506f528860c88a209643164c20683a8963f167c10d4b1d8d4a1a4c35a84e709822c6e3838ad3959e1b5a555c69115550c4e18a83130d9a05c40a3419983321bcc1f68ad2961f13545874b198d52186c273864108ba20cc3f7c86b0fdd2c5e05b84a7028d2c562c185ef0d5a27dc36a4b138b662c460ee821c961f10cc22c4b0d83ba0ddc2a24b0b83ba1512584c1d50a8521a6434886b0f212c1e2ed8686960b0a1c0434b038c022c0628c85408fa307cc2b3471d8e3a1f441de4aff8c36139c3844afd8d1614342954afb872216a41c64af98d6a1b52568c84f10c1066637c86f50c06182c5684195832a01dc0cc45c78b8e172c294417582ea12a427a4af7884e117a57ac3a701220e8a579c67708911c2e0f281f313ae143435185528e131c2c332870895e31b041844aef8cd619c43834aed84da099410f4aeb8dae2ba6508834695cf21843f3c84f0fcd2b9633886d695c70db42a04ae18c3618f256fc51b0a852b762fe878a8edb1f4c1de472f8e5e1db256dc33b010d1f960ed82c28e531ca43f284488ebb0bd448047278eba0ef439387d895b3139c3834ad783de0ce416c4ad5864a0d1a569c6c515a31b1c1e84acf94b2216a566c21f034e08824f5c4c10a0d206e4f5881a959707bc0434ac98d361a544da4ac792261a6c4d94ab19562241c34b890c958b075410e4ac38be6190a560c5170a811da642f8768957f0bac45d4abd8c0e150a55dc3ef07da1bc255cc1f304392ade17188ba956b0bd44c24ab385c624ba558c6990d3626b23e1c82f0f852abe3948aad90961ab2555c6b50bfa1b52554c2eb11f12a9e1758922954b0bac4934aa3941a14ba550c66f0dad2a7e38686b08f17092c3c586d4953b20ec4314a9b86da151254cc1eb054e0b7a54bc50d0ae214ba54ac81510761fa2549c1eb054e0b62548c80b10c92a3e1318a8d82de021a3b7c7330edd1e2e431883b0f152a2e3218533151320d4408c85f10212a1e0e982be950b0a8415f472b8e562012541c42708911136261844c8ecb21643b2478790be1e1a540c0dd14a129fe15180d9058129f62838a3f947e1f92509ca13102129de3b5815a8f0b21643c24a618d06150a4abc957002d297648081db12fd296e24984891365294621a80c293eb253c44889f48f131e24409c84f102524d649a8889002d1dee471897f0b5e260a3aac49308fa26fa30bc5b503b60872193c82f0ef50bb630b89790d26261c1768755063a)) (q (ReplayFast.packedGroup 6 0x4cc26f84ae984329a431f4c1f8d8a181437b4c1d8fb203bc3a5415382a60bec4644c1b8ad6266a60cc32f06621c9260bc7b1182b29646044c138a1a15d42954c11845629ea607c35f181b1fa4500852e981720642974b45968a2cfa604c6c106562b624afc90512bd301e0e2852a980b0b6c16f8177180702d40874c0192420054005801310512ffe26188090a052ff64fe8bf297f720442954bf984d6069c0fd41539182054a5fbc52b15132a2431f4bdb97b619025fac80910792fce0668bf18986111a0a9c2fb02a52fbe13581fa97db1b0456c4beb8a2e166c2a14be9819a11225f3c3ad0a812f963608b3897c70a7415f4be18ac6159c136862e82a70bc40a94bdf84060e9a5eec703145e1172545c2790be610345454b7d86be14ba514c4b3097e1f623e1ca291671054e45e88b90f862df446584270d6215b45ee88cd091a230c0a988d30b4216ac46888cf0d520e0c34b835f0a1a0714297880f102e1fbc3c7845d17be0e8a0a9cbdd119a123446188cb084e1ac42b6827902a6233c53988d107061aa4360832b0c362ce443988710f9a1dd422e864117bf137c201850882a71a5c1af85f3038a2cfc40c88170f1a2864224844302a6092a5eec6b10ada13e424b85b70b4a16c446988d1119e09e434b850d0be62f560e2852b147b204441a8a3c96fb1ac42b6847708f623344618bd511a616842d588d1119e1a5c1af850d038a14bc407881714b21e3c404856d118a21dc45f86c106561a8c38387050c4a18845be8bd9881e10141134b7d86be0eac0248227097e2df25eac2790d6215b423d88c308ee23342068bd5119e29cc468863317b12f6e41e88090a0d2f66360832b17b12f562f981c50c862a2459f47c391760a7445e870f0e1a233446986c106562f5446584270d4a139c383887510e621c43d687cd10121dd457b845d01da0b7416f826b067a05743e1854b03f6004400481a701d20b0a3e1c28106561b04462887717b603d43ad87590f860e1c2c9840d0a0a19040c7861f0e492f6e14d80b106152f664698281119a186c2bd8b3910e21dd4320840d17af11ec4614bd58e1a234c140870f119a11ec4618a75881a130c0c48a75068d2f4e2cd85170e1a0a7459685670ac61a1c0fa81f70c5e10e41aa85d303be150a5e8c38107452b663528ad896fb06242834b398d46186c3824afb8e4a1ef41c34a358f9620da4b9c50d0aa925be2c6835f167125ae25f822691ff002c47f47c580161f12113c4e309d629ea0d2c2270a2a06924b3c0130ff9258e215844692bf0054009800b104d256e51a870492af17cc59f49538e1a25462d086b0929f2964382491b802a004c41c48ff802a004c49a47c5802a004c415438987ea1f141c448e184fa190a460c2e705d222da456c5cf14f522962cd8517112715142a1888d87de0dea3a0c063081e1d02445c4c90312055a435c74b0ffd134606d80fd09a204c456b8057010d0a4e14982950e41217e1f883ef08b12166288882c855b0ab452846b791de17bc47944d1855a10d407d8141018512f636e86d5097a134435b87d490af1a1422c4145828a0f2a427c35108b1005e456801690832284420483b916a20ea41cc879107120ae458882a9053221441448279102209a423c89912ad208644e8820901722a440547fd914a1ff23fdc87d0ff51fde44887f6908b1b1c5be47cf87fa2bea1e8c89507a11ebe44987ce805f00bc3d74353807e0d4a421c26f17a10e461fe8390871b0ff41c6438f87fa0e3a3ebc8950fad0e261fa8388870f0fd41c3438587ea0e121c4c34b07110e1e1a58386870b0d2c1c243d1911a0f4200ac01507a1002e00583d08027004c1e8401792d6005a420c95f002d20ee4b980169073230400b482b92de005a414c91b002d209e47f80169043256c00b480b92ce005a3fec963002d1fee47080168fef253c00b47d792a6005a3e7c951002d1ebe445801687970f2c00b435386a6005a1aac355002d0f061e0801686a30d4400b435786ae005a001c7af00051dfe3d7877e8ea71ebc3a9473f8f5e1cfa1dec7fd077901ce3fe80728e7b1ff439e47c1908e209a3cfc8470f3d1de642387788eb3211c3ac4751908e1d423dec8470f811db642c876c8e3f216438f473190ae1cc212ec7bd04b905ae3de816a803f1ef400f47838f7a1e0a3c6c7bd0f191f2e42787ca8e9b217c3a647a790be1e9a3a0c80b0e811f3640587f68f1f202c3e7474990761d223a2c83b0e891dd641d88388ee720ec410477190761f322e8c86b0ba1128e43584a2834b21ac0d24679908619e23a7c8450cf11d3642086788ba320a42e8474990561742251c7fb09450ef63eb83bc84bb1e3c12e41a58ee606923a2c775034905ae3b8816a812f1d3404b47418e9e025a039c74900e51cc63a080728e4b1d14039401f8e62007a001c72500052f462e986450c5d2e0e3548b829647002c5914b158d222c5259cc697167128562468a148fa70fe43e94b73869e2dca5bac69716e906661a88198809f00c40274baf8cc22eba159c66305652cfe34b8b3e970b1a2c5c249fb86ae27ea226c68d08992e2e2dd8b8a96fb10cc5be4afd8ae22bf257dc35315f52b5e1528ad6979f1a34541461780b6185a54bc68b152d07a601a81e881eb00cc07a441587e610521b4c34906d1189e1fc862689e30fdc278404d8062) (ReplayFast.packedGroup 6 0x19fc1748917190e1ac42d381e100222da2025c93706b2328c4a481ab12861a444a584830cc2197432d89450ae611c449f8383176211745ee87f50916186c3b888bd128e0e9c3868a050096237260fc2e9122d06ae6518949035623ec34a894b18e60d641b68377126e307c21984d50d8e120c2458471117a32b44a28caf128e1c346284caf927e25043308b83881a2ec45c14cad91f61a544a586c71112145c34384e905ca245a655c2f111b9307e0d58c7312760dc447f88fb0d2a252c229831f183d31ce0d588fb0d2a252c6518949161e329c63985410b6623742458ca985ee22f2639cb0f12761a0428c8c7308b1329e49d86050c1a23fa0d5cca3129206ac6438917194b122c17488bc8a6b145c2b341ab9946252429a81aa99471a3c47d868b12860bf446e81db05d60b0c14e891698e7136c47f41ab85820b1c51c81ab03be24d2371c5af157914e617e88dc8a6b075c0ef8935086a0ae419086e30d0e14d429c86b10dda1162371c6e30dd214f422c4b6b868e190c3ba87b694231a4c06684cf16d631ca4afc27d0bee0d1c50886d48b93076c2a2426792be0bc42e441af84ce06bc1184b0585122c12650c6a30706139c2a885051012208a64fc35f0d2e1434354838316ea2a0c3f187e914161dc42a886350745327617d88f70b7a261c2d989d306be1a5c2d389d90a1a32744ee856d0c3617cc13e8a890a512cce0f28b32993b16e464dc2fb11ed044605f811098f317ac63c44e9854e0aa41a840f394f61f54274872101e62bda64cc67708b9325e014893494d31c0c534863c94d72be4535863e84db09b42fe8c959402218c36a4c7f8d4a139c3814baf8daa29ac31e4335888a30ac1ad8a7a8393130434986d710c2204c3f3885b06be163459a8c93191e110c2fd85e90cee19a42158baf0fb20cd40e48002980f1a4c06684cf18fe31ca136c5fd180d07e62b3856304da07e2649c35f0b1a324629486730885323e34984290972323663e86d6991717dc13c8b66911b2fac446854494ab29542804c898d26130463f86d2990f0a741614c8585460a844154c838b9620b2640c43b05461a1a63fc8610fce111263ec8610fce110a632c99118c931ee0c684c10a0e110c1ea841498f3143c603415f82be05a42814c77853214443a64c75853610ac3a64c738d762892638c50f0a5131be310855098db1f5428887208f0b1e143a14c6b854620e2634c84b141e2892633c3330e09188e311870498cb227c4ae8a7a98c70fcc1fb850098c30a8c4144995869a0d2422141bb8a2206ea451c99512c2228c53d4047808e310417f88b698bf1fbc2304c5d8a36151a62dc5ad06f531664d380150016004c41d4c5789be1c1a48dc6c70d8a231c005891a98ab0d642a34c5397621172628c6070de1259e4b386070c1a313e4cf80150016004c00b4967939e265c30580150016259a626c9110c0e2432625c1e50aa5311e3508af6988b10742844c4381da0b720ddc1bb0a55310617e80469237231c36286c7123530fe0c38506896712cc28144e589ca140a61dc3d707aa111261bc35506ae1a1a42cc7d90e3a000c3df829910b20da25e9c3f307ee14124ffc40b097e14021eec44707ba11224b5c5cb0e05128e214813d0976058c251487d869a0d24224416388521274223416182c2058c38346df87f20fdc3814335837614445d7882c82a71b0419a861f0e09011e0a988f711ea011c46088da8b93239c61b44658c2a1592023c8e9116e2374066804711e61c34358856d0b6e16ac2d088e311de23c434b835f0a1a06042e4832b08c917262248445084e23ac23b84c311d911963f687e90f7628041a38529047e14ba023c8dd1876236447488b708ca1ac40c080470d2e27fc47740478d6222dc47480cd0b92238c02388ed08ee23ac213832b13fe23bc1af8c44808f238c47488b709f2125c22d818d019a21ec02345c988f6123447588ed031a30fa232c0cd11be21ec47288dd0e1e23b40c6832b187e23ac62088e3081a25ac331869711de1724473887d17a6119436f496b819a25aa023c9ff11de011c62149ff8656166c625496b8e1e23b4206818d187e0cac46f887b11ca311c2128677008e23bc36f85c991e215e4619861b10ea21cc43887bb0f5a20243ba834715e2141428385c90c791b7e357870f11da0a7428b86870dbe15041ac827d068e130c4ff40478ce619dc206832b031a237c43d88e506be16140238c3310ea21b443987bb0f5a27f44088809068e2bc459a85290a0a172614282750b9225aa023c58506be1034195818d10f6299c33486770d821ec43da87a514b21f2c578830b0e0e1c141d583a304aa05940238388988f1c3c4768c3f11d60cac43d8c4311de311c625c8f11866312643a87bb14cd311e357829d11ce21f45e9851708ca1a1c36f854106b23116224827d16ad310e206832b06be161422487e30fda1fa44fe8a590f761dc44018c33068e0e8c282828504ea13ac1c44c4188f623aa61fcc0909ce2ffe5ff8872987b130c2814c3b85e622da61cc32b0e0d30de005801500261fea619c32b17c9054e0a98c3297b7060c261840d17b530d65fa864098670bec46b4c3181da309e1928a4a82a7054c6134c2f8c361a8c3814c2d8a1e14aa615c4290966111a614c9a30df21bd4301860b0d8e1f12613c2fb11a9309635289be9847))) (q (q (ReplayFast.packedGroup 6 0x2c9266ac517078a18145f4cbeb17d21502651cb210e1a251c13e80b9128210342f98643107a20246518941091611c445e8bb1031a1412669c68305b933462348566999f28fc2214ccd851e2db2665c61b15fe31fc19886bd14f5330e35e8cc29993109c22e4cc784fa1902662c61b16721c2435e822699871afc53d4bb38c36250449f8bb115fe0e0c43988710f9a1dcc22e86730aa12c865908947176622f4660c2fb140a237265fc6730a6132f650585509977196432782650c61304e32c864f04ca2e3a0e3c1c7182532e622f8cb78cde2b625d9cbb3092624da5d9cb21128e2ecc657c95112892ece5d9848b12792ece59089471766250c629c5ab0d612fa6015837a97670d7c05c8b21128e012c502847f11ba24fc3548383084e314c100c5730a1a0802590c27d195e24dc59088dd196625142bc80b9128210345f488bd031a2ecc320883d101214145d8847117b624f25f4cb2111ba32cc4a28caf126e15e405c8941081a122c5f44bb3964223745d98cb38b4e1ac2657cb2111ba32b62de86b0995717cc31f4b2196422f562b686b096430a0405c8941110e24cc49c8bd505f622f4358848b092611fc49e8937127e103421385f30bce17e426181891286141c2cd8801101a201440389450fde1eec3e587750d520e0c1a3864116421184270845d04b601240b48a7a994f27f42234bd58d622f5449b837301722504140848b19472fd449e4bd58502012c2d885a5128625142868bd497d311fc49e893f084e329a5bac61b15c2206c2a842018fe21fd440887710ee614bc1d382010aa92aee2a888230e6a1f34437845d152b19bc63f431f8d8a1bca05cc70f01721ac208ac573022906ae54a84428173120c49e80b9128a16942cd85a7126e250c46e849106be22f40e28aba817306ac241893d08ee24fc2b685e1091a24dc08a89430b6602e208ac3830d52109c025850d06be2dd4294880f102e1fbc3c78461074e045465141ab8356120c49e41ab83562e0c248848d117a24dc23b893f0ada250c066831f05f6251446e8c9f0b72251a5c1c70f0d612aee23b893f084e012c5f4856d00961fa4500831f128a1434297835f091a24da18fc5a7017302e446e41ab8e1e24ec0d589fb017223742d9854303b60c7a05cc2fb1945012e55d80b900962e0c47d869b127a038406d8934970702e402580df01b224d205ccb83129232b445e80b9060223725c1ccab196624f434b89430b6224dc2cd89450d3623ec0eb851b195e251c2b68009002202e446e804b01d209e45c185470bc22fd4248894097eb130c206818917e92e0e49b866106b2124423f8941170624fa659ccaf128e32ac65988fb0d32250c2d889370b362514330865d0cb6186c2388483127e2ec465ac38317b932ce02580e315772aec45e4caf995602e446e804b0b56250c34c869711f624f4071837299572aec45e804b195e038c47d80b9195532be55d88bd195a2524004893d0d361a5c47d89430a36075c2a2854307de124c1bd4cad80961a34347893d01c623ea64bc7010a092aee55d80b9809602e44a4868d0d1e24f447d80e305fe22f2536c2a116c502e602586610cb602e42b685a70b6616e42de89451286251c49b86990d2e23ec49e80e3117a17cc13e8471090624fc4a08383081a190c41988370fde1f2c230811b075102e605c89430d2e24f434c88fb0096038c07280dd126a0a8445e888908e20ba45b1891681731ac40258661017223ec34a869b129624f4387870d1282251c536827d192e151424384710a2e24dc49f8945081a0e0c2bc8b18992f115c0254a6d804e075449a80db14c30bcc45e48ff88ae152205cc04b03b602e415f88ff12961a4c49e80dd01ca24d428d8a6c8173012c34180b90542325c2a248ff8e1a251c38789410096031432e865b0dd6150c5f585490a3625141ac8029126a186c22b80b5127a130c22287e314b21c14192832d1959012e025893d0d261a3434d86971296252447d894311fe23740ed85b30df20b1c16186eb14c123fe025893d0d26252c34689490d3623ec34b894311fe250432e8caf06e61ac4386894705ce245c64381df03ae124c23f8935126e24fc5d880fd081a06245258505064a200452c8ad88333181c37981990cf61502658c7cd104532be1b9804b127a1a5c4a1868d1292166c0ff869b11f60b9c48b8c8703be075c49a80fd17df2c945f78a4a994f0e0c58c48ff809624f4346894911fe328e24888bc91ff012c49e868d12921a5c4a1869312961c3c55d86f98b661ac20d5c93b03561b1c3628ca711fe136437c41ab8dea1bcc2698ca6809706ac4a1869911f6328c4a4804b0d0a10d41618ca5183e2372656ca4b122d32960ec81d3126931ce0ec83cc97eb141c5fa86428097012c48b8ca3194a2522025c1ab12861a6447d8ca3129231cc46e8691129624ec0258b0f08b2136c47f86c508e224fc243893709062504330829d0d0e0b0428e86ed128a28142b98383128e103413e8b1898e7328c4a48c1f89160dce17d88bc8097328c4a4848719462524025888908e20e341b98ca31292122c45e81ab12861a6447d8691129624ec357870d16d30ba448b8a3315770bec46e43739946252424588bd009606ac4a1869911f60dcc1be802b190e307a1b9cca3129211c424588bd0356250c348894b0d3223ec4448abb06e6) (ReplayFast.packedGroup 6 0xe3418e8d0f891a1c62686cccf0a01342e35a86a50bde16143f586190c3e1a4436a8b6710b6101c2088a5917721c1a684c73510de208c3e686a508ba19bc3814abb87061a942738abb0cda19cc5ee4d079346182c30187c49a0b16a41c5856899f71b243668c58950b075c5424ced96de1b4a673c4490ce614a2670c4b709c6140a636c50f18d933064fb8af8995f094c1288552995302e417a8948984318a428e856481f703ec0984a418806195a0e8ca410aad02e605c891705d2074260fc2c3004201725bac4c1105d2d962b785b69543283c4fe84c115422dc2530c07900b927c63108a7a928f1c1c526850291130e0c5cc47eb98421c1235cc4b914f516de59c861b184107460e88937092622f20e8c8bd08fe07421b9c6b909c203ce07986d685ef186c4a3427993fa110a0e8c4910916074449e41158c36339a079ca0f0fe1033e3b987e8817322240678a0511ba02e460f893c817302e44a58889019e1ac42db893701e622f423f849119c103ce4448cc1019f251c06788dd06e602e44a585f70172252c44484911282124c49b848b127a103426080cf11ba1ac42b6804b04f20452067c04b019e23ec4448cb3128a1ac42de89370df2250c05c894b0bde15b4079893d1682204c43088171432203c3f7835f053a33b40628c87041a329416f86d501da0424332866f127e0e0c23040f391121be44a186b108e2120c49f8b751281033e067893d09162982067c889019e250c37c88dd01e611fc65440f381e6124453040f381e624dc0e8c0b919c2252a08acb650db903ce0678943111216c435840cf81e6251c05c894b009617bc067893708f6124c246893f117a250467d84c10fd5033e05c894b01e6251c2f7835f022a11fc23b88bd1282033c0e8866f1911045607989470172252c2f78889127e109c0e88941092222f417b88dd196604520e8c35f0b0a0e4c2f78523087e012c26089f10fd21f9c50088610a5219b436940f3887e222405c894b0096221c499893905e622f4249847f092224dc49f8941084e1304629894313e21f8c3f487ef14161dc45008caf06be15cc28686a907062d0429784e115ea15442aa85fb0bd207440e0825901e533b605c894b00962a0c222893f098233b265ac8131969045608a8944981f14346074cb590c22be23e8c5170fa110b621684ed0d4a186c65a4d03865e34061988a7a99ff0d6422c4cfd8c3e186453d4b77884e13045bb4cfb884e033c5b84a7194e21b5a677c0070056335c42b8a7899c729bc36b4cd78042009c10e402b804a00ac10e4b758172252c2f786a50ada169c2de8945126e1434206838316e930c60c18a1c9113338c45e80b905e623ec14e888918620b7a444cce3117a0bec46e82f311f602e44448c3199d6338c45e82fb11ba07cc4a282f311f602e44a581b903b6250c2fe850d0172252c0258af910b62184409852b0ade15cc4a389370e2630c2444cce3117a335c22d8cef053a02e44a5804b111229e416d8107016a0c9464381db128617f467a8cf7128a1aa435a8af910b629645c38b3917621c4c4a34cf994260d1a67bc5a70ad133d6137833c99df0a7405c894b009624ec4448391071a1f3c0f9848d075e0b6c16f821f043a2504243832502ee09c40ed818d127a2c141a38b9709821ecc50786dc99d70c845f14cd799c622f405c894b009624fc67589470e2625040c686b519de24dc17982fb11f62374238893d09821b5c433886110ca1ccc3f388090a0e140c26f811f19ae33dc2358425087233d42234cf781da04240918cf5994a33ce0628c8699af222466b86ae823f0e8408f844499e3101453d4cef88f624fa675cceb127d329e653880296cf17bc2c28b6699d733ac676c477128133ae67188bd031a02e44a5804b08f611c449b893d081a13044f58803141e17dc36e4ce5959e2be2671c49119c928d6024841119c628d43204ce98c360cbc0f38ce79672294c2ab4ce58172252c245893d08fe124c6708936815302a407a4ce38af20e0c1d44ce1927e109c4a084c100962ec435a86a50dae216c43088650fde1f9c66fc809176a110a66ec3430a05336e3ac80f499b309ac0bc833c96bb15bc351861b16b92f362b78bcc99ab0b7c135833c96bf1a9430d8b5e9863250405c894b0d6a29643f7847b090e24fc5d8893d084e2b643528c3108bd32de64381b90a56205436e4ca3996e1172650c4c9105d285e2d58a1697b7186c5354bb38dea192c37b4ba59962118a596c51b0a8a150c306837a964310342824b1994b22e923cccb390cda1542227c79b0f321f344378cb88173113c4a28b2d126e2c8438689470af2186c05c894103122c6423f8471117a24f45b4c27d17b52c662bc8941081a1a8c30d893f17660e0c65083410ce62c62596c0b91282012c249847b090e22f449f8bb1127a063451fc42709862fcc51f850294630b6c16f832501da28c438446af872211ec1c7444f96421c3422789370b4a124c45e82fb05d20bcc5b488dd122e23ec1d7829d03e6087c16d82df04c605dc19e444f96421abc1c98cd712762cb42278ca312852da61798b6911f5113e28b8b210d5e1c342b3856317c2174c66a8beb0a82122c1bb81a7089e22f449a868705d20aa448b4ca396421c344a3858519452da649d8b6899af22241c6846908fe22f417d82e905e6237448b88fb03e6)) (q (ReplayFast.packedGroup 6 0x1f02077c4e70d4a16f414e81db03b2074c243827100720e4c41889a71166269441d8341068a09cc13d8d7f041607bc6c188730f9a202457b85050a0603bc1eb8b589b07139c5f68709017218546c0841f010e0cec0838a4a9b03194c1d9837f87de0dfa6bfc4e70d4a0b7c16d8b8b01da041c57b8087145a0ce44378bed017130b627386a5090e09c42de83410f8220c42138c2d0e1a27640f989f314620ebc6bec6150ad130b66bd89d4906326d438689b08f83139c3528b870c4f3514436459783fe1aac4c8889f1356271c34b83410e1a09cc13d89cb0bfa2aac35a86a510b6218452c88130e0a1c1c27684ef0e4a01cc3e088311afa165c61686269afb1a5c28686210a620d946324ced884e2a5635484e7152a186c0f28a30996f15bc28685ef0d2233b40628cb69aef32b469b82f31aed33b62f78d61102e204c50c886119d932d62f78cb51ac12a5630d86a51a7e2a5439a80ed10de0b741928afe9af716f40f9821f075e15a40608d169af3219c43087330fce048c222808f06ce013a6bbc487120e09f4488848d0e1a242c48a834115b635d623d8d4c9ae71a54348890c9ae3139c35a8ad9128e21b44398119141e1f34369866108bd35b669b8d6d05d235be24389229adb32b469b848d08f635b41748d390e1a24c26b6cd6b1ad22dde34986b5019a2dda69cc2e91a7135ae17489249ad30ba44934039807200f410f4d67899235963488a709a6f34dc6b1c4871191358634885ef1abd35760ed8aab119d34de6568d371aba235a220c6d310c2204c2988441107d357e286856f0a5534de3868d369abb123423d88cd11960d0458e4ca7994e140a6adc9e1117535563498b76942328446aa8d369a8717bc35a8d429aab284424688cd195a1c3446b8341068a35546abc47b1195355635a86a51aad34c61798910942316f435882710442123423d827d090e015410d8d311aaa28426a8c0c516ed2b6e35286930d6a139c2608ad9128e21b408e89fd175928461a0834505e60ba45088d4d122a241c58e890a942328444e08959113626344d489b7124a1ad434984c103e6321c36b8a711376031442d886710c2138c27586a314b21dbc3f3870502b61114129862101160f8453d4a11807a284405c829f058603a405a8d5b1aa21ad44d38adb126135466a88d589ab700f44c9892715b707bc56d8a4a9ab31a946ac4a118d4a1b045088d59935626d46abc4e71a8d284636084271aa228444e54d518d4a35426aac70d137a26c44e38341068a0bcc17486a509ce24444968be3063a02e42618d538d82251a613cc27128d35462738d4f8986251a687cd0f0d61353617989089a871b4c3518d429a970bcc4824d3b85e634ea6a4c2f3104d351e26489469a8b283c5554d438c36216c5058d3e952b139c30d8d3f10461cd43e6886f152a117a6a0c29706660b4269fc50d0ade154a69ec2e9126134ee4f088f89a7309f44964d3784fa234a69ac34d0692112a699c3f70e420cac1848347049e022c3924d318b7a016602c82209a5f0c7419589489a57139c4df417182e2043a692c2a703ea0b7a4a7c6b50d46186c57c8a6b10b60d044a74d2389821b5a5f3c5170ace1594234884317ce0e321a9c2a706a5348617982f1116d346610d809b043932262fe835f019a1ad46444d1585e623320f1c03f05be11a468a8a79043a001c00881e29a230b7c67ac17719e92e860f985a7196634646888ba11a420b6c17086830076159c1c68d150926087c576810f0c92348a690c5a7174232cc0f9826f0abe159c01f838d1a2a124c10f8a790c9234922afccb303e6169c2af8d211a2e192410f4ba183e6169c67b856517420e34341849314f1344668c8d110b4e07cc003800d002234ac67b85651a2a145c0f1821c9a5707cc15482db05be03f40bb800d1a3234442d38cb317560304389870d160a27cc68a85670a2e34ac4668d2d85e6242a695cd2b121a242469489149a570bcc46588cf11ae34a627386911a4f062435a8b07899229c2060c2a905b609bc16f80c11a422c1c3174d1983e634645a1c2a9168534662d38d1f196607cc68c821f15da19240f98d210ace11a416f82e11a4b0a9467a8d2380ee0a32690c51d0c5d347e0f985a719ee1594234868305bd347628b81dd03aa346e1a985669a33169c65981f31a2e11a416f82e10d060a9c2b2835304de008c028821b0c920a3268bc03903e6169c5d58cf70ace19ec341851f05be0b6c61b817704de01440434d118b4e07cc5d5829d05be0b6c01d81771a22344c2348cf70ace09bc33d851f1466021c61b8b0500a227ca689c1f3053a0b7c01d85a714f2124c094838d1572159c0ec81d30cf630da688c1f3053a0b6c16f81770076169c5d581091a22087c68a8cf71a2633d268ac3af0719344e2d381f3053a0b7c01d8bab196603f408482db016a321c1608d11043e076c0dc80c102ee0c4419c831d0d0e021c2858059071a33dc51986150e260a7416d832505be03b468988d71396274c4e089870306139c3528709146221b4439866110221f3440484630a0a0e6c1ca852e9a271ad468987050cb61a944dc89b7119625ec2fe818d09922aac65b886110ca204c4048531073e141a689c86d10e6283c4048aab119e270c4dc818309ce2872688c29d03e60b6c16f8177160a098c05a82c1021232cc2d38a33067a) (ReplayFast.packedGroup 6 0x17443bc855906d306840f4415f8d460cbc3128704819713042738cdd1639028e03088b908f6232c273815f150e22ec37c848711921a6c05180cb11a61c346b788d6819716f454388bb06d6018445c815f090e232434d80a308f6232c21386f909ce0da40f988d10c3631fc436887313fa283c4048b650196235a1b5c683054e0aa441c836f16150da6352887914620b7c16d861b17ce2342051c47b090e23242de86f910f21acc35a86c10d7e235c05c870d054a028c0f982df17ce0b6a051c8d3054a232c21384e70d4a22fc43c8877118a23441c8861b14620824107826103d60da4051854906b2130c2218d0d0fc6104c2058a5919960cbc57f40a38a6e0a3405183b286d3231c34385450a860dac1b78605107210ec009415f8b7a11ec46584e70a46018445c88bf118a0e4c24386b111921a6c2138adb0fc6200442d8b6511ae1c3446989e113fe22ec6bd88d101961af435f871d0f7e130c223844301aa0da2065c5bd0d621c34469861b00c2278423d88cb09ce121c46488b913fe109c3528523072631fc43987cd15ee130c34d84470886057c06a80cb06d214ec07a4b658d362dd256dc47b090e23242de89eb1196139c35287ef14b22a1c57b88bb01da2b6c46b8b87064a0b7454982a910712b6e2de86b108f6232c38688d31af6302446880b915fe0a945a64a8780c227824f5c055083f0774110406188f6107c46580ef0b7a018446b848d119a139c3e189eb150e031446784871192109c34b8a958312130c6534a8783b627ac15f8a850d060a8c2a2802910711f0e0c488ac80c3107c0308d76859b1ad42f78b6480c3107c23d88cb00c2358c27386a50f8628b457b80ed163a0c941668a4b117527ae16382c103a6076463547c389821a4c27386b510c2201443786d30a0218d463f46af85422a1a20fc06108f603bc174841f0f861aba44ec6910bde29aa3e1c4871246123414e89ab031a2e844d787c3136a22b415f861b053a06e40ed89ad152a14342b785f30cc22fda3e1c5bd0d62123431986d10e311abe24389a8883f0184077841f15b62e8423d848d136e16f40c686af0f8627042608693053a22741c889bb1746321c0628aa10f661d7c401834713d60c9420182dd05b603b405a81eb02462084020802907652e8e0dc81db196e26e2357c29d05820afc01381b903a6076c41089b9016a1a5c2f98a4b17420c9435789ba8f870c7405c8ba10d820cac3e189ba947f033463d441f85d2018431980ef0b7a107c51f8d0f091a0c7449380b917420604360832b157b27143e1c7c3068d2abe3488cb4947f1234493829d17c60b040dc81d303b2076c42089c3030202d434b85f31742292c4e283250d5f33e46af441f80c2063431980ef0b7a107c68786af115b0c7405c8c09065628ea357c29d17c60b040ec84e70d4a10fc26180e90d5e02d432e8c26883f1a942738d55031a0ba449880cd09861abc281865d101a251c3b783250656055c05c813303171b2414f831d062d04760ec82c680c316f403086b08123076c55e406180c20244469870d11ad024603082e9091a02940c6809109ce1a942438831023a1c34496818b17c6076c6bf89ce83170c7405c86c10656353a08ec18d09ce0ba43528931023a19742618503128e200419287ef155e292a08ec18d09ce28fa052c9cb0e1a271a030c0910d4a03bc36886b51aa21a446ac8d7705d2123438c8927114225744c98991113e0a745d184870372074c0ec89ab1082109c2fe8aab0f16216c433886100c229643dd878d0fce091c08e8347064a292c16d8107041607bc1048087083e0654052411d8686062c08e81610e0e1c140b183dd04aa22b26bbc48d1199356634886b509ce35646b7c4c1163a35b61a18a709aab06346aa4d5989ce1a4435a8d63031a2c1a6a8c0911ab2233c24681db119a358c35a8d5111760cb458e4d518d2635446434d5981221a946ac81db091a121c4e189ad031a139c6aa4d5985d202443528ba3091a249c0c684e71ade355634984c10d5d2e8e35a8c87090e12340628ba3135634de2138c7b899e2efe3498bbe9747031435a86d10d4a06342738d551ab2132450e832514e2200452586610b2f1fbc5d1409188f603bc2de88cb137a2b6c246870d090e0a744db89c11352063435a8693098202444dc81db0586031436b8aa110c21ecc3af87e7068e1114192835914961524076864d02460104110409188f626f438689c1091a26dc26086930d6a063414e898d072607fc2cb82c3018a1b5c5388aa110c213ac3d9875f10061f9c1a38507088a0c941978367149603b40918091009d2b6e1748a1188f624922cbc1b90d221ad41c9848708f626dc4d4889b131a063426085fd155629c43c5886710ca13ac3dd8809068e141c197808d07b62d62077c39303fe28440dc8d37195a35b416484871aee074c0ec81db08f6123413e80ef136e26f44d489b91136263441083450e1a1a5c139827b014e270435a8aab098217f4538886110ca13ac3f388090e4a1cc43ac87db01f231ec6bc86770cd219cc22040ef891a076c24380ef1386273c4d683410e1a2b6c4e940ef872606e4243848d0b2e1a9427380ef0da220c41a28d7f8d2e30b626186af8a06200440187ef13fa2bdc08b8bac81df123438c85bd04e200e414e83930372121c2468597185a152c35780ef0682)))) (q (q (q (ReplayFast.packedGroup 6 0x13f2313c3d30d6a1c143348a3e89fb074c0f58d19183d131621c810908d512d60ec8c87004208821e9ca050e261c3403088c311ae233435a83d30c4e22e434a8b6110b621844328a590f961f9c4098809096a131427388cb10f211c446484fd0e0a1a8c5be88d10c8a347a27ec8c309ce232c23888c9098230ac27586950d6a22fc43b88c503fe185468f88d1163a057c31084fd0e6229ec19a873706b6035402683a50a9e0eaa5bec4c1171d2c7635a88c3117e21dc46288d10d46057c2388705119218842608c2b19e2141a43cc8c3118e21e42dc832506560b3405c82a505b60b745e181f303de0424582808711a220e42388051119208840dc81dd119e15cc2868b7c898b12d403088c3140a1c4c46683d316c22194404885b14b21c3446b86b5117e21dc4628d111a760c94195833106860cbc05c85030a0a0a94262840f05b629ec0f98b1c9a77344430a8d3a896b281438988cd07a62d8442d8a590e1a235c31388b90d2a1ad425a84e31a22185453883431a772b6438388cb0d46347c4684d118e121c0c192832b0d4602e44688c3f854a2d42615c40f187d2e3e2dc86690d46110c468835906be347c31588cf171e15025bfc40f0a092d865028713119a1c3446b862711721a54650472b8e56118a3cfc5730a1a2d82313c3d30592281438688d70d6a1c4c466887900c207fc35582af06061e743cf8c2b0c4e21b45078d5d190e2dfc34988c908e203740728a6d107130ae14e88c710f221dc462832518320b3452582db011207bc043810b020e125c41c8b3583b2039464346278e1a235c35a8713119a230c45f8879118a2b64465847111921a4c26086d710c21f9c3138c87018a2cd42228b711856233c1ad866916521db43828b1d8c422342313c29d03a607640ed8839119e042440d82df03e623421e9ca050e1a235c35a8713119a018446188bf10f221dc2dc865111760cb435383d311a22ca446786910c4e232458e835f09821b5c5a388610f2e21b43f38813170e1c14221844509d61854339842b018a17f429881b9037e073c161871f0d060a7c3ab8565017203dc0f28d408c4f1ad423888cb0c4e2b62594c5b903b62fac28b864d0c8a18242a282210ac600941c6847106f50f4e45d86a7065a281438688d70ca21ad438988cd00c2230c2dc854b1652233c0ed8cdd07a611c446584e715b20e0c4368873141e1f3422e866116fd0f4e2a588bb0d4e0cb435a88c90d26130436b885b14b22e1c382815f09c613ac31083d299bb088410e82870c9a2b7c0fe43d383b616e41e98ccb8042009451382c287a722fc43b88c50b72017404480791a3229ec0fe83d306f6285a594c0611176281438688d70d6a1c4c46688c30ae6332c4658471119217f45944ccb8a1a15cc353832d09ce2b641c1887310e21f343b98463196f0b3c2aa4bdd97ba14ba65ac88505d221e2656c8c705d22482651c4e7194532561c1835f0d2e15cc2868c94983f307c10e4ca789ce0ba40c68929115a34f435a8d66992b31ac2aa4c9185be05dc16d4c6b903a208c4fe87cd1506045c5cc4aff95fe21e2616c38f160a042c5e1817908d5309e6a588c68ca334ec6ad442385d224a21f5cb0b0db2032c69685370ba21ad41af84c10ae61b6a050c6510cae0fac050842297ff0ba44954bfb88c21f343a74bf785d2248a5f3c43d0d0d2f763e6881696d706342068b6a9747033464f46db8db621843f3881319212e6e2c2835f0fce204c67382b5167d2d0634b8b4096531a442608b2916812dd621a8b650d0a0b0a5b2c1d303b20d52537c4c9031229ba5b1c2d708d52d1e4fe8a0f17352ca640a80ee96170bcc48a4aff801a00140078d4895b700ec01e82de95ab0b1c35782bf0d060a8c2a2802910512a1e41a866d17f529be2838a6f01dd27fe10d8d190519206e2b9850d06be1f9c4098b350a5e1efe06286dd83720b0a36cc2f3120114ee2f78c951ac113a610d8023043d11961538b62859b0a9c5944213886a02d422c40ef8dba197436c40a3903618fa030c0a30a760184077848d121611ec48484e70cca19742438907031a30b2077c0a300c234ec05180611aea028c16680610a76063444080ef195a121c2e887bf0b7a116c35284e7084e2ddc48a870d122227fc48684650a6e0e4430d8c7f10ea21cc3dd87cd10122bdc28280ed080613a410782130762289c51844e9950e22041d984e915aa0b72543c05506de0eca4ffc06101460b3424385d109ce1a940c68d7e8a770bcc051446583e6145c232853a93c307cc16f47bf8f7e2ddc6ba47bf85e611ec6a684e7122a06343868d7b122214dc30d8bff18fd1c7643a87bb065606341a341718bee2be205ec0bd02e1174617989068a6f0bcc487441383e6159468882da859b028c030848d1a59078e351861b0bde15bc166863f064a20cc16d8a0b03ca34fa065c2f31219028e6bb80610146233c06588d30826121c46481e30d8202e4152847b119633b45d088d083c7234c45c88cf0d3214dc46881f3090e23242de847b1196139c213853b0c2a15942b4868303c514ee3528a3117ba1a0c5a34537890e2324351850d0c3611ec465842718fe33b4436843b851e1d32209c0611ab5032e0658b4b11ad032e24388c90982018445c80a3119e1a6435a86d710ca20240658d5686d714343518a0b0d6a29ec39285e90c42) (ReplayFast.packedGroup 6 0x14a436d80c70a22132c4fc43d385d202f40dc81d303b620a42118d390b0a17cc0908d690e1e34f4555886110262cfc1d2c48317ed048605e84f916d61c6419580b917ea0c7451c8bf6817b0ba4496405180c216e4502870d0e260f4c0288651196a28dc69e8d69017a2fdc08d8c890845046e2dc81db1652337466585b900ba01e468c81fd0a36285c2a1860906f502f635a84711ad6139c0c184c9017a076c6b28422817b30c44018a0f0992060c05e8a7101de1a0c34885e1058623fc21140bd830613246188803141e29c407786910bc2150c211405187a62814389870d0b72018402883e915fe34b46a68b0b0db20e345bb84e70ba2050405e8457023635240138021044219342a48d73099213f436786270a6d046e35a84e7055202d416e832515b203ce4398809186102f602883e915fe05041e98a050e1a2c2c03086d90e2634b46a68b770ba2139c35285b9017a2e8429b838301e60794104811b1a9210d4090845d08c6198426484fc82430e0c5bb85d10d6a139c35287f50fde28b43b88773100221bc63f86150286032c090845909620634281412186b214fc32984030a0a04841d241438ae625ca08dc0f303ca01841e983e90db201446a68a050e1a2c2c3898d2d16ee174405e8ba10a6e0e0c27386a50b7207746b980cb023615cc28684b10aaa13f45d240f380c20f4c1f486d900a235345028aff0e1a2c2c3898d2d16ee17440a080bd174214dc1c186b509ce1a942dc8143055235240ee8cef1ae612c427e80f28287139c35282df05b603b41928463145e2b6205ec05107d22bfc0a08061071a0f4c50285b9020e02f429b414180221192083c1f30ad2192410d40bd87d20f4c1f58d49140a1c3458580610db21c4c69680511a9a2ddc2e884e715fe309c2dc854b070602f46b980cb0ae62aec30a8737086a0aa422c837d07de0f9c1e1865309ba2c14083814114a102f61e983e9140a1c3458587131a5a01446a68b770ba20fac6a4843515fe309c2dc845308b20dc405e85430992129a05ec435055219ec28c8013017a294416e8143028a335205ec0bd020e13dc25744a78552139c35284a688a70aa42dc870d16161c4c6968b770ba2139c35284b108a61524253c5e11ae20c9416e80ed08c61fc450780ee87d70f4c1f48a050e1a2c2c3898d2d00a235345bb85d10d4a309c2dc887911220ddc5868549064619ec34086830a3217843048459001606bc25884a706320fac6b8489187a60fa42dc805100c22bfc1c68a050e1a2c2c36c87131a5a35345bb85d1000e1b3c29b84e70d4a35cc065811b0e6f12c439b487987a60fa42dc805100c22bfc1c68a050e1a2c2c36c87131a5a35345bb85d1000e1b3c29b84e719de00ac10d84b10c9a15246b9873789fa189a367c1f31a2e0872313c6b509ce1a941c180f381e6118a27ec6b5023229c208dcd4d15fe33bc0f281f30a6e0e0c2b9850d0aaa208c3c787cd08ba118c212811b16b50fa602883d3140a1c4c2dc806109fa125c59a829d0e261c34313883b01ba28e41f48c868c4f0a74389870d0c4e321c16083e983b60fa226ec4dd0e6e1b3c5228c368e6f0f141e6837d086a116226ec6810a4211641e2837c87d32b6c2dc8ba106421cdc21a889107d211641be83c507de0f9c43c43e987d21372448c3cf0d9a281c51543e9878a217c1f48879940e1a1c18882db03de082431886528e6f0d441e083cb06aa137422c462781ba344c41088410fee060435a880b0d4a139c2648c310706172653888010cc21fbc22e405187a62814389870d0b7218cc030847100a220c44d588991316174435a818d053a13f42e4884702120b7c16e81f3064a0e3c4d784c50d46137c6a3405187a62814389870d0b7218cc0308051014a2c2c45a89a709fa0a740c685c9107610e408482df05ba07cc192838f13b2131435184df02ea030c06284c3128e19743378a948b930a742dc81d9096a2f8c5828bc306760c82028c5b908e20f4c50287130e1a01843138325059a17246138aff0e6e0b7402881091a911cde15283eb865602e2028c3250d260b6c5e181f303de2c1404380510442077406585fd07d517263138325059a1ad450287130b72018414e8a4b15b60b6c5e1810903e61cdc44885c9132621e442045c9853a2b6c2dc85c909820a7456d86930b72076425a8c870c9a2c1401486d70a92218440d899691230a7456d85b912ee1fdc43ccb050969189e35a869307a6281438985b900c2189c44886d912fa0a74260818d09fa21e43fb810905be07cc1c78981098a1a8c26f89468c4f133c3134ad38872042416f82dd018607bc454c1730679189e5028713115201841e98d2d0b7213f445086b50d261b5c42d8a590c4e185468f838f138a1a8c38384df098a21040c0887891531ad434984c115a61ad43498a050e26018431386151a3e22a400682a9087204241c7846b09be05d438380c30cd22bae0628a94915316e426086270c2a347c1fc83d30d6a018439b86a30c4a188438388a9054e07ac64884fd001e1a4c6138b0504360754065835f0ae617f436d48a989821ad434985b911520bcc0c688fd10fe2f64671850691530a7456d84c10d26063443c85c989821a4c1ab83510dae218440d85c90ff921e625a827115d51cde1e985b900c214dc4cd88a9053a13f451f880b084a30b425a44fd853a)) (q (ReplayFast.packedGroup 6 0x338e5a589a299ab0bd426e89048367267c04283c9077e269c6718231035e184c00481b3035206d467e89a305fa239c2d782f505fe241446382c30c2e038c66a4cfd8792021411881af0352088c67e89051a26239c0d98a85061e0b9c16d89209a2716ac688c21b0c9a1be267ec5ab0bc21a5467e864d15f2219c3c681c30436239a0e1c2770386091a67ec08500f62a44502828a99f70b8c4904cf1943e25da677c0d901be1f5a673c8e719ce33a6173892099cf0f1c1e483bf17c6099a671c085079208ca52fc51b14bd2a260ea860e85df186c54482ef12152a2630d887905df09f41774843939a210c4e142ef8be60bbc2b78a8899bb07542d989fe94bf075452f4cd586f61512665c471090e0e3265acc9109ee021a653c48d08ee0e32651cb3f0b0a204c41b840d0c79327e46d82eb11e932563498691135928f651e8d5e992721bc59c4c8f83ea0b6a644c86d0e0931c6352890898d70bc417388f898c31b2c3174c5b84ca18ba62cc61b1139312e4e889db0bde277a620c4ed0e0d30b62068b40983f23b414089c698271ad456c4bff8c662fd42c288ee97fb04844ec496391da238c475896311e12fd65fa85870b2625fa5fac9cf0b1a260a5f4c5ef0a652f8623f849307190fc637983f10de92dee0248b7a92c7048447940c7818e258a5c0c8370c7d134634b835f09a1215e1bb88568d3311645c085ad0d312f664fb8aaa97971a442fe81c50f152ee62d58c130a812ed6137865497470a8463043ed8a8e150c1f68c5a973718042a140f98e8e1d6c07c4b8f85f623a2545c4c90312139c4a34a6d99220b6c0db8269067928d6304860118b11a66340854085070a0c51a44d1838a2a2a1c3c6a91929071e00684d0801f003c53641678d32071a049c4c10d261ad436b885b14b231fc3f784270d4a139c22e88610fce110c4328809176a2b6412d8af702ce0fe401985030a02024c39287bd070e0f5439887db0c36105242cc34910b111063498440866b34d419a4a318d4a28c240dc69710352df62d78cdc96cf1a8c6744a358b2628d2545c5931515129e32f84a696c30fdc5ec4b5f8d4a328a5adc69719cd2d3e34c8b9a968f0fe467e4b418d222d9a596c3f717711b0e34b8c9284db1a4413644a38d86128a113c3f7044d14ee348853a96531a4c5a34b238d22350a58ec56f17452c460048b2c885b1afc2164aa18d262a82536c01114d92c262bc8c9e960307fc6204741830e1d02546cadb15191b6636c8b2295ff167c68e4141801e050256ac56f16bd069614c81a48c4f191c3134a798ae62d024f5c5b513d529163538d40804b044c0124a378a2e2d3a1c4c03707111f164d187c4944f2f2c4a447cf8d9633ea01fc03f0f9d0e4601f8390871f00fc1c749498172252250dc50d0d2e109c1c1835f0aaa033e067844889f713ec2214a0780a62c4c130c22104c207f24b9c0df116b07641614899901e14ba448c449111b0ad4297487992020484484484392fe04844dc48358a1a15cc29542f985e60be23e8c2a910551cde4eb871d83e614d217cc2f90db70bfc48946d98b6a2c42367c36d0b6a2c0229ac59f0a69192630286f285f30bcc17c45d38e6a13f64378be4894f142c3398a1b0a890b5634282d508d50fa656d8a7887a7145c2b18be1078a174c5f4438d807e0e321bacd1900ba087217cc2fb05f20e4c1ba86330226236425383d30ada15e42c28471121e24340f985171a3e2c8c0608d1d07d10f4e1e9890d02260dd417c82fb11b2129c20684710306241a27bc2a503de0ce416d44a791020e4c3198909071a048448785a703e615a42b380c10d0629e21e9c2fb11b2220417c839306ea16cc1e98909071a04843e8890e87a70dd417d88d905f210341c9863308e2241c1e9865d0cde13dc25385370c36331c5fe883489ef178427b43d388e2241c17c83d309ef09f45fa44a78b66129a1e9c37505f623642d982f9072618cc2f083d30a6e129e0f98d1f0a2e2c2459180c11a350f4e2388907031a0be420683d30c3620044038a590eea2ce41a0864087cf282c62582da85f30be41d2c3a505f623621d2c1131a410be608980610db10bbe34c81cd0be6357a172c2ef05ca0be449742ef92260bbc47c43758226194205ec8430ac500960288061146e02f40128cb317fe1be421183751ad210340908d6b08e2060c5fb43758af21a8c23b8d6b16be0e0c1d2869706be31aa090c5790c362aea012c651196a01440308121001207641f384230b6613dc253871909fa0b0c3418545164600941ba847704420e3413081fd0ac6150c313c5d30c2113f6004802119ae00a4110854504c2145c0fe44a78dd6129a27bc5b303b20b1c15f8029144d129e0ec8b8d0a921a0c01482c287cf194409081d900a202f40308a370a460f9c69e870f1ad210340c18bf708e203946b582c71a72329a0c1c183098629f4232c0cd16750f9e51b80bd0da20f9c38c43d38986141a090c0510ca2018405e8a3705d20f4c23287191ad2129c21185851a7217cc5b58121065620a405c84dd863a1aba253c2e9017a16cc56a86eb063a2fac69c80b917fe1c746194465946e1c3c69e83e708460e942d98a37087e1a4c1f48bff08a715e41f5c5f7129d0fa628b888c87cf1ad417489191106247c2c285ef0d222be443087e71026120c5fb8b3f06be339c00d8c8f18e2) (ReplayFast.packedGroup 6 0x22560ff8ce907920efc03d86330c1e0214041829d17c60b0401381e10352069c16d833d0d920c6458b86f68dcf109c2738a948a77009c29d8167150a192e0fd8d1a8a7706e403d83fd0802265c0f0853b034e06b460d453f81be0b1a145c53f051616c6248899285170a2c67444678d260d7c2f7844315ce1b4a145c28b131e11fc29f428b85e2241414e86b100f6119c4bb84870b621694145898a88cf01ec090899b02ce265c29f848b08ce1a5c4c5453f85f6231a233c07b0242266c0b38997081a139c245898b084e0d7c1fdc4c31a190a2e4cb8ced1335099e30d81b38bee29aa0b3c59b0a7d02fe076846280f706cc4cf81670b7201ec13389a680f706cc05f899f010a01ec1fd84010e1a0a2c32a4267933e06cc0b385b911ce119c4cb85a1133614342b686b504d9059e0d9899f08020fec05f864f0e26264c38689a704ce059c473446780f602fc4cf83fb080206cc2d58653010a0a2c4cf81b308020fec05f85ab0c9e1c344d387131326059e0b380508367268c0d9868d0d161a3c4c58997120a0bfc17e82eb118e239c49080e3062f076c643421583b61b8a0d9c9a31a2206cc4d3840107f602fc4cf82150ca6268c042807b062e1a74242848f051625dc05f899f077e0bac17a8921120a119c14e899b0afa046c4cb81db0586152406f837a88cf07cc68b4317836610041fd80bf133e085438b864e842f03f416f41b388020fec05f899f042a193c32989a30e22085c17e82eb05ea0bfc4738921120a231c14e82bf05821abc0ec81b2858b0a741604217932609c4042808305d60bd417f8921120a231c14e831d12760cf41958189068e1ec452c8c09165e263a10ac9a3017e267c042808307f6100423389a7042e1c4432a82fd05d60bd417f88e7124224144638215053a0b0c15f80d901be0c743eb833d059909fe14f808501060f2418a831704622c5c0d482c4842f267c4d18217132e16bc68e4217933e268c34e82f5120a264c2b682fd05d60bfc4738921118e16ec4bb86ad109627f410b80c501c62cec4c54217853a020c03d82c303a6076410b819704fd184e18e82c088cf268c4cf869d0ada0bf447385af0236265a1e3ca470d5909fe5d487d682372f6435640bf8236268c17e80be823702fc4cf83c70792046c4cb8967146a16ac0ff808500f60a2c54887131326099e17d88c702cf122c23f898b0126263a08dc0bf03fe059c4cf83c7010a020c1e483bf0a46184c08d85a119d2070c14e826704fe1b9c19e8a4b05b607ec00881b1034e1a1c161846708a210f213fc29d0a4607fc042808317c60b0401381e1034e34d2133c6c9063a2ecc6718318838707fc1e383c9077e099a08dc52307920efc309870d03fe021403d81c2820f09fc1a340bf91ce046c4d18107017e33f2083c3c707921a243458967134d02fe4cf80bf0236268c44a864b0c9a17841e383c9020e269c30389670dd61a745be83fd07f6100417f82eb118e24840f9829d13360afc1608cf1041607640718d8096fb212c40882eb124207cc69d8afd1335041e325864d0bc20f241df86d10c2633040ed89a30d3a2df44bb81db07fa1ab42be82eb020d2df6110805b1a21041e4cd8107124122564cf80bf0236268c44a89970b5e2a4410482f505fe0bac48288c712420a740f58cef058522561e483bf0a46184c67e8b7d03ca0ff41ff856d0b4616ec106899b12ee0bac34f8921053a07ac16180c5112a1f5c06e84c51316286c4c74b7d952208245be8b9387fa02142008683053a0a842b181fc96fb021404182bf05860c7419e82eb124207ac16e8a17816a1f5c44ac0df1a2112d61758920836703643eb411b817e267c08d8b4b134d046e1e483bf0da2184c2dc853f112a02140d9890503b612d40fe82a1142e0b0c0ed86f916fa115c1d8812d023514fe1fe8401172512d60ed85b90df207ac3268713044212d44c9853f0fad06ce1e483bf0da2184c2dc86f90c9a1c4c4c981b30442310c171892103d61f5c0298050988733ec29fc00707fa01ec1ff84c5131e024c4c58487091601720d9c5e10d2a2be442d8a590fde0ff41fd83ff034e082c0ee853f05c61f5c1d9892112ee07cc26282a91336263c35184e718260e0c1928c4308c502fe2f0899f07920efc05f89a70c2606cc0ea81db03ba1f5c48286951a72268c37c871313262be442d8a5905c624845a182a9131e0b6c1928c129a73076c67ec2f5120906ce1e483bf0c2616bc67e89050366268c10e82eb12420a7416f82c3024a344617f88c6836706cc5024cfd87920efc30985af05ea34444d141b38c9a086a05fc99f02ce06cc05f89211696339e17589a2817f34e4042808319fa241419e82e1059a0b6c05f87d719ce193432584e899fb0a7416086af057e0b7c0138cfc9a7706e40e68be3120934e604280830dd6339c4828a0513460bac490829d1a6b0cf416d4d1b85be33f605a87d6836733f40d94ce3962e0b020d9cd1b120a0a7c15f81d30366338a68dcce70e1a06d267ec6eb063a2414673ca05036b0bd44d141b38d920bd4482829f06320afc0ec87d7016e0b020b3c99f078e02141e482230366259c1198231035e06a40da8cfd02cd1e2617e89a283870a2c548416791ce178468d899b19ce0c7448281670f12070a68ec2fd11cd346e1fe84010ad5345e2d18baa9a270c7415f4cfd99aa))) (q (q (ReplayFast.packedGroup 6 0xb7c16d80fd04de157a4c9c99313f70bc447a49a78f4a2bc24d1c3811af9267e069844893371a94465499798fa20ba4c9cd2108fe1a9417888ea931f1a8c35289ba93171a8c46845658b2a2f14415403f8ad600fc2b249778c0a151a4b3c68303e6159c274835292770eb422c49218b3e145c58688ff0d0d241648289cf0b12260a482c58f0b0625fa47fc1f306a614d2473c1ef010d231e21c868686a70aa41a947d186b22b021b8c37706e20f44009801506a11f3e0fa83e88b2b0a9c3e845918b2a16444c147638cca196c3b14795807600f4170472d938629e44e2460f83ca0c9417045bd827a29ea2bac57511c615cc47845758b1a15d44c0407b80f632d20ccc07b033112d603d8b04801701ec005401380f6004a0e3c07b038d005603d8014889f01ec547440180f62b2a16cc07b05b10ffe03d8a8c87fb01ec4fd43fb80f628821e4c07b1465021e03d8086877f2bfc58f428b8b3e0a2a19fc4d509b61f12168c1f31686347c2d382a509ee157c0e1428b8a2e2bfc36c837484ff169c2cd88ee8387334416f41b5861625220b3c9df139611dc4e040f18a060f5c2824085854a0b7a041c9d70b72275203dc07b0106268c35186a713360a2c49040838d3a01ee03d80850106268c078898b0d1a1ab45de858f133625dc39684b481e3020c4d1807b010a070c07888c708e612244c78977170a163c4cb86ad0d1e24140ed80e305860bac47340f181060bfc4d140838106264c0788483131503c60da89a70106264c38781c31966266c13f8083132603c40da8b83134d03c624888c7038601ec2d985bd132e2c744bb408384fe01ec27382d11336059c4cb8083118e124c2458977131610341af84270d2e0fea041c2d113360a2c490827f01e20b444cd828b12420cb40e183fd080233dc0f2827f067e020c522893a867f139c22742d184fe070c03d812112ee124c030427f931e11fc4c7827f00f611ec4bb82d10c3615e40da89a70e1e264c23d8977118e11c44c58b6900f50b464cd828b195909fe4638477132611ec4bb807b081a11c44c581c30df2060c4cb40858c1e268c168893b07fe266c1458083924206d41df87cf134e0214041833f05c6241418e83c904fe1bda35dc35b08850ffe30789a307fe11fc4c7849100f6264c090849312ed0ffe30789a300f6186c0da89a710a21dd40e188c707fe1c3c4c986bb00c225da35dc07b0af2103466343ff8c1e268c03d884b13fa212450581c30df21ac44cb85bd16ba25dc1c1898f08e211dc4c5846513250b4630789a30d82212452c8795038601ec1fe83ff08020cac619870713360a2c67b85a7124207942b1829705a21a0465680ed08d612444c784e71325183e17a890511fe1aec25a43c9836a269c18e829f00f618cc0e183c9077e183a35dc1b5134e01ec31981c307920efc14e86bb12761f3c18e86f70c1f0afc0ed860e8d77212452c83050d7523fe17a89051092296447f82eb12421aee49d807b010a020c619833d0d76266a47fc1b5134e0c7414f83bf0f9e070c0428083079233541608231162e0c62473c29d124122563bc8c188e5b070c2d4872c8faf0d641d94789854a2cba391c1d90a7d1aee0e183fd080207cc16d86830ad5169656a8a0d14f106d603d827d0d76265c0da899b03c715bc62c41b5836a1c8c4d181e303860ff42008cf703da16946778cac8e47078c25a46bb8da2070c35d81e3036a076c0b381c30b6601ec319808507920efc30889ff14be07f235dcce703c624820e1c1c311cd16960f18921036a16944cb8ce70386239c0ed85b305861a0c15082a317261b643eb45a58b4a24ec35d81e3124201ec36881c311ce18cc34885ef0daa216c52c82eb134630cc4cd8cb30e32124465645b18b4e158a2d2c6b5036a0a7c0e188e70b4a1f944cb45a580f61a440f18921065a0bac4af8cad134606242d841e3836a01ec0e188e7053a1c8c161827d0bee076c4cb86911556078c430899b10261692391c6d100f618cc391856d0e5a266c2bb85791346343c4bb472d8386239c0f98baa8e47070c47381b5053a0ff42008723133607cc145856b05be268c28f8a168e4701ec0e188e7036a0f241df85f704fa1b443198611053a186c0f18a6b132e1a2434981db1346262c2d988fe836709f40d9464b867a0b822d2c29d0386239c1fe840103e62eac2bdc56b0ada142c36e852a8a7702ac39141b5920a06d42bd43a1870611720dac1b5127601ec1d08c32836b241403d86d10386239c31985a5065a248415281b513360bd461383410a76268a2d2c9050d6a01ec1d08b390af7266c67d81b5851606d21d0c6b5120a1a5403d86d10386239c319886d141e1b5417a8c270bde0e844d1453b83c60e864cb86f909221c62145c1c311ce07cc2d38baa83871e240e1828b00f60a0429d83a1133615ec4d3870f063a264c49d81890b0f0cac51d8be48af701ec1d0899b0af60a042fb82fb118e122c4c584cf01de1cb443142678af60a0413343a182ce265c29d807b05020a2c1d089a70e1e264c0c488ad131e11c44c584d108f625da1d0c167132e071403d85f30b0e0a041fe84010d221ad436a826d1916219c430850b0f06204c2b585630a6607942d28207074225da29dc1ff0c96269c6748085053a2f8c35a853b0581192e0ff8085112a059c674829d17c62a1416081df0c95) (ReplayFast.packedGroup 6 0x32e614e8adb063a1b241628cad81b2037c61b4b7f98e223da55ccc09128528ce344868b0586274c0eb81df107514d638287090d6a139c4e0400589a2001401cc2f51215001665681f309a233240c48ab911f61b0419580051212139c604894710ea130c3dd8907068e1224138838d0a6a24442d1803918b100160c481f3020a11cc23e8b4305be3494483890111fe209c34684c3121a00142c48a330d5a168c429891110122d2255cc1f3054a021456d8c91020a04a454889091222139c29a84890b52241c55c821f0d1a2dfc65c88490d5914d64848901071a2c8429a8805121a291c5c24cc985ea134265cc1f3054a021456d8c9101fa12d457f89110b0624325bfc4e70fde29646238c0901da021447d4187830e2dfa656ca8b09a132560be81850e49307e2738cc895f70fd457d4b55806600dc5cc889a92972704604894a95d330544244a8b85ea0bf446c459582fe140a268c595053a13440f98a0d164a03f40938597978a0b0a268c595053a13444e481890b2e1d5452d84e70986140c40087ef14b22bdc60480ed12922c9416e81f5064a2b04609861313bd165e2ca84d11392062447a829d15d226cc23980e3058226fc2738a3b13be1ad42648a711516287433083251002165c16e4a3b9a5e0c744a4827714763022574c9c9031223d414e843f098612540828b2505ba07dc0fa832515820b041618023067a0c744ef86b50d261b5c13b8ae8804701dc0b781310046017a560c0d901be20aa4fdcb4916aa2032268c4d10b421ac44a9848b17c2124c23f89fb136e25f44d589cb084e1ad434984cf0dae21843f3844306b20d7c4e1851715822e56322856293f72f844a9848b08fe27ec5ca89a9136a139c0c486b5099232545384b95892611fc594889b131a25644758b9512f52ca627384270126261c4e9818909861a5c1af8ccf0a0527ee2d086b1151e254c14e8adb0a2e158c30a864517d62b040ef835906a203f4525832513f626a44da8ac38d6a2a2a4fdc9fb1382130c35a8b29191127ee27380930e1223dc43a818904ee2d52268c49317c2122c1e9847f053a13444db897d1356270c4e38c1f084e27ec64382c103722b0c4e586b508cf133c2334ac386be1a5c18e80b90656053e2f989571032205c3dd878d14320d1c125814f089127ee06c80df024e21040fa8b2489a3122c249847f053a1344176897b12f2238c4c184e7084e06242618281152a140c06288030582283c456882f130d13462498be109160f4c23f84d1135223a44d889ad09ce2fd4140840d03122c844038775158513462498be109160f4c23f8cad09a227ec44d898d12b223ac5cac9c113721ad40e444d1853a0b0418e80b906562e540768a2f11d626f426889b8945f139c5f68a2f15ed2e5614e82c1063a321c5928a4b03ee07d419e81e102de2e52656c47f053a2b6c06c80df024e2c9452581f5064a30dc3fe88210d661a5c26184e718862b6262dc8150a6527ee04988f713ba13444e9459593f607cc50688b1139216542398489137e0e344c284e718b2276c0c48b2110021fbc52c8c0912920a9404282db01da0c9465c4c5983e6168c2b3868305be32440948a908b2b28344e489130b2a309e3aa84e7184d165650689c91366130c0c488b103e6261424a810505be165447f8a3313a2168c59e89db17b31f9c4028b488a3b159c2b4851d18b528360f98be10b4e28324fdcbd913f6124c5f0848b195a242c484890709ce0624261850310021fbc52c8af7181203b447d82a505ba0c946098c58995b32b4668c2f111d9331e35a8d369983139c65ac1890d29306e56489c1183626d2656c48b05e2322a651c9b91837139c60d4c8b91d623a463ec4e70d36306a638c8eb012623a262cc9071202236448a895312220f4c268890c84f30d7c13c4c43884e21b443989fd0f9a337a1e9c59b07a527ee4fd89128d2b1ad4264869514e1309e48989b3158e306e2138b5c97b311fc47a847f05e2244a5e8c607146d05d621c8109018605d42624bc583a607644154bb383e60a7428f81d314d92c7635782c1163a0afa547c51f151d2eae35289a88f9f00443e74ba98d4a25ea5c9c0dd01ca30da5c1c2fb11d52df61278c7096d30e9c57a804c91ff1a0c0f98a2111fd2d760698a94958b136c00580151589093e34e824e86a707cc519853506a60b7a58fc1f305c12c76013882a962f1a944de4b058d462762565c6a513812b160098838953b199432d8d22952312d44f94a8f83ea159a3b1c1eb158919ae3358762951b01e40cb424f849e2a34353892e951b264c179847f0bc527be334865b13dd297e35186a71255264e35386a51249178e35388ba849f0bcc4c985e312da22bc45888d50d461a944eb89bf03e6041416f808505c21a0c3428595129211f4029898508e626cc51089d1146615b42d189db049e11e44e4424f86be0c94334865b081a093c0dc821904c6113c19e813102f20314235844907021fa43b883a2849f10341af86670cb6093c2978615102e15ac3c78bd09467014c0f982e105be259c66b844f026128862cf86d8942f2e844c7466b86be2a722f1c2f3142e11fc1798ba11315093e206858506be199c332866b0cb6328c29785f10bc6203c40b88130f4a29643c7883706121c241d58641049e023c1134a17931e169c0f9899b17c228362b385690d06)) (q (ReplayFast.packedGroup 6 0x14c017893506563352100c6970401063e0c78335109a11fc24589b71356174c4e586b51122321c509c0c51a6d224619a85d313961ad40c7884d000a11fc4db849312fa122c4d584cf03721a4c21389c5070623b42c086d70356216c4e187ef03ae2e640768bee8ba72134355818f0a0225241958335112200144e2847f136e124c4be838311da160424589ab1426197c34b89c316fe036406f8127057a21045928b1103ca16ac2aa85d3138d2dfe5bf8c8694270cd4476818f109a09dc355850112920cac36086d1000a271423f89b7092625f41c18581091626ac63884bb099a284c64380c501b2037c093884114962c940f2826b14360cf44e1815d162216ac4e3861b16ce16dc2f3828318c9284e4e2838311da16040dc8a1310e61f345cc80ed14962fe45924a1386561b0444f895d132230cc0af87070e0a271c05284ef0c42314c53d89c3030a14341af8347142614ba638c84d0d56063c28089490da20cd423f89b7091626ac21388ed000a2714249897d0b0231c40628127088e2c943f181e514b2286c61989c3138e02946294c7191da25f42c08c87037206ac4e18b7f83be075c42080fd14962c941358ce6835714341af81ab0a5d22465f182c501b2037c0938cef1081213619a88ed05fa272229ac4cf105d0cd60c78005066a23c429a88f508fe124c24588eb11c623a4273842707061174516886f181225242808b7e8a6b001419a88f1031e14d447484730912038c4758b9f11c60b1427383830b92302446e831d11ee1ad43448b068b9321cc43787cd148e117433086ac8a6b0cd421f868d0a6a23dc2608c71000a11f45cf884d0d5914d63468335031e0624261853511d6139c2138503152a20040628a59058a302418e88dc8a6b0cd40c7818910f6237c472800511e20a74082847d0a022c9416e8b9f11c6237413586ad0d8207ec19e884910aa214c0cd8cc914b21dbc40480c511210cd60c78005066a1aac23f8493091614d46718cfb12f226bc273838319fa26d435a85c899fb062451dc277115914d62498a3b0a6a139c04989d9130e2cce1c187f38312130c3f98c1e8a6b28ec249847f053a270444d8959137625ec35a869309821604417885b10ca282c52c880902be062450e850716c2144c31085351666154a51dc6ab0a022524360832b1476139c644c1891a9d28ee355850112920cac360849308fe226c4ac89bb12f60624261894704ee0d1c3d887b914b220240af87050a0e18845b04335831e001419a8a3b1912139c17e89d713be296c35a8985070617260c484c90b922872644c335191128ee64482fd1366038c0c48a3b058933ee14e82c1057e036406f80e3024e211c677c1a71649322617e89bf08e626ca19acc89066a0bf4668c09313bd0cd6644818f053a001417e89a1115e275c4ef89bf0eaa1ad434984c1020a261459282dd04d60c9441781fb10b6218443281a714b21f9c404815f170e1c1461582c309d6188406283349913063c14e800505fa06242618c8909ce109c51d82c1057e03145608a9503ae32e634b89d0991306244eb88af12da268414e89bf0eaa04144c28501164a0b744a4826b064a1b0419e81fb1992066c0628277068e1ec43d987b914b21da4404889182be30ac5014501853a0c7416082bf024e2c940d38cb8831f063c668890a86e7144c310874d1911063e5458005031e244c48788d908fe124c2458909120221e448384e7084e0e0c488845d06e6314c386809312290dce4838ab1121a08061af8200831f2a2c4488cef19f611fc2458ce3198226d20bfc6b509ce20bc538837310ca05fc0c7880914f610142804cfb9366277c2398cc1137d33be21f82f111ea23dc23f8c7099d3024c4ec48919516001417888f511e211fc249848b11d6258c47188e909ce109c1c1870d18a61a6c22e86b111de1fc42b6850d06be27f4408889096bb1a6c5ae4ce3937e122c4d44cdb99b6306266ac853101230ac4248a590a061404383870902fe10143128cc298e700cc01b846294670bd448444d185ea209a002c005053a2b6c26881f3164a0b6c648810501fa049c0948a91146600fc137862f19aa074c6394cd583e62c940938c869467147c45a8356945f07cc59280fd020a0a7464882db15b60b14161831d03a6076419e835704de00fa2c5c68b0b161ab2268c4d119c6134466a8005146628bc17e88f711d61ad43448cdf89ce2c1e0c48b06945f337c0768127058a0c7417e88eb11ba139c6048189065628bc43988e90f9a2024244846308be1414471866107361ab266fc29d164a0b7469281f7064a32e417e88eb11ba139c0c486c1128e130c474848919bd28ce2688cd5000a0a744258a0f19d233bc07e812714660bf465088f699e3139c6234cef89a2001466a8ce91092296414e82dd064a33bc47b8c1311d533be17e84d099d3212452c8cef024e0b1418e8ce899df212452c8d25197233a617e88eb1812237266ac005020a2c940fb8d2508fa11cc2688cd519c70bf44764cd5853a041416e83250d56338c66a8ce70e2e0bf447b88e911c61ad434484c303121ab436b856d0b1e216c433886511e629643dd88090e0a0d1c2838615148309c45204ce7853a0b7465c8cc90679338e0828cdf1096283c17e88f709921a244174cdf853a0b7465c833d1992335606c80df05fa1fea664c0230585) (q (ReplayFast.packedGroup 6 0x27ae14e89eb11222dfe5bf8d2713692dfe213809316db274c54a8b4d83b6298e06282c293d726a43a989b90986200c0ed8a0f057e0c7441789c08ba721244298a591012174c3a98c0914ca24f22e9c8531012212c50787531122174c65089b48ba7174c4294891863a0b1435780c501b2037c423842715291d4e53289a8809700bc128829d055e063c0028113092a10fc07182c1058606e40e981d903b627c4448804b07ee138c273895912f620844dc80a7086a2944345818902661ab442a884b0ede204454b883506b20d741b185eb08b21f64258875301ae055a448c9bb139a1a2c3568849109629645078c091556251418e89d8809700140c7802f055e094424a829d01c60b0c0ed89f105822244356868b144e29744dc831d0b9230240254891805e063c1288495053a038c16181db10921fbc5058a59112227ac192832b05c224fc49b894303ca1e7a448c02f04a2212424a829d01c60b0418e8b4d14b21fbc5c38987112227024f8c9f1130216244e64a278d121a2c4e949f18afa15c452e4251853a063c002847308fa2a6456d82df05ba0e3c0f2826b04a2137c23584c516ca0d54443c0df058509461928251135e262444b895512f215f40c488870d5a197432f86890e0e251c4da887510e621c426384b70a021eec4048773068e0cf40c38553195e05744f8488792aa225c4c4884919aa29642648707136a1b04280893c84a309440c484c3128e1ad436089d90a022512128c2510c1f21cc2e9c80914c9094634687070e121b041fc85d30a0224dc5138887126609422e9c70907f22e1c34689711166261c2be82518986335435641bd8fde282c22e866f0ce61c1c3078554805f001401785d3122626844b688af13ae26cc52d8473130a338c0de80ed02d70e0c2738463145a21bc3f78801031205ac670818701e2197463f870702be188468041bd936611cc67184e7037a32d44ef41bd936611cc671800513ae296c4c288af12da26840c782c90226072c0de89488397062427383830d820cac6048291128e21d44398871098e12dc3dd87ad0f9a20243b983470616118c22e8187026e02c43398250837b06242738383115e26841648113054a2b5c0e5887510e621c43dd87cd10121dcc23184e108ba061c28280f10ce610bc20181bd068e0cc466d41bd8242276c1c188b1115e25b44d082c9022609c4128815d010e015c53186150379298e1c18abb0ab215b45db425181ea1d5c3ad876d0e8e1884128855883970a945a681890242276c27383830e0e1c245af866d0c2a1fe43fa87ef0f761dcc40083470a0a09c420181bd837a15b42b986530c0e27420decb6d0aa905ae0c484e70706118c3fc87ef100233840c3850301e205ac1988a6282d71e4c3838aef0e121af43128a7b0faa05ac09a814d056e06f40e5872094c70cbc53d8cc30c4231fa2e4c57d070617222e9c02f0ba6122457545d3805e174c2738b7f1465174e01780050ba61974330868f10fe23f4481890f1202241c2be847312120e0c55d85c908ba188431287070fde0624198880101e233840c38a7a8ba700142e9802f16fe0bd443f88fd1206240448483830afa06242e486ad1576212442986210c4a1fbc4048b5f09c2061c0788d00909f213c2588a6296ff11cc575c2f5120d27ae38386c1126e24fc448c38316bd213e1aa884e866b296419a4175855205d2017cb7f087e00bc6138aeb020203f401d80ed031e2dfc017805b08fa001444889eb10921fbc6788a3293d71ab45de856d0ae20bd448689110ec612d44f5882695d72dfc017843f184e11f40c7800515d60a94519889109ce109c0c482f50986140c47d832b17810bde2b686ad109229642dd82f709ce2ec461989bc91cf1e5447382e085ef15b42dd86ad1092296438387090d820bda575c47d00b628cc44884e7084e2fc4575813097e30b7419284e7084e2f040bd8c3c9783200440287ef14b2291c22e87090a9e1ab25bfc43f0d1a2b1a017c43f092a0414002838f005e03145bf8685054a11ac26f8bc1122625241958b5c97832fc419582f511f52dfe21f8005031e00bc0958bc1025a031424a8105071e0b7416f832503ca07ac5f8891312da22bc4eb89850312130c5ae84df08d613142128355088e009c3f187ed0fce282c52c87bb0ede20141a3815b0a0e30ac13883db17de08842b68b7e97e30e3c448875d0afa1ab4424884b14b227f45f8884d884a19bc62b846a805f00140c7843f092a04141c7884d0d0a0aa415382a508d6137c261802e909b00140c7843f092a04141c782dd05be05d419281e503d62134489896d115e275c4c2882b00a6062426180d302620ffc0448b5d09be11ac21284470fc61fb43f38a0b14b21dbc402815b0a0e0f6c5f7866d0df62dfc1cd855897df1c140af8621044d2dfe33686fb0aa52d762618189128e19bc5ae484d831e10fc24a810505be07ac0f28005071e05d42688053026205ec1ff808901322244426875c91230bd4487484d8afa1ab4424884b10a6282c4fe88090986140c28384df09c613ac202846b084a110c1ac839506be00b42aa855703ba144c31288a28ba7243c17a89d6866b1b0461c402f8ba6213401787f7066a24da426c945066a202a017c02f143d174e4158949066b014c360832b026205ec4a3402f9096214c4fe8809132a140c631817b0262) (ReplayFast.packedGroup 6 0x63c002800d091611fc0e0848b092611fc01684e707b600e463e8979024232d410889b0805b0314245849308fe1aac671898d1212226c4ac897b03960624261802d18362a7c4de8579081a186c5a48801101a201c52c876f0eea056c570864101160f941a08275198900b626181890d361ad465a882f177e216c43088650ce6282c52c87e71012057c222850716c20e7c1ca8c6e801b0034017848b08fe063c00281c101da122c249847f07b600b463e89791312225c4aa816a84232a7c60d40398b7231f41d5402d8252040407e803b092611fc3558ce312f6062426181cb005a0b344108039044209c425a89bd0af2103430d8c351691072e23f8189091616cc2dc8379092900e6484869b12f606e40ee89b9007214342b9835f0a5e204c4308aab153e2702016c03b05ae087c13184b5007233745898820801b00bc245847f031e001401682a905ba0c94006890f135e165c4dd400d85520b7419282df001a122c249847f07b608440e5813102f60a420e5c32503de0b240898057010e165c19d89791312225c4aa81cb0171084623f849309160f6c15482dd064a00340c4821102620a461ff844f01120cd2108c6ab08fe338c34d82a905ba0c9416f81ef001a001c24584930082015c1058211010e0cec0b980b901861b041488681084a224c17743db9212240448384e716650cd6245849308fe0cd411085b30b7212541bc8597075725e409089b086f3124c23f86ab19c625ec4de84c317b22cf219ac48b092611fc35581b9066a139c2cb897902421a544d8883114090cd6671889b12b225ec34d8b5d01a6130c19a8445088e0d6c33b866f056e21a45f743358fc61fb43f38a590f261dbc40282b702b6141c33883db17dd0bbe671897b137214342b9835f0e9a20b43e4886d0fc60eac27d8706814321e4488402d831e00bc54c848b08fe00140508053005a070648789af18fa26ea050c827104231f4423402d831e00bc54c848b08fe0b24098802d01720cac04c82e105ba07bc341828f05de02e419586c102f6122c249847f02260064050809f092a14340e08ab109ce302443688730e9a1f34404834d084e31cc5e98907039625e20e0c47f0916125428680b90d82124c3558ce31212226c4ac897b066a1a6c27580d309860f7c59e81c10fc61fb43d2882d0f761dbc2158d3302b5027e37c85b30a86088404f864d0519028610480a0813305bc546833c805b063c098802f1532122c23f8005054a021456d82dd07fe0c942278099005a0bbe41388210b2e211a016c3250916124c23f80a1005a08842d985b906f212541e183c5087a148434386c900720bbc59489b08143122c249847f037207741068ab107be125417780a11202241c2b98427098606aa050c4e702f6165c4bc89b10ae62aec34a8615106202822cbc4e716b91256558890d194626b21efc48b1562124c23f86ab19c624244bd89b90ae60d7c59e850d18190dfe09080168293210c4e7403993720bbc4de402f831e00bc01c829d029203f409381750585052601c802f031e052406c80df153221020a4c02f000a063c01c814908fa26dc24489ab084e27241bf8393053a227c4c889c5190e06e40ed81751386029c2b886ad1092212c52c8811141e2bf454b8aab07be17ac1b389cb05820c744a086c10656310442c417583a607644204149853a27244e2838f12fa15f40ba89b7092a0e0c07182c1058606e40e981d903b621044e18a510d161ab4424884b141620445078143152e2aac0f2835913960b8418e8b0f029105d654c8175037b036406f884082eb0a740ba88b5108100e60178039139105fe38f877703d1012e52c81bc805f00bc14e818f000a012c076803b020a03f40938597053a05fc34582c303a607640ed87fc82ff0a740bf84890ea6213c30782c2909f139c62387ef100229923a9c2510585183e0e981d9108d09460e981d9104105fe14e82af092a0b0c0e981d903b620844f884e70d5a213c4048852809700bc14e818f000a012c0bf825114b6016c34b89d10b6a076c3b185d395820b0a128c17f0cc219744eb829d071e26140c48251137e1254273838301c6117416087ef145a20044378a1d15b20bde69789de82ff05fc52d84890eaa139c532880114b230244a4889119a105fe4eb88af12da268414e838f130a09444df849509ce0e0c07182c10586076c5e289d114a215cc0998abb0c4218940bf89df063a34bc4a48bed0d8221d443987ad0f9a3264185417f899205fa128c29d15322b040ba8596809700bc0c7800504a2012c244837f05ee26bc4dd84e70ba625143078c088ba7139c4d7889119d10dfe02d829d0d1a1a2c4d685b503b61d8c16180d901be211a17bc18f00b61224002825107220a742e984e7135227ac5d8832b05ee0624261837f0d5a15c44dc81db0ec61d4c161437f86561b04424885510a629643dd880918661c141a38507137a185413884030442194c1d981d903b60dfa4f5c4891352016c14e81890986250c4e086b50dae218443287e7148e202435685070ada15c420183b313720d640ed8a630889250e18e82c50d5e1d4e06c80df1041174e244829d0ba61ab45de856d0ae227ac19a8b7f00b60a743a989b1135a185c0ed87630c0e250a3a9c60f0ea5250e01e82c3166232b23a9c42718122a545a68942866b1d4c49f83351001)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x21943f38a4710121ab42838589073e24a422681db018a0b1a07bc5c704f203dc29f832d1312255444b847f1352139c1718907063a02e40c486c1052e3024456887510e609ec13987ad10122bc4185822b026e028a29fc5c704f207e408182e3120d09e62e381f904f203da1edc5f30b6d09e6196818905c6130c23f849304f21934273897b10d22d2c4de42918b0a17cc20688e084f3130c23f849317c20f6c4848901121e109c148859710062ac413c890c8123145c048443784e209f411085bb13b50ae6275859481ef171c07b82eb1365040e3578a7f108e183c29f40ff8b121ab207bc5c7065a07e400289e505d6279c0c484c310f20c744a486c101ee34ac4a340f790f20c744a482970d82130c0c488af12da0cb4089847d130a21a44ed85d3066a27441af843709d603fc096810303ca1cbc52280f7068e1ec43dc87a5057103de45789a104e209ec13982210e4a168c3ac89d701ee14342218a190e9d1cbe3cb879b0f4e0ae64048af10a0e08941158b608207086410e8271096a168c1a3810313ae0e3c3d8850d14b22134416412d825a014c64282c281ff06e45e282bd057210e407f80c302660c2c3d487ab0f4a1f9c409872f0f62110c0ac83470ce6090429848798d5e2b0416382c105462f12434c27d13f5174e0ed85af0dc62c4434185d290bb076c15f484f87f20fdc38445c783f2001449185c7109e23e441883ab08fe19342738924909f171c002892308fe31f449245c7800a248c18785c68f9300143e445c7800a24bc48c888303f21f2447c8189098620c41d589170d82251c273892508fa247442789290b120d7c356884910aa212c4298a590f7620444048705068e171c283827316c1213e0c481db109e0d1c3da87b9148e20243568b490afa24b45e8892a909f076c138827d125a16bc37182210d0604b41614831863a0a7c357861312e60364414480783a6076441447c985ea24ba296c52d0cbe14ca155c2ab14910f96498892507ca1e4e35a8cde87cb24bc344893086df0dbc2a441ad835a00441f2464d898606244a3865d0cde19323a9c17b068d03de213842b01ed10de4a385030cde333a0d6c6c9053e0c741f282bf035a06a43438315063210dc0b981468e531b2414f831d0c260c5415f80d901be06a441446958d6a35b435a8b1a83331c340cc46798d8225222d5c1d703be20aa0fcc1f90916001464f800503f2122c280414d829a110a1f2c29f0d9232b430941998b5606620fcc1f911da0014173892683f300140fc88db11d20cb42618189193e11fc2498c8b11d6238c46c84e7084e0f944a388f70cba19363608a950172031427d41f9800a193423f81f905ce0b5e4918931012624920fccbe1092611fc1738c6b1246249448e84e714ca200440187ef14b227f460f8c09070602e4495831d053e07e416082d712511936002850087cb1a4c1f241f98b3607e22cbc95307a5148664f850185ce0bf449744fb853e184a259c1b90a5d125614f8a4887cb139c2608c43182507e628b81f90ace00240d388a487bf077c0eb87fa87570cb4195891686f30d7c54b4335997226ca187c92f0d1a248a177c0ed18bd0b5e06282108523139c53242118d2e2cda0e5c1db0b5e0b0c06f8892838307ac166851b14da0c3c0db416b8afa0e0c0b541bd8b7624420b5c16b0d59063e01d803d00fa01fc3ca8085067905ae0258848817f0a7452582db01da07940b5404b8fde02fc025416b8f3e0e0c5d24149850230b2094c6150e1103ae346868f120d028e07889e914f5026617e88e8811728cc4df402f89c612ca006c85d0dad00160c78005005e11fc249848b001a27144db897d1356022c54c8099164a079404f81bd190d027e0dc81db13861a5c286857306be2a8c3cf4099831e00bc0068005138a022c23f89b7091626ac213849312fa0e0c4ae89910592044c485869b013e03140968099198e272c54f89c70af2186c21680cf1386028c09480ea8147335c013802903ca08842a4855704e21784051409f805e122c00689ab0d36063c00289c501162a6423f89b7084e124c4be8383114225744c882c90226034c04c8cc713962a7c4e385790c3610b406789c3013e2104094c0a705520b7c16e81e5064a155c40e88230e6a34244fe87cd10de13bc1ee8b990e0a03d435e8726813f014c04f8130819f109c1af80cf15a9027e58981dd03de088404f844f19a5026621385b30072270c40e835f0e51022e23f89b7092625f41c1848b1356228444f895d01da03f4080812917321fd451687730eea21bc01c808b04e212d44e385790c361544320866d0a261044203815f165a30ba045cacd043e088442081e503ba1e7c4e140398b6616e44e18ad5138d00b64e3850d15aa1dcc33c400d805e063c002800d005a139c24584930116321c01c81d303b2076c4d7880b165203f42808a4b0312130c05c83251aa5022e14e8adb0916036406f812714962a641928847186e1acc644403989ce122c2498c8703b600e44bc860f135a04841c1857301fa06244d8804b140a200450e883080730a74249847f165214045a580b902923024676886f1306130c40d402d88fe26ec01680d901be049c54c8820805b11fc249897b0d56338c64381b903b609444dc80fd0d2e14342b9835f14962c94297820b102604c44308099155614044e0400d805e) (ReplayFast.packedGroup 6 0x14fa311c4150fba1f6c3b687310d7a188a2aec24105c600b4485855d0dc2236402882f912211b8612082e30db5157617d824185c600b445c88cd048223543cc80c50aba22dc028806111a6230c0c484c31692200c4fe844516760d6446781db0b661be42a2881f0a911576016824111aa0b8c45c8799018a184c46686d10aba0c740ca8b010312193413b86ef0dda139c1a388cb0f661ee423d89fd1012230c59d88cf09861586222850716920d642018bb911a5157601682e311720b9c45d829d048223540ff87990c26233436882bf004e0654074864d002202d405d84df09ce292c16f88cb04d611ac0fd85610aba125434386b10dc22c023ccc613119a1e643d5c8b700a2018446988c30f53062426188688f3313ec05c86c10c26233443b88bf05ce22ec1628189098609dc1a388ad0f621ee4465864d14b2202423d850711861034615840511a62fbc4a988d0848300b417188b9119a0bf417588b711760a7439f84c304820c9419582dd117a02d418e872f057d0906062868d0f320c7415e88bd03121b9c36088cb128e137c12088d304fa0d1c3d887b50f72296452388090e0a1ab431c8506848303141d688cf048223442d181f319ae2d0c07443ad8c0e28dc2d78549005203a426283ad071d1e66062829d0d1a0afc0ed872f119e062437388cb168607cc46882418ae21ab442a884b0f761dbc408834702b6090457e473f853a13ec16188bd0e5e1b0419581890986251c2738ad311951cbe0e981d91071184e192832d065622ec05c829d14960b6c18e8613057e02d40d3802710711c8e2f98a3c8be3095c2a944138a2e23fc20945978e7e1f8225fc7050b2e1c1a171c2af005a17c417184bf05e600b446980511a4112fe25f8ac905c600b439780b906561c8a397c2e3097e1cbc192832d05e618cc38c802d119a235c45d84c1054a348437c8cb3119e0b6c46881e516451cbe25f8ac905c600b4391c2f3055e233446b86b501261304465882f10b629643828b3905e2185446888b71a3e194225fc2af005a12fc2f8c5d1119114d61208154897f00b468a82f30a69102e25f840b0a0d165e2758b468a6b0b8c01688c5117e21dc29a8325065a0cac198832f117602e41528d2100a201841a083430f2a0b6c27b88d3118607940f9840d11a2186c0908579119619045e18833107a021c50588090112154c5a4874b0a2628a229ac2e3005a062463e84c305e2232c45b8b4b08f6234c43488c287cb17c463642e3805a0bd417988d485971d0c13a8b470c7d03de0758ac68073037c0ef82c6805b001407b802d154a165a016c0f7005a272c002892703f20bac4e482e3121611fc4db8927065a1ad44d582cb10b62964382861510c21f9c213869309262f844be8039138a169c2b1851713860d7c267844285971a4c29a409f8d060b0a01cc97d0706152c4d58427124e1fbc5058b9900720b2c167882d0e9a027c28589c311260024397402d81ee00b41f28597891627221f2c00501ee2a92052c61b141629643cc402d81ee001449381f907ca11fc2498be1136e0b8c48587231282165c4e1897d1356109c36082970d2e00b41af86d1065a1d344e28cb3014a09f42c285f30fd618542b1850b105a203c294474d870615cc286874d17f6207465b45978b66076c2cb8b110e5e21043cdc2a301b20b0a016c5a70b7200b44e2472389ba0c743918a7f10811cbe2d98a0685c7001407b82e3124d172e28c897687cb03dc002892705d6272213cc59f0a8903de07b800504f211cc24583e5087e172c19682eb1586338a2e5c2eb13bd16562ca85ca84f303dc24582788b97279c47c427984f203dc21f81f9000a11cc24485cb065a1cbc273818913ce0bac4d0896d115e261443c831d12921b0414b8c09128e21d443984c7096e1eec3d68809068e0c2c578818704e604dc608472f85d6338a2e5c92f11f2249448e883109ce245c0c48c0910e621bc2e48809148e24ac590892d012224a42d8c68b01fd02462d1809084f303dc24582e30f9103de13c800512460cb407b89b505d626cc23f8ac3135109e6397849303f21cbc13c80f70f360cb43d4847f071a1eac2608693012625ec48486950d6a1a4c260882f10b62964382861510ca2024430881310ce1eec0498959113606241a3850704a62d842f685cb0c4226ec190829f12e616c428f8517137220841af80d90dba14c23d5c79b065a11fc1c681f9122a27044c387ab0cba1a5c56c89d310e616cc0ed86f90f9a1c6460f838313b2145c5ca8a368f57270427389870f56252c2618c428f57109c273829f1652148c5b647a981ee1cbc171879b800a24c4049847f12491cbe13c80f703f2001438b85d301261cbc23e87550e9f0bac492472f8ba61cbc34984c1105e216c52c86b5065a1c1430a8b8710c21f9c4ca88651012219c3dd818905d60d1c28388af130a09c404a827d080610144ed8bef0cae168c4eb472f8b2a174c34984c1105e2184523892f123a23e435685890b1e15f4494892d1256145c0e5829f0641174e4ef85c785d624c22cac2f515650b5e29f886084f307e413c80f7000a0b5a29fc8130fce32fc22142d788fe0b5c171853f01262424357872314fe208229fc9150d5e1c8c53f883a84f303dc0fc800504f2279c175887884f3130c498892f061e062416b82f508fa23e4650891d10c2)) (q (ReplayFast.packedGroup 6 0x200c43687e70a0e11142018c3b003a03e438283470c7609c404a89db04822fbc2d1808281f30bec192832b065e0b6c16e8bc303de03b416c81230112047c027403380361304349802f005a235417588bb0d2a13ac14e88c510ee130435a869303720b0c41780c510b6219c4308a590ede1f9c52384450d5a0d642b68525119e15142a485170bc22344537818902b615f45de815f187602345ac401b89821ad434986d1005e06e4016801b031a0ba417d8b770d2a1b841fb84eb07aa321c062882f15422efc43087b30ebe200c436842b0fce0d1c283870504a6025431d8033070a047c091401b89821ad4349802f037200b443b88bf118a024c41788cb10b6219423d87a514b220244618c2b0d2a0ae427180f901720cac38284bf018a006c161828f15e20c2c12a819f0a7512fe2608693105e216c52c86b506561c142718865101230ac43087e70f4a2dc4222867706b62bc425f8bef04aa173c3e940f989821a4c417886510120ae443087e710ce1dbc3dd88c510ee06e4182829f058603145b8842b0312222c09f815b0ece08f43a3832f068d00be21f801101f200b4017834591ae0b5e17d88f700a21c6464e86b081f310fc0178011005a1a4c35a84c101f2024c36b88cb10ca11ec40488c305ae22dc02888d30e322d2420686f9068a2d0446742d78d26130435a86d711861a5443387bb05ae0e6e13b8a5685af22fc35a8877118a1a4c26086d710ca202461588670f1a0d041a1832f1832141c5b085ed0496091c03382290e4203242158bbe81f3130435a8693087e00bc171801105ae00b417482fb031a2ddc34a83f709d60f5436b885b10ce21844328a590f761ccc3f388090e0a0d1c063850704a6025431d8385023e0e6c019c03301f10f5617482fb0dc20a745bb818d09821ad4349832506821c0416e86d701da219c430886310ca1ccc3f387751012141c1ea86330bee18fc38c8bd487ab0e1408f839b819a048a1c2c38500c201444c1438591d611ec47142418d6a195c32c86150bc2090438242d7805a05d645c82f905f6244402888d8805f0044171802d02ea00bc192832d06560cc4197834305ae0bfc17d89a112da22bc4ef892f129223d435a84c10d262ddc538829d105e26fc380885b10c221945e182db059a13dc50587e710120b640f281f30aca031c283808913ae006460c87210f7a14542ac855307360e1216bc8c510ee235c46a88bb117a1304349809305fa0a7441788cb116e21844328bc30fce291c40482dd05b613dc16c86ad0a0e04240f980890e5e23443a582c30aee15f43f080c518761052017c71707aa063417f82fb134225b445789df11ea1ad42608693128e257c41784eb13b6216c433886514b21eec4048705068e141c30a827104e609ec201802f05ae195a1eac717005a235c46a86b509821a4c417885b10ce21844328a590f76291c40487050d5a18542b6818912be0d1c2838a4111a50b5e2d789d084832b3c369402f8e961f8434984c10d6a00bc283824114f610542f4835f05ae1b4a120c6930bf60f545c441758db622e2008c2410aba004439881810e8a35a417d88ed16962e844e389c504fa0d1c3d887b314b21e1c5f280b9063a1b2414f84fb057e05d40ed80b713860c642f98223048d1d16192832d0656249c29fc0b9053a1b2418e818b0a7e0c52398c0110482126e17f89c8886f21ac27840118aba0904016818d00220c740ca843701721b0419580cd0986251c26f83f709c6139c17482fb0dc2102c3a2805100c22e844558969137a260c1c789d5098a1d8464380e90042126c10e822103ca09c43988346893715b42d9849b139d1d860ec81d3002d1d16066831d0da2011c5c188f30dda254c54f847b18a623c42b688e311de126e34b8c0f167510de2ae8011063a09040c6802d019a130c17482ff05f624bc4d08d2f129223d414e86c1128e137c27184e7081626fc4ed8199057a10dc01080e9016a02ec5a184c516f207cc1c74437916222bc4b689a1046e07940f989d70e620d1c21b849a8e631b043d887b314b206943b4815f1406177e031815a846f324425a821883330a7416181d903a62f142b2810908722d0c061826b11510046120855d005a08dc17482fb0dc20b145f180c5004e03a400880b514960c9432684df07ee138c27385df0172102c0cc805100c22e8439889bc833307840cc88f288171b040c684c307c209f443483470f621ecc3da87b914b21da44fe87611012054c0ad84450816019c0318349097e013c01981228e630e3c26245df858a02d4525829d05be09ac05d80b700221b2418c84950bbe08c2370c02511b514fe16280b717c6063c01381a9186d0f8627582b9128e200c4fe86e0846f15741208237064a0cb419582ff05f624bc4a488f503160a7427d80b7163908de120818d0aba14fc4d0896d115e033426182e905f624bc47a829d163a0afc05381db066a274437389bf168607940f989d70a1a0f8443a886d10e621c43dd876f13fa20241a3815b088e0ae4139827b00ce08dc33b87430e8a1c7a1f0c4c30e620d1c3d987b90ed227f4404815b088a1b8453283e100c62fba398c4c304f61cc440688030ede27f40ad84450dc20f845f789468e6309ec13e84c3005e299415c850709be13141c783930c4601a41ea8a768dc319745b7453f85fe09021eac3d507b2) (ReplayFast.packedGroup 6 0x2cc00d4031865a0c940188083075622ec3948930810700c4195832500220a74041813b0922068c53f82291292329429c422994fe1e5414e82c5004e091c17e822903a620ec1e683cb0d92062c18a8147010208c2114c8f704521fea123c9df158208a636481a90629068e192879506560af417b82fd0346237465280fd05c2082c0f782d683470af43ca831d11ee074c0ec8345107504ee45e88d709f60c74364818b004e0c5405b81a91071020e14e8031065600440418491057e0c9414e832b05ee0bf409d88dd058625cc06c82cd126904ee14e831d11ee0b0c06f80d9059a20ea059c383173232c42ab4083917a047c46b403186820cb434986b5010600c4441891f12320e5c46d80b30372076c4038929014e2aac2fe88670f161e3412386b50d260cc419784cf00ce01a40318c190e42144411481a314f610a441f40b387560a7c1a182c3065a246448f88830d6a1a4c198832f002213e406280df01b220a4267819b0dae216c433886114b21dbc3f3815b02ae2eb4033806900c630643a587210ffe10ac09d80b314f613c44b5883e872f00442488500844712440084183978a23d2018c0830d6a0d04198832f065a0c9400881830062088a1a2c0fd05c22b5c10582d787f604c2111c491053a0abc16e80fd040a088c116c1db07bd088e34984cf0dae218452386ad10b61fbc16e810501da06e4111822d11de018c56e422385b607cc24789f0840b268411140318d6a1a4c1a08331065e0cac192801105fa124426786d710ce21843c687831026268414e82dd05b603f40f281a71056077c4e88bcb0bfa018c018858d0377123c4c241838106060c0dd829d01060814161422d96aa23ac4778b990ae2162457d42238f2a22bc47a830308021e840448746840b1ad434984cf0dae21843f3829d064a031406f80d9175a0b7408288eb059a20820ddc29d06860bf416186930d6a133c36b88670ede2684457896d053a0cc41978325018a2b040ad81570336323c033806900c6275c60c874b0e4210ac09d80b30fb2144c41f418380221244041413f937a253c4dd4031838a31e40dd8207048e08b4018878481071ad4349832d06560c9445e88bb053e133c36b8861102604fc0dc808301f2235445b81db119e17f457e8b5111a1020e09f81b90d261ad419588bd099e1b5c4308813053e0cb445d8341064a0b6c0f281a7010622dc028806103b6234c461817592ae233a041c325065a22ec52580ed03721a4c35a84cf0dae21843f388670f06216c3f78011010620e4084848d1196230c213844308c20e5c1cc8206810706e434986b5099e1b5c43088130fce219c3c688c5117e21dc008801903be233c5e585fd00c6091c60c808301921c8428881a3088104fe34986b5065622f426786d710c21f9c433876f053e298c462887706860cc4197832b02b6055c03187430eca111c250842b027d020e3618a14803711dc4654011803600b421f82e3121605d400888ed119a35a417f89c900c201444be89c704fa020c4e58745063a02e40c08ba10d822af2041c9c70da21a4c2fb871915f232cc37c886110261cb2008c01b087e0b8c485802d119a020c4e5801103722f8c6b440838106006c0ba88ed005a1a4c35a88cd05fe272402889c70302257a041c01b087e0b8c485832506560cb44a08927053e020a0bac01b005a0bec46640c78446269a046c1d715bd020e5f18a4b058a0b6c01380b5034e210200dc43f05c600b400d802f917205d436d401b85ae060c016802f0036020c102818d037210fc0cf82ff05d20ae44b688af134223d449786c1053a0b0c06284c307c2251c26f84e709c626fc20589db075a0cd44e881cf037e031c1a387b10f661ee452c876913fa20240ad84650a0e01a40468622818f09cc13d874314061c7c3b587e7018d0b5e01680830306006c102802f116e235434688d7118a22fc43b81b905d60ae445d86c10e7e03140c484c30dce0f844a388cb09be138c16b83470f621ecc3da87b914b21da44fe8a4710121c140ad844d0d5a141c034808d073e18e431142d789860624062868d037210fc11e827d02b6234c3b583ad0fce291c467844d0a4a1ab2102c02d030603e20caca4d1641060e10283450172020c00d802f037200b425f82e90dc2321c06282d7032a19341fb84e30816060c43d80511155060e21f82e90dc22f8c32684e301720fdc64380c50d82130c14e84e70816137c28a806100a22e844c18969137a27541c784c501d200a429d8183139d14ee37c85b30dd6152228ac43f0c9a139c26182e90dc20a7405c86c111be011c5c188f30dda254c23d8c5311e2238c47781839036060c437840f080a2fba25fc205010600b43d54205868a020c00d802f037200b421f82fb040a0b9c46b88bb0f322f8c0628195038a06242618b01119e22b41a386ed0dde232c3d987b908f627f4404856111850d1600d802f037200b408f83448107006c017802d01060f5619582d983720ae60cf811f117a0bfc4a4419f91ae0bfc4ef411f853e344a07cc2fb05fa2352041c32b01720a7c0dc82bf063a0d12019c8d705f6014447b401b805a10fc171801b11721b6c016843f05c605d400dc6d100361c5c017803305fe1a4c260869505d224bc14e84eb16ee26fc17d88f5134222bc4b6818d0d6a06e416180c5105e2a8443087b30ebe))) (q (q (ReplayFast.packedGroup 6 0x11e41de84ed137d0cbe003820f0a9600441978397068a123c5cf43978afa160447a432f800e083c008832f068a0e2e17e834f891e238a1a2c1bb00210cbe35a82470036001c10786b50d26004442d886710c229643dd87e7148e2e1c382815f0d5a18844b688af11ea11e44df8693099e0744083c185020d0c4e47782fd13a10b6635a8b3910da0ad65078246816715bc05942478d262892107c223000d079e1a5834f0aa103e621383a0816717bc4a740078022001c07c88d5116e0bd445c829d0166235c10788d103e60b6c0f388d3048e233c0ed859f148609bc4ff41e7853a07cc64882df05b6063c38885a31522079c25a8c0309d213ec19e807900ba107415a4247853a07cc16f80ed0c66091c46185a907920e041c588cb170a2e745cc42478be6160c346835f0d5a212c4fe881116b61efc4ab420f8166235c00388d505ea22e407c88b70022091c4698711041e233c0ed82678c0e0ff4371420f802202cc00388d505ea22e414e801b04ce230c23a8011000e235417a88b9053a02cc12388d30036235c07c88b704ce230c20e85bb0ae21c442a5868d07221ab4424884b1416204410782d797160ad60c782db192212d4043826f0cad083e2dd850d03ca154c30a864f0cae178410787d70a51099e2b8868d06be1ab4424884b0f4a27f44088a9714f206e411d82b905862bc40628af2848f235417a88b901f222dc346801b0aee046c46781db05722f94118c3c710dd046e13e85f30b6e28f436082d88167001c46a82f511720a7407c88b700361ad405988d103e6063c16f8c9101da046c46985a3096a079c10d88cb03b6233c102caab10b61fbc52c8b9913461c1208dc29d03e60b7c07686b50c66046c46185a907920e041c588cb17321fbc516884910de2e1438288cf0c2a290a08dc6b50d1a163c356884914b21c1430a8a43162a233a059c00711aa0bd445c80f9116e0044059811b08ea230a0f3c29d19222d0c25a872f0435046e35a868d019f15f463486ac81671ad414e868d1196109c01888cf03b60b0c0628c7a806315c408d40078036004400388b90d363484028806111a6230c01888d70e1e32cc23b86f90d62234446588cf0ada0e0c286835f019e029415a889880633484028803111a2011e0f985a708ee329c67b851d0182259c1f4403180c2230c028845311a5001e35582c900360044157800703fe0144030830311a6230c3ce804511a200c446b870f08ee1be446588cf0be61692018c8c5117e00c2022c5a7194e0f22018c6b50d2615e459c894f10da17d42f28a0f0eda12e436b4007853a006c00888b70062235c3878477091a232c4618427016623444a98a730f9e234c467828103ce01141f4800703c1011645b88d7091a230c38784771196109c4a988d314e6233c0f381b906be1a5c14e87cf0d6215b40c788c5117e21dc21f81e503ee156c09d88bd0d820814525833d02de011c25884d909a6110c48d87e30fda1fa43438a590f06280421e8707040e14b429780a709da01141f24205837203b42f98957101e206440987ef0f0620dc5cc8207073a190a0f3c35f0d2e321c06285f3038a2d1209dc495023e13ec05d802706a902ce008848d11861c3c23b88cb116e0a742a580b311a604ec62980ed119e292c16f826b03ca07ec11481a719e502ce008870f08ee232c24688c30706152c21386b10ada22dc14e88c5117e21dc31982810c3602942e0883301660b7c51880ed09de0a4c5cc81e70fea1dcc12340b38c360e0c2a581e50166155c0768735149621bc1358be503f622f418e8a848063006c008843f00622344246820111a60a0423b88d31186231445f887711960e3468583d3119d0806389895083a3109c35d8b2c80631a4c14e801b002200c416f80ed0276099c469413b8e26123423b8c531186232c467838304022e62018c6b50d260794018885b144900c65058a591672234c389848d08ee314c46188cb0f3e233a00dc011065a00c409d801b065600c41188325054a08140e882da848f0e0c30d8579085a190431f855107b210442898a7a83a30c9419582310446068c3c4808b002207940f9848f03a20bd44ef8985048e07cc4eb83830f2a07bc1fd81eb03ca0a94189882b00a604c40768b9908021fd43b9814313a2077414989db0e22181c50442938c3615e40594247854a049c16e42298ae6286a0e8c43f01ee244c487890102d615f41c1870103a21ab2102c0111172235c17a8d2111aa0144030870f11a60b7416d88c3196611dc35880ed03ca2344465856d05ad006e018832d0022006c09dc65111f20bd4041c491125d006e018801b01060cac118832503461e24045842702760a943ca86b50d260cc4197832d0022091c1a281e503d607cc0f783fb062608a400c8053026203b42478401040a022417a896d115e26844eb898518320e0c1498b9917f61fc42898a0f15f21b5c1f186b8868b08c415282da8647243c1f58910840b0c94102890f120205ac2be870101650c4e15280fd05b90b5e30d80b2848f08c40628789198e022a118cca911f508a6268882a834704ec54588f482770bc417e89128107020c19580b9054a0c9416e810101fa0b6c18981af079e1b2c5dd40838da20c8a00dc03106560c9400888b9117a0bd469082a511aa014403088d305ba0b6c46180ed03ca07cc468861b0af2) (ReplayFast.packedGroup 6 0x92c64a814b00ce1c8414d830a8137006c0038041004600441c5801b000e0104011801100bf088c0dd4023853a00441c9809b05fa017c011847903b621744b9838d0586036438e81c11015008e04d8393053a0044478847902a223dc04782410586008c11642418a2e0a7406f80d907be1fec0fa8a6c82a31ad428b868d07260e34123885b10c2296452387050d5a18542b6856280bf026c1c9829d002210fc02f8479071a05440f9818f05b60b7c64880fd020e00fc2b3826f0b460cf4114c62f18c20f3c5f3417b8be614a20a8c68d053a229c4cc8965139a26ec1af85890d5a212c4fe88110179041e33d851f12e630da02fc2fd0d1a0a74008887b11be2394477835f0b121ab442589fd1022017c05ec68d084e2f3c22180c501a2032426684bb058631b4259409b8726004404d8479071a02f42488736817b11e414e849113ae27440f9835f05be03f45e280bd13be28bc08f8bb3158102f64df84270d6a074204dc393053a004404d80bd0922275c4ef810709f60b0c2d5802381fa2c9401182dc820f145c14e80d9158216ac0fa811f14d902f604d8011087e12444eb88f513a2277c19a8479038a09dc2c6835f134222bc4b68393137e0e34213809d0a5e31e4299850b0cea19b42ff80bd09f625240a887e30fda1e9452c87bb15e21c14383810704aa2cb20a8c58d06be14bc4b7844301a2032425d8c6c817b0314560821103ea1f8c58c856a8047008c0fb833c813b206440b87bb14320d1c22481510885026e00882290446275c23c851711ea22bc4b688b10d6a1a4c1c9829d002226fc1c6842714260b0c2d580fd164a0b7401181f707f6021c098809d0136133c0bd81d113b60d642cc8541017a0902114c693044623d44e8835f0b1a081e55585fd038a316a0e8c693099e32320bdc6b50d26133c123885b10ce218452c87bb0fce2e1c38281070c32187c0e840658d260d7c123881517d1010614e800700360044107832f008206ec17e8065069e076c4b982c301b205ec047848f126e1b043468097073d05ee4c3883b03d6185a04bcb3915a22ef2047c31d023e29fc1164065802206ec14e806508f2023c360809712e6123c0bd41ab928624fa0bdc937063a29fc35787f6812f123c4c3409583a620ea047c011091e1a344a6888f12fe25ec2b884270d5a212442a884b14b21eec4fe870502be1c1c3108127165a13341b2844280cb00441c581ba80931c4435986c112920c7461486f309a6341a020c32f053a001c00d801100820124346857d0d5a212442a884b10a61fbc5058a590f7627f43c7847916aa01940ed82c312e6031406c8097084e05ac1c184ed09de05ec1ee887d109e1c140af862114f606141a38095011e0ea204bc1db1382250c410893f0a362f9437189bc80cb1a342be86ad1092282c3f7829d05922d5404b816b070601940bdc66d02571bec2a8406589de13b41c184270d1a15f435688490fde118452c884f10a61e3c425881113fa21543dd870502be18841c1868d12e6019409582c280cb15f40dc81d306f225843fe80a700ca03d2095c427018a08441ee88a3024f061413d8346812f1a342be86ad10921fbc5aa8a59109e212c40888550f7627044a189b912b224fc286835f152e29e43608c75039e06fc11f815f0e4232541a34049808207fc1c9832f041e0a7415780070592006c008843f13be25b44d083030f3a1e843d18879064e0c744a486c108f226fc02481cb0af209f421685b70bce17e41de404993a20d7c2b9850d087e0cd44d0896d084e0e0c02482c3037214bc0d5880f099a12ec5058c6f0ed901260628ac1042208a40cd87e303d229640af4041865e083c003801b00220e5c02082fd11ee012402fc47911d5012614e868d0d5a2124425804911de214c3c789fd14b21fbc47288df10f60b24008842702d60e0c23084ed09de029447987110c0e0ff402f84fb0586237411686c1014e1c140af80f50c4201963ab875b0eda1d1c1ad8af480bf031406c8bcf045a3152024c81113fa239446f887b0d1a14341af8a9714f206e408f82c311ba03140e781bf0bfe17ac36084a318ea27e2020c32f041e001c00d801113be0c4c23c80110506276c1c9843f137e049c14e88f504ee2684457896d072e0e4c27d82c3129206e42d581df014e03f402086c1009101063c087b1068e05ec098804100be081c03c807703ca192a024c383084e0b243f78a5900961184382815f09da13bc07a86210eae1d6c3ac876d0e8e3254032840906b6012457a87cb012d049e303871107fa0a7406f80d9024e04ac2d5811f0a8e0fb41bd841b164a0b7466c8508850723d41cb854b0726004431985c30c3609dc4d088af12da11e44df8383050610b405287b110660d1c31f817d0bc217e42f3808d14f62b045b384fb0cf10c4e47a8397002210fc19a83130a1a0d7c0e2852f101e205c505878f08f226fc1c18bdf0f3d0cbe107829d000e006c00882d9065e07fc1a281bb073a076c161848f073f148c3bd8a22873b1ad400882470d26218452386ad0ae2123c4bf4345865e006c003820f05b21ad4349829d087e0e4c1a280cf0397076c16189db1582146c0e543458d6a1a4c0678344856b0ad44254345865e07fc35a820f055e001c164801b0022274418187a3048e26844b686b510b6218452c8813170e1c1453c86210bf6)) (q (ReplayFast.packedGroup 6 0x101c5a3409d8b0a0d7c1c982970d821484175887913ca11e41c680f9084e027459f85290372142c09680c70ad607940f883fb026203b452287970f4e27f407b40c7818a2b0415d821103da06dc06387e2819300440bd80bd05d627441af86b50376004204dc09b0c3e16142f7835f048e133c43087e7102614a43398511089603440648721192a257a02fc58500bd02f62908011087e04ac10385a3017a076c28b8091146e123c449860900a60884313856308f20e3205ec011125205ec290843f061e24bc48c891f110600442c4835f0d5a21244258a59141e2aac2e98831122e1b0438380bd03a104ae008817b087e0c3c4978919123e220c290854b00220e4c2c786ad1092212c3d28a59141e05c42e98831122e1b0438384df025624a40ed859f0a2e09e42a1889307de18144b98c01051e19fc34284d3061604cc257412b8b1e1ab44248a590d821c1c382815310a61e3c425881113fa21543dd87a506be02f407b86370c6a0d1c1d18161030a0e2207bc52916b619d4339814d061502f64fe8427179e02f4276844301a203242668c6c819f004400d800700561244026409b8d6a3394382405f83720192026c43f10ee22fc46288bb00460bac46a805100c232cc46988c30e1e329c23b88d707a6232c467827d1a1500ae003801b00be026c07b804d00561652026c92b05d6275a015c011025601340bd8011040e076c0e585d30b5e10fc1c980cf05d600aa0e5c71104cd033e35a80ce8057076c0e58683054232142a2805304c200aa067c693019e24ba103c9db036b0bac496404d836a01340ba41b58256004421f81b50ba6081c17589d1066a276c43c8049063a252414b820e844729e411d852e841f11e407c84270e99081e008843f1106247c48c892f12520c3c418857d0d5a14341af891710961b0405e81d188f203e205ec81113fa109c21d80bc836b06d417580d513a106ee23c81d1084e03e20dac0d5125104ae008812b02f7123c0bac91d05d62612095c61b03fe15e40ba80410ba6023c09582eb12da22bc4d089490d822f9414b887510e209f43dd87ad0eea18fc1a3812715e20c2c2f385f902fa08942de40418af201020bac57905b2174c09582eb13a221e413e85f30b6e0c7433c412b887e24bc1878831122e1b0404b40f98e9e26fa07bc223013503d64ee89cf01ab2aac2fe8861102629e2069c9bd0c3602a44dc409b80be001c00d80111176194446882eb11aa0184461805111a615e423b88cb07060294407809b0d6a1b0446b88bd0e1e047c37c81b902e9026e59c811510e60b3c045c7cd1731017e003802304461482020c69307d5008e46088ba800f006c00880070046026c02082f500be022c1c981f305ea2204346801108f20e3438e8c59121a2414488835f0d5a2124425881101a619b40bd40d394b21c1430a803f0a1605ea054c27d1955017e011804105ea001c008805f0117123c480405f80820bd4011890f00821a342be86ad109229643f7839305ea1aac04d8023000e006c008843f08f2022c2138383014a03545cc89110e0a03b430a80f5121a16bc02f89150e22313407c405f804601043558011000e11e4045868d0afa1ab4424838301aa0ad2020c09b0046001c00d801100822e840dd8393087e00445d080f71226063c0f9847901160e34213871d18b227444ed835f0b0a02a43f7805f0d82252404280ed15ee1bec13e85f3169e2e02054c393071a1c744e887e301a6084202fca590e0a185401f850b105a0ac460682b28083001c008804100bd013624780108083026c008843f041e275c02089df0162008c008800708f2022c1c1842713be10fc07b89130136006c02686710cda1af435f86c112920a9406a87910f621f8c40788330452267c4e8838313be2684457896d059200441ac835b036a1db44ed87570c36154441288231a121f342778b99015203b415b82df024e079413e8743059608ec12e40d58cda282c095804a8163275c1c9856d0ae615e44e889db0e22181c0da83fd171a0dec1e2841b197501360118011000e11e40458383084e10fc07b89a112da244c04d81ff003613e410387c70fc6203c11489d101620e8c57a83a705661124221837301aa0f5c02687390e761db43ef842d082d02c61c189a1115e0d641b0835b036a276c21680b0836b1c442d7860707fa1502058c61b167221d443988710f5a1f343b98b990aa2155c076867516e607940588085036908a6286835f111a0842103c383084e0e4c21f87ef14b202945cc870513b603b430a871101ea27442d7860701f3193c1fe8b8d0a82106c1bd40f5941614340a18ccd1059010610789d70d6a090402080230022001c23c808b0706109c48986b5087e03dc4d0896d0592006c3f78a5901f22e6438284ed09de18842a68229105a081c14a8ae501ea132c3934241841e275c35a824700460044003847901160e0c21386b5087e03dc457896d0036216c43087ef14b2012c3e587e71732057c38284ed09de18841148af50886132c5964229934225b4164835b0eda1d5c0548d36840f216c430882d0fce0aca0a8c48d11c5041e1af82068137008c10781a28083216c1234023800e006c008843f053a0104011809b08f205440f9818f05b60b7c64880fd020e00fc137833d010e015c548822882a30044247898082971eec3d6878d068e) (q (ReplayFast.packedGroup 6 0xd644c286b50d262684457896d116226fc1c8842709da2cb41d988590112082c03d894880d30b6c2b2820b07220eca027c2cd0ac90066003811300ca067c35a8aab10b629640af886110261f9c433876f0e66031417f82fb0d260ba44d088af12da006438287070c42058c027854f0d6a2aac42d8a5902be219c3b787bb0302133c093815b02ae01a40b2836a809f17f428686b50d262684457896d0a5614a40df81cf06ca1f64001842b147d006606282e905fe24bc1798913053a0bec47a89a1064a0cc41a182dd059a03b405a81231056006426785df009d026e00382ff00ca275c4e8811301aa067a020c007022601940cf82e905fe24bc1798913053a0bec47a801109f201044c2809b03b60b0c05989d703e611d460240b385d20bfc49782f312260a7417d88f503b60b0c06286b50d26268445785f70daa216c433886114b21dbc3f38b39185e057c1988343099e055c0ad8bad093e018c21b409b80ca001c17f8041130a18cc089819f0d260ba449782f312260a7417d88f50022274405989d703e616a423a82df079226fc0768381173235143f84041800e0ba417f8065125e0bcc489829d05f623d408983930082275c0f982df01360a2c0ed80b50585026e00382e905fe0194497804113ae0bcc489829d05f623d40f982db064a18cc089819f0d6a1a4c4d088af12da2744625809a8117161416180c501ed0106003811300ca01040cf4065800e0bec17981130022019446c805100c234c448080b916161c3c23b8cb30df2353429b80cb07062c2456a81170116208a05cc065000e044c17d82f311b2014417486e10022011c3498065000e0bcc08982fb11b2018448080511a6214dc2bc832280cb001c17d82e90dc2044c00880650e1e1ac423b848d0ada03440288cb30df202e414e811313aa260c4de89cf07061a5c1af850d070e079416f8c0501da321c5cc81b917b902e600880650e1e034437c8cb30d6215b424680d313020bb44bf861b04fa17cc0548a3d106606e452c811f186602e2069c00705f60ba4370801100ca1c3c06886f91966044c02886b10ada11dc14e80f5190e13ec0dc820d01720b7c19580ed01a627344dd827d0d2e0d7c213814e81a70cac5f2887310e21f343ba888901a503d600382fb05d21b84089801100ca1c3c23b80d10df232cc02886b10ada0a740628c0503ca083408f80b9065603d44e689bb04fa08440c08b5681eb0cac3608be5022a21c41c1877501a50346008800705f60ba43708065091a1c3c23b829d019a2e0c47180f501a223ca07ac42712a6314c47888ef07060e1c10881e50fc60bbc16f40d1800e0bec00882e90dc2019424688e30e1e11dc5c180cd0d62044c068827f04221fa450080f501f6321a07ac00705f6004417486e100ca1234471870f08ee2e0c14e80cd0d62044c068827f04221fb43dd87cf031e30142ad813b01720cac07a40fb8372255a07ac27d03020d1a068c63311c615b414e88f10b820e0c07a832501a20b7c60280ed09f62e6405c8a2d09f9034619281e504d604540fd86c103ae047c05c4065800e044c00880bd00c201944c386b508ee25ec2138a3e80cb001c0898011017a014417d82e90dc201940ed8c8708ee031406889dd198e26f2068c0070226004405e806100ca076c2d982fb05d21b8464380f903ca0314028804505fe13e406888b312e227640b385790c36109c1c180f5064a02943d887e3094e154414981151a12046432e86bd068e0f741428275165903e666b837481eb0a7452582db01da079414940d1800e0bec17486e103b6321c062801108ee044c02880450d261ad40688d371375034635a81db17c60a740e08c870b6601840c785790c36253c2f085430a92142c33d8029186e0dd405a81e51496154c1928735192501960088007017a0bec17486e10226014402280f501a2321c0dc806513b2274c2bc869704fa1c8a032c6930d6a01944e6827d0af2186c5cb8a6a80cb161403240f581ea2752068c007002202f417d82e90dc2044c028804508ee034207bc6930bde0d7c36a88610fce204c5ad40d1818a044c02880d11382276458489d281a3031435a80d11a6e26e2068c6b50d2617bc1af85850daa04fc5738a82817b0bec17486e1087e23dc35a80bd0402123406480cf994e0f4a064c8e311e61a4c47786b717fe0d7c03286d50372218464387e7102603145ad40bd85f623c405e8713091a314c47180d511dd02f6478869311e602f44a7857902a102f62fb88f2813b076c0e5404d86be14343d3881104460c22015cc2909b2134c3e28d07063d008e011805111a5001e008801b000e00ac02680cf0b2a14844f28011087e027424781db0b3e145c2a1889301be014c5108973044207c41fd813108f204441c680770ac6191c146409d802205ec00880c90ba602741038711017a0bac4e8835f0726148443c831d12920a5c360843f066a14044f28479071a03e421380d103060af407b86150e0a21d443687ad13fa0c2c0a6821081ef168c210856903e2082c1fd80fb010d03462d18879063a2524360812d0442087425a81e503da064456082c302621a0c0768563148a18544ad409d817a0bac06485d30a4221e418e89490d8210fc19a89d10022161413e85f30fd6185404e40c78d821fac3d887b70f4a29643ba830b0e0e190c09e81650822) (ReplayFast.packedGroup 6 0x5460c089c508f6130c4348980829f285c47540c98e1e11dc35888eb0b4e263a02fc325065614fa02ac00b002a30da020c003049e1a8c353869d0082244c47c890f02722e8446c40418c66000c34e86a70082297c4c9892f0272236c65984770e31010631980030d3a1a8c33486670cca196c14e804113be30944eb813911ea07cc5a182db19222f1402a8bb3067a20ac13782631486341427489d1189626142b6866a80ab07cc03d8d190b3e16a44e884671309010631980030d4a199421f813900aa011447588f708f6032453980410e31015609c829d0c66000c351866501662c144c788f108f6260402f89cd0df2015438c413985f602ce001869d0d4a02cc0a78139184a11e43aa89c90f52261209cc27d092211fc4db8a750271053e001869d0d4e22ec4c588d5029e2e8445b414f8006266c34e88d508ee233409680b3050229d20a6c1170679052e23f8b7c825711fc4c74045808a1c6465940b380061a7435386a50d46093c192832b129204ac09d814b0166046c46d414b827e31ac4c98885035904fe05d813e8277235430988b88257000c34e832b12920c9435386a50d4604ac09d80b3028f264c23f892e81670a9459782db016623aa09dc8bb131630fc45b412b80061a741958949064a1a9c352824f0256164c096813b11f204fe3c48b7c82770a7c09c8b2f0a02124c48e4139937e124c4bd412d93362f5c46a412b80061a7419589490dfa0c9432d812b025a140423f8992825b1a9432d82a5165e06cc4e0412b8366235a091c517118e16aa08dc83111f1010e10680428233075408c407b854a01ea051cbd30145010e0f9804282330a9c0e0411782ee332208ac6a3022904462b78a3c820f2b6c11b40fb8b3e104a04dc6a51585011e04d8046814b1a8c05240f78d52172207ac59f06a501ee56d807a80571c44015404584020112074c2a70f9d034e17d86e081a3145c13c40cf8d521e7a066c6071469032e14e8ba281770a94364831d03160b1418a8a7f0f2a047c06f81a90796051c04089ec817300ec0858086816707cc4dd40b18c362274140801880ab044c023847713b201544dd40a78e1e1be204ec5b303b60dd407c809f0db1026e3898cb2803315bc30d85ef0d6a2be455781e3175e216c142827507e6282c52c8bcd0e0a00d40ce832d0031022e3bc81e880bf017c04540699672294c56a4067980a009c0d381e080cb0b9c45d405989de1c9202ac427009b1ad451f40498d2610fc020848d139e260c5fa810680831234067401f941e05c200cc89503d1000e008800705e60bec17f82e900ca244c47a892f053a00640018985003e1c442dd841d008207cc16b40418e22107447a85bb053a010416182d7008707bc104804880831c44015843f0b760a744588113057a0164020804301d1012632b86590c0618c2020c0290081010e03b841d0e2202d405d82dd07fe05e462284d909a61ba437780130d0e17643274041883a16ec02a83b308ea0e4200fc065000e0bfc001898505f623d4179891305d224bc00c829d134222bc4b68113002210fc4ed827d003e275c0f985a9079211d416d82df192200841c089bf064a03b427d82c3084e252419e81b903b62e64360824d13a20cd43fc87f10be631dc0a5401f85fe0bec47a82f3122609f4368811300d209f44e883350be615bc51e83d50235000e00382ff00ca0bec47a82f312260ba449780190da20a744588113002210fc1c9804113b61c44024809d0056274419a82f7063a25240c08043058606e40c181d9000607cc16d8c911522298419e4003819a0d7c21f89d70162143400f852f0006205c5a18a19042226fa021c113087e010c0f98020808703341af8113087e275c058850d003e000c010401f80ce073c021801f1815000e1af81e5013614344d088af12da000c3f187ed0fd2282c3b78a010e1629e429786210bfe090c0ad8155097604e44fc400386be079404d89a1115e25b42228449099a12ec33b842b009a000c40e87d90c421c2a04dc50d037e069444c404185fe0bec47a82f312260ba449786d1053a09f402082c105860bdc0dc81db13a2060467c895680830bfc17d88f505e6244c174892f022610fc020802080d3076c15c81810b0d010617f82fb11ea0bcc48982e9125e09f4368811303e6275c0c0858701620ae40dc81db13a20cd43914021853a0b6c16f8c91016a2f1408f833d01d2098c01082188033001c17482ff00ca24bc179891305f623d40898011033e1ad402089db003201a44c281db053a0b0c0628693048e133c43087e7175a11d44df4069853a076c16180c5057e16bc089839301f207cc1c78181048e133c69b8a3f10ce21844df84250ede1f9c0ab844502660d642a485450c12180433d81af06421f1418d84f316c50066032800705fe01044ed8113033e1ad4174892f05e6244c14e82fb11ea22c44e880190b4607cc16d82df19220c9407684b50436060c5a18205137d006600382ff00ca274404d800705fe01944eb8019002201044ed8985083a0bec47a85bb022601a40cf40598b7612d402c81ef043501662dd84b500b2021a034c6b5000e0bfc03289d71556216c52c815f10c2204c2fe850d0d260ba449782f312260a7417d88f500220b0c0dc81d303060764298836506ce0d640538a59130a275c35a8069064a1c14383862108ea))))) (q (q (q (ReplayFast.packedGroup 6 0x25e448389b1135226bc032809c825702cc00186a71259048e3898c52817b0cb405e89230166000c096892c817b044c15280490df2011c3898477131e000c4bc89b1135e15e4091404985f60e9405e88e8803300141798018808b272c4c3871913ba32cc5fe4019809211c400c80051a7a006448a80b111ee27044c3812b13960014089805113ba01145fe412b8906012200cc049003211c400284231372001402480b111de120c4e1897f09ce1a943c98c311742198440089cd0fde0e82091c27d0245006600c80b1000a04ac012800482570ba446d4019809211c4058869100920064241812b174223b43c988ea825726ec3c989c48033120c3488019000a04ac08981390f2601444754139800a044c02888ec8257271c3c989bc802f039406e801681630bec0024049800a0bcc0028113009202c4017890a816304ac0248005022602c435186a7092e04ec4d789230272011209dc6a70d4602cc09d89d91262277409cc5a103e6347c14e8138827702cc089813b00a2273a09dc02501661a9435186690cb607fc089829d027613044cb835f070904ee4e389c50b7207cc68f813983862d0c315855e816304ac002811300a202c2095c049000a04e40958005171e00140898033000a19a432d82fb11de238c476835f0982265a09ccb8f0166000c4e788f313ba19943338bf504d9012600280490272044c0284139809202c423b80c081630014001890712f226b44d8858517ee000c4da86911362011405889ae80930014024812b025b080423b898e825704540024049822a1a8c09089b111e6275402489dc824302cc5c7411580062e3a060cbab01662c5a011c5191735001601188d5000a244c127802d090a0302074c7010aa1030601180051226093c00389b28047001404180228117022c3ea40a38f4a282c52c8309019e057c1b4408388fe12445be802c8047001401188b71172093c00188c90106235c55b848708e20e3424188cd16960504469813911a2169c0f98cf70a3a03042748838810722e412780031192120c46684711982232a011c2f1117100161578083000a008c05189b3125e1a9c09f40a38046122c15780830046001449186a701d1008e00282af0106232401188d480cb07941c185790229008e03288b711760cb42418471090e233446588c309ce028c46b8189024222f460481950045048608f84fb01ba1cba051c483119a11c404d88ca800b0abc0418121014626cc2398485184a0012051c2af01060484051848b11d2283409589ae8243028c15780831192235445b8487118604b446b8b4b0906234c5d088cd08e2234409088ca825b04b445b40198d221a8c00c412d853a120c23888cd1196003c69480bf0fca233a051c2af010607fc051813b025904fe242802c8277028c0ff82af010612440fc848b08fe2eaa095c6a301d3124401640a3855e020c09588c911aa235c05188d112a6234c14084710906233414e88cb01d202fc3e182c0817f039406e88388147120c46688bf10ee0a74351813b11a6121c3868a9f1186314c238856d119e232c0c484e707062aec05f804b0c4218943e3880116f6028c0ae813f14760b0209fc29d01ca03742288c05107206c413582ab067904ee24188cd027311c424388cb0242230a096c9b3090a04ec0fc412b825607fc1578083025a07e43528139136604ee2398c24827311fc671412d82560abc041812c825704ac368829d055e020c46488d511a204e410085a1119a11c466586b1119634a446785170ac61914314854106e2115c51586cd06420b0209cc6b50da2234c24188cd0e32121c53988c30292233a095c2af01061a8c095802d025b124424289b282570abc04188c911aa121c4618581090623340c484c90d4611c4465838309ce140c02588008247186c35186b5036617dc32f863f0fd620cc19283e6822f037c0ef82c2818b1a74001409583b2025201bc037006a1552041c0030cca1a8c35380831226235461288b113ae24bc082847908fa0a744f08d25164a0b744e4898511ea2b040fb80c513a2045c4ef81ad0299045e4d0896d115e0722062c11705860b0419e83110245020e00186a50166020c09c89530255020e0018083029622e2041c0030d4e1a9433486650cb6020c0598147027204ac2d082010d620314506849317c211fc4758ba9136e256444d898d138207242608a9d1372218428b87e70ac6110c32287d0818b19a433288d7119a04b42608a9d177e219c43080c50f761f9c64389ef119e076c1cd88b6825704ac4c5413991a611fc4de40838656252419683250036051c041813f0275020e196801b028e1bfc352832b12920c940418138828f051c2f14139854a0b7409c86650cb6053c5978b07136d053e332865b160e2332041c01b0656252419280b301060a940a7408380360cb404185e2829f053c0a88b2f184a080458b415191a6080446a414f93162cbc4c741399382041446b40b381660bfc09c80b300060be41798b7d1a5a11dc489413981660bfc02040c985d224ba020c041019224bc17480b2819302cc001865b0cd21a943538993142211dc0c0891d02a6249a020c139008202cc089843f019223d400186a3184a275c0f9802109f60662064c139008202cc001865b0cd21a8c352805f0192053c0c0815108f62e8447188ed02a710345f984c314f9) (ReplayFast.packedGroup 6 0x39406e800f105501060158949002e01044ed404d853a0422023c2e902120a744974041802e0cac4c286c113a226fc03489d70b0a011461288af12da0014089827d0be606041748347018e24bc3d98663051e19d40f988110a56301436e4025802e3094012402b8032011400b829f063a00ac4ed8041021226ca022c0170089009600189b2802f005c0028025005f044c179802f1a5900962418046802f011c238805f008e00140898017013a00f4012800f0179005e002805f0226014400b404b863a13ec22a86f4802f001400c805f008e120c0258113009a260c58b89bd139e271c273818d009e25243608c09128e012443688730962003c0c788110f9a005c5ba8c8708b206e41ac8ba113aa14342b983830a5e198422e404f89ba005c27d404d8032017c0238483009600140268949009e25ec4be8c09031a3122027c483004a0e3402785a70791013e36088430b0a17cc13e83db16d62712026c1130d920c7414f80670049011e02f8019009a013c02680470009013602f8019000a013405386f903b60294386811f129202dc4d589b1016226bc0688beb114a1bac01482c68163063403bc27d0b0d013602f804b003200140268b4b016201da05bc0b3000604ac351829d13aa347c5a88cf513c102c605889ad135626c42c280d2816302cc001812b0d462e844ea40a5800a044c24b404d80be012c00c870f08ee32cc052898f000626a44d689af016225243608069009902c6364831d053e047c27d86f507e21bcc30784d3016e004c2eb831880bf02c400c805f018211c447440d38be609f45b540c18166000c47986a312a623c203bc9790166260a02fc04b0032001402f80770e1a314a03bc2fb018223b40c68076818323ac3528003090623a203bc8eb11da139c471838d11e6258c590859b0a2e158c4008a590251017e0258019000a017c4a48a4f00ee030417d88ef11ca21ec46f88eb11da1a940c684e7181221d443987bb0f9a202428280f1081e0d1c139895311e215d41c18abb09c2118c3108c1c818301dc17d88eb11e623b42738c09031a065203bc483022601dc24b40a59752000c4bc40898182000c4d8407780ee04b408a40778182045202fc05f0749019e5f182c5031e30140d38b92808f2df4023405f8226012414f831d17c6019c162404b8032012c002404f809e093c23b82e2809f241c0598b4b1221013650289b08097044c179804900be0e94017890b00a211dc24180c1008f000c2e840198032034c00c8047009a244a023c019009601dc0238089009d022e07280dd1055013e00c804f008d022614e81db05860afc08c829d116203a409f89b306222e4a03bc019000a02e40258019130a011c03b89bf071a1c744eb80e913660e0c002811303b60a7416180e501ba20ac0f5818101f215b42d789db014a1ec45334077808e0064192832b12920a9409f832b12920a94192804700960064002811305e603a448989b303b60b0c07280dd105607ac28d8a9301f206dc08785af045e01dc02e828d0431019617d88f48097006400280c9008e0064025804f81d226cc00c81230009012e0238019009627244ef89d1130a013c03282a5000a063434886b5116222bc4b682f3027e13dc489833b010e02246508b070bfa257c42d8a6f13b62964202808b13ae1a8c5f74065809e011c00c89d1000a019405c404f808e001400c898513a2277c192813901720a945a8804f13ae076406a813b136504fe00282f301d2013c48989b303b204ee07282c28273006402589c913be274434880fb8f2626fa025c01913a200140258949008e03ec4d982e9125e048e1798913053a0c84084ca39163903ee00c89df130a00141af8c0681d302cc4ed81ff000a0bcc00189130d46309414e89d713c207cc2d1808b02120a1c0c1821a8097006402580d3925e0ba4002404b8032274402380050032012c05cc2f3122501361798004809700644ef89850096019402684f7054a02cc4ed808b01aa275a045c1ff13c207cc2d181090172060c68c4065854a0b240ff801913be1a4435a8985134225b40028113137e30941c685fd1556216c4308a0b14b2204c5c3870509da185403289d703e630142bd856880cb14342b9815f019e20d43108529037e0d74045404b854a00644ef8985064a2d444eb804b137e0354026c46d1365012e152832516a2275c2b9850d0d460e0c555885b141603a402540478032011605888f48033001400c8047130e01344e58065008a034c69e847101f626d4582800281a7063408989c11296139c4398809164201444ee4045808a34f416880d2808b270408980510089034e582800308e226d2026c047009a120c4da4065808e326c002404d800611dc565404780320014032804d008d02f62d981db190e115c07280dd06ae151204dc6090a81011e03280470032001423880bd12920cac04d40bd809211c41c680bd0b36145c2b1861508e2034c5c180f38d6a139c0798c7e817b02f4238809b85f62e0c04d88ec817b11c419282a50179034e17d88ec817b263c17d8b8305ba238c47688f109ce0e0c076872b18610196241804680930ba40694047808e00640028049009b044c37c80510e3101260028b8f000619a4026404780320014024894906560bcc089804680930bcc08980bd008f012401286b50246011c23b898f0006)) (q (ReplayFast.packedGroup 6 0x746247802c8397106c01641c9890a00b20e1c4d700590706388802c8377120401641b387ee0fe435987028363005c17a89a0835f14342b9819c835b1fbc505845d035319cc0ce41a783122f4a0d2c025131106761fa83f90aa1066613e89b0832b038c16141938552085a016c02d119a005c24d41918b6a2c9a016c01713921a7401641778a3605da0c7c07f0d0d04463038110822f0a7408b418d8a360852095c0f9026e10d409540fb81f60a9c343418b974e0b6a02fc4db09aa313a01dc03b00bd061601d8b74827700ec09d40f5807603d20c1c03b1725060601d8b6482f700ec25a417980760d420bbc03b06ad059e01d83ca82c700ec1e6416180760d520afc03b0781055e01d844e810f00ec0434153805e20e40a8802d090a02f2033c31d00cd054634e80028153254405440a3814602a2052c0a50151053e4f080a8829b2d44054414b8e3a02a2068c0d10151024604880a8829314740544147976602a20a2ca43015104fe47f80a882772a440544139963e02a209bc921015104b654780a881eb03d4054403f807e02a2095c3bf015104a614580a8824732cc054412195fe02a208acc210151044651b80a8821f07dc054410b83da02a2084c1f50151041e31580a881f7147c05440f983e602a2079c5a3015103a62cf80a881ab167405440d38a9607f2064c56b0151031e2b480a8818b159c05440c18ac602a2042c54b0c5901fe28b80a880fb152c1c740758b3202a201ec54b0b8500ee00186ab13c601fc03e888500760c1419e87948077221403f807d00ea00f401d8085172102f601288468177014c20f404783d6011a05cc1db0a9102de1518a8081631b0430e40a9815200944d740a981522714058848511a102c600b82ff13ad02a627c801713ae1a7401682ff11a1010e19b8042814f27dc07740a580b616a410e40a38a2e2caa04fc37703be027c2a3409d8d1e1a2c486409b8d82319a049c2f51171022e2738462811328e4397407785ea000a003c007119101a626a8ac4802f1aac00b40678d921bd2032c68b0be60442030c4c90019017e0ef81d706a9017614e88b480b30bfc17e88b680ab064c01640518d420e0c2be8554809f0d2c1a6846080930dc404d404783aa086a022c3d100260152019c2ff05d20124497402f85fe000a008c62103d2154a002c00711920014008802b135a00cc47488971312000c34e82eb05ea248c483829d08f225cc4d48103063a24f43608047135e00bc247884910aa25e452c87bb008a1c1c0af81270ef20162023c29d13c22ecc07e8846808b2964505815f0146033c14c81e8806726d44d68aab10c2291c017c0030d3a16c4247897880570bf400140058006001c1928005065a248c464832b127a02ec575400780061a740034005800a0046001869d005a00444644025818a000a00dc8bd127e006614e8b2e800b000c513832d06560c9434e82fd0036232447489ad127a248c3c482a516a226a44d7850d0ae2123c4bc838302d61ab43808cbd1091000e00b8005019200140018033090200bc00b8019000a044c0018017008200cc012848106da014430385ad0a922b8c15e8519067e1a62012c01713a201140128051002e272400b8033000611bc4df84e7184a18cc0028181008226844b6839305f600ac47a8d2f063a013c2dd894904e209ec3608c09008e251c4398871178a0af425884c7096e202421a850508b210541d887dd13e61db44eb850f0bd608ac310874880a3005c4e489db002e00cc001846f137e09f400281810032013e02080171a5e0c741a38c1712910136364831d0ded01060028045005e00cc00b89df000a01144e4818d0d6a000c23789bf184a139c6a3832b1292005c02289c90066000c23789bf09ce3094026836d13be00140c68717116213243c98a1d01e6198440088030c2a1fbc507845f01de03b42f085f713b616b42a48041011a150432781df01ba0ab428c8419028a1f12026c01713a200cc00b80451392277c348800308de03ea023c29d0586086c07280dd03d620aa022c0330902000a019c0171366001401980c8808302342d5836f105500ce00b800501d20192012c02f0009008630d80a8802f000c002811300c2005c2438002802f005c00282fb018223a200bc003000a044c0308003090e0084001847b0112008400b80030726001408982fb070a00cc474809311d900860018005022601840018005090e048200bc48d0007001400b80b9002e000c00cc00505d20bec015892f11ea03a44d94003800a005c00c8025063a0084020800280871b0409b84eb15de0c2a020c2e905f624bc47a81990232022a010c00300320c740128017000a044c17482fb125e23d414e813f0332039406e82bd10562a640f58bb3021603e419e85bf00f201740834003802e006418e8025000a044c4d9800305f6008447a402b85f6011c47a40218d461a9c4eb892f03e600840cc40258056252400c8025071a005c612800505d20bec1798003125e23d448989b303b61c7414e82c313ae039406e81811056146c371807713b500ae00b8c25002e006400282e905f60bcc001892f11ea244c4d9831d0099009600b80050172005c0028113093200640228017000a044c01580250082032438884d711620a740278b75058611640ec837d0c16106c02182db192212d45da833c809f) (ReplayFast.packedGroup 6 0x62407e8a510b1201840a781330d5a24fc424885510961b0419587a50f762044186834704722bf2091c31701c6048a030c1c900060a94182848912f601dc484814f0356270435a8060824700944d440b380ba011c34f811301660bd4480809112fe0014345847312f604bc0e486ad038e212460a8936816701740898123000a1a7c02e80fd0552036c528813102da072402a819680bb04944c180b312f204ac3fb80e100ba1d72095c0b312f20a9c17a890101c6074c16141258eba27d409285af0226321c0718004824b044c17a8901053a04ac02981250fee074c0ca8004825704ac3fb80df81be0172095c1eb03a60872023c56d0aee15f42b8898312fe008c02387f700121d72023c57d008e15f42b8897f01fa0aa42b685771306049434f80db14a204c40b6817b043e07bc04c41258046014c3fb812381221d72023c02512f1008e15381eb03aa2f1c023825f02f60404170833b004608ca090c1c902171ab45688bec81df10d40b0408b90921fbc04540d381ba03940af40d18b120032054c0f9026e02e4074812b027e324421a826502f604844ff40618d121a8c2be8060814b17f4077409980aa021a040c29d01f2324409d40418bfe17ac0df80408013076c00480530176045c10e828701a500e60e186f080532bac04c8199007226d44d885f700061a24014857717b500e600180a9000607fc0528aa703b61e6c01c831d053a0c5c08b884703d6185c5e38079078a0dec2e5407996a608cc10c8079010209a409288e6805300a4052c02b11d100a60ff8003014a01fc0ed80e901a2224c0148317154d02960ff8003005623a405280a985fe232201cca8514fe00e4423409983fe000c04c82fd05d60bfc47489231192076c2d781170f36023442340998006026435181ff0bc2181c4da868915f2218452380a9143e25e2054c1ff00060bf447485af03b607e417582ff0586248c46480df01b2016c3b18846814b01fc0ed8191014a1e6c08588468133048c46481ff015226cc04c81f501f22a9a091c20302460bfc4d9420391d20c0405489b282d7139c0b54201839e0d8c29741ff83ee000a0fec38d0181041e083833c83f71a2c295850b03b107e634182a30542064442341f785fe00120fac07f03b603a430b86d9112507b625481ec83b30a74343405f81fa2c92013c05f004e000c03b82fd03a306cc0ed802511d106ce0128906808301044fc41b18082340a0d7c04114f506b6020876c835301043ec4073808201ca0d3c0410fa906960208724833b010425e4145829603e45a1838c817303e40a2405f8006017c01380b5804a2baa02fc67f05860bf433d805f0c1a151c01480270cfe0afc01288e905fe0bac464892301b204640bc405f8d8e1b1407340278d8e1b1433d8371033a017c36286c706e219f401380b509b6116405c8a8b000502e60eb80dd02bd02d636286c706e2009c009801502a5009e36386c50cfa009c00584db08b1017e36286c706e219ec291805f016a16d405c8a5d033902e602f80b50b6a16cc55a40b580be1b1436383710cf615042a281db0171017e36286c706e219ec02f85410a8a2c343068607151202d202fc6c50d8e0dc433d805f033b151c0bfc60d01cf004c00a800b02a5017e2d780e90b661b1436381dd03aa08340ed805f01ce136c05ac01302a5017e36280b50386017c17c8068816b1b1436383710cfa19fc22c800305ea209c45c80b505be0b92073c6c50d8e0dc433e8459039211cc06d837f104102e636286c706e219f430686e50026005400584590fee1224073409b895612b4343409183b61e6a020c041034901b603f81db01d2150a020c0410d3a024403689a507ee0fe41f986b509922952048c17f008101c635085b080df035403f8ae280830104036c00300da0bfc4628473034901b6001809100ee240c1dc83b7076a01c4037806d0352262404d856d0afe15f42bb857111ca25d44ce88a306da181c05c409b81362634048819d1002069a0d4c3f507ee02444c686a90fe6026e4c6800301221aa41fb83f502fe2624346802f084e231422e87f50fde1dcc4248bbd133a026c0e8897482ff07240bf419d8d520fdc1fa81ac81370fcc048857d07ea026c3e383a90d5201dc48183b9076e0ed4038806f00da0fe40ce81af0aae142c45182150406239204dc6a907ee1fbc50581a903e5024604881f512ea000c2c4868b0d3a06c448183f707f2026c18e8939065608c4384409b83ea25d40488003013606cc0d882bf1205026e34e81b112060fe414e829f123e24e42d88ad1013506ce00181f512ea02440fb899d0d3a06e40ec88e50b161624345869d0362240c424884b10a62964408880903661b7c33686c10a5624e42f0831d009a1bcc2588c63038107660fa897501221a740d8890303b2074c3d782a30b62212452c884f064a0534196891e83ef1624345869d03720fdc1fc83f30be629a4543863c81230ee40368071076a0edc03788a3000607dc0fa89750362240c0ed8091014626742f080030362240c1fb83f907e61a742c78a690d82047c49c41f785fa23920fac003004a2624244817f85fe23120b5c6a302d500d601a817e80930f0c02441f38d520e82045c6a50115026e353809a81631a9c058419789f2065a0f8c4f90e3507b627c84f4805b142401641e388da00b20f0c4790059))) (q (q (ReplayFast.packedGroup 6 0xdc01a87f50ee20bac17f80b0806f0e0c000850d0d16162440e8823141620443c788490a520e8c57a8bbd0bfe0bfc20b859716d100d61c1869f0d16162401a8af50f1e214c3564035819e162428681bf038a0bac1c1869f0aa2096401b805b017a1df41a6804f00e605a40f9401b91d622dc23988e8803323240f188ca80231a2c2c4820080031a7c34585890d5a212442588531416204440480ab06920d740c482fd003209cc13d82eb0002006c00883bb01920e5404340118a1a162434f8037034a1de40d785eb15fa06fc008401b8a1a162434f868b0d5a21245058037034a1de41ae834910a6202442588110a06141425b8395035e016c2f581bf15f900060c4869f0b121a2c35688531012000425b84e480031a7c2c4868b0d5a215402082ff05ea0bac00c827303120bf4055836306ba0d7c1a488531012212c408876f1092282c3d2850d0d56006c2a8855307060e5428385050992059400085eb15fa06e411a8083006900060d681a70eee1d440f48001037e035c29a8afc80371a7c2c4868b0d5a062405588531012006c1ca84eb0a0900d6031806b00c2022c474401b8d161a7c2c486ad1096283c055834906ba00641398aab10aa010417f82f505d6062417e836310221dbc4248a5914161fbc3d2850d0a46050c02185eb15fa06fc00d81350069010e0d6877700b6066c0218b5f000a018c04588d7117222f405f84fa8117018423988ea80d70ae445c4063817624c2020c3410031006e0df823d03d200d40aa8777015a02bc04581ac8033062434f85890d161ab442a87bb015614344248a0b10a620241a380190286154c1ca8c968033162434f850d0d161ab44248a0b031221543dd8347016a0bac17e80ab06c60d741a4803710a620244258a0f0f1a01040dc8527037e07a43bc877f033a00640d280630e82036412483990352173c2a84019864a0bfc17a86ab00d60ca40618019003602ee46d88bb0236245a020c5890d3e143434586ad1092282c0c488550f760d1c17582fd01560d741a48037109620443c68afd0bd601040d6877701760684122806303610326064850681b330ac20780c9893a1412061c69f0d5a212450587ef05d602f634f83830aa2096401b805b006a1df4217807308c205a41d040ab831202aa05ac25b0be102ae28685890d3e1a2c356884b102214a405585ff0bd614bc11f81bf038a2124505803710a6202442a87bb068e0bac05a8777008202ec2a981b10e02061a05dc25703d102d634f85890d161ab442588110a1a14a405585ff0bd606b4020c4b70081006647b819f003224c200dc01b1516006445c401b823e006a058c05b16d21cf43be40ab8bfa178434f85890d161ab4429878f1096204442a87bb0a1a0d2c1a489710a5e0e8c0e6823f11fa010425884ff009a0d1c195893280831a7c2c4868b0d5a214c4048c2b0a1a2124505884b102221543b787bb0312141c28180410692079c297823f0e020d1a020c5ff0bd614342c4869f006e1a2c04383950a5e073c121815902b6127c0558040810f143401b81430aa20964113403d853a1a042188435086600ec2a1854706e20db41bb8163071a00f40848087178d02863628648813b04342354099852e0ccc360830b184602c2045c5cd1905021e2ee80c880cb009c37a405f804e063a02ec1bb03c617140fe405b8aa2155412c81e880af1e4c0e44055886210d414e81810586038c0a0818280a703e402f403f807e07240d9403f80c2116c02a80fd020206cc01f8489071a052c02985af0141014e030845b071a052c050817b004602ec413403f80c2005c4898055020203b4486803f010e015c029805d01f204ec10f891102922e141c0808a80a70184273801712260274350805501da15b435688490fde296422f8c090cde23ec63f8707054a0c94029403f80c2139c4868017122602743508055020203f4076803f0ada1ab442487ef14b2117c604866f11f631fc152833900a705340b5861b037a240201fc06108b600fc02d8053071a2404413816b025900fe0f7806108b62bb410e821f037209c40bd82631222019401f86830299017602b890d002e244c04e80610d4206cc2b886ad1092214450587750912240406781e5043e0a24148891080ab06cc02e8a9300aa209c15482dc80ab0624030805d02720b840f2805301c204c4244848b1202244c2be8099100a01844f481390d5221fc47e805509ce2aec47380f1030e1894310815d035d02663548735148e014432f86ac81070c1c338830c80bb018404180f90d520b4c0f781b3016a000c030808301f21aa40f581ef104e017402980e106760264098408381062a640c98826816b036c5288173010e0cf402a81c680bb018427388fb181203dc244805c8107014c192806108b62df404181b312260384098815702de015410c821f010e07742b68339013a048447d406182260184082847d08e602d403e80f5000902d6001806108e602f400c82a90186036405a40bd80c204142398a99017a01840018473004a037c5754047853a053a00cc06103c2000c00c847d00c10066030810502721a7c00c847301d60b84597807d008e1ab416a885309be20245328aea818707840828439018613140b981ec8247036c528406180060544089807712120a7409180051372038c34582c3091207240dc825112f6) (ReplayFast.packedGroup 6 0x1418e829f10b9003e00182ff00061aac01889b5001e01dc48381f1000e001401588e903a20854048818d0d06221c423400f800626d401782fd000a000c35583050062003c47482f505d6241c0e889230122045c081829d062e054c375851b18ba02340f581b70b6a01e41e2837a8097146c0eb8a9a8083129422c403985fa006a01bc02f000d00c601489b2803f00dc47c401b80061aac29081a3053a016400d865b0cba198c344868d0d1623dc47488ef011e038c0e4847311ba00b447580fd024604cc2738c390656007a00dc2ff00361aac29081a3053a0164475802511d2038c24481c911c600c4477802d086a00e43c988f680730a74013816b031d00c635581a3004a23a402c80e30392122447188eb0d4203fc2c4884b141e00c447b84fb11ba0cac08540318992029200dc45b004a006a016c22d0585008621f81fe803f2f2443a401581c600bc05f4013803a23ca005c0150026002c0178838803b007400b89db0042010c0da801713b6273c00f801713b60bd4488829d01c6321c2448761130603f4000814e8043010c00b89db05ea24440ed8021125a321c071801e8043005c17589da803f0bfc469401d80860724469801705fe276a00cc1df01aa2c9a003c00300b2006403b88b9000e000c17586af117602fc16240198032235c0078073119e007c03680628033000c344800f000e0bd402c82eb117222ec14e8021003a22f4467832b00621f0407c8147119602fc5a1872f0585003e00788d7003222f4010c0030d121ad4003815105ea016417588b9117600744678aab162a00c443088d301f2291c03d86ad17161624461401d853a076c18b82bf023202fa00cc00f11ae000c344830505fa22dc00c8031119e013c45d82f51172076c675401980062afc001800f11ae1a24195815105fa22dc00c88d301e61ad400380f9003a233c555885b10c2296452382f50e0a1ab445c86150b12020406383af118500760a581bb03c60e3200cc0030d120cac0a882fd116e1ad40b88097162a216c17588cf14b2010445d400f80061aac0038151003219ec33e86b3004e1b240dd891b119e22f4461868b06561624356884914b21c1430a807711720074305885f11a602fc0f1809705d6017400788ba803b006436488bd02a2000c01388cf0d16001c0dd88c30b121ab403b88b906561acc4248a590e0a185438384df1096204442a87bb123619fc0e182fd116e0074469809705d617cc45d804b0586051c05f401d8382072c32a802d04e21d4a00cc065000e070c00c88cf003a234c00180390cba01342f086050c1a039c13e84330376230c2c7802100fe076455f40218da216dc1958020809b00e4331865d000e070c00c88cf003a234c001815110ee22fc02688bd065609f417e805b116e21d443881db0f761eb43ba80a3068e049c18583090c3615dc0be813d0456089432087eb07b206ba01cc00703860064467801d11a61b44001815103c606ec1c688c30b1e1ab44248a59007230cc010c021117900e600381c30032233c00e80030d562afc03f814b03b200f4219860502fd00760e08c508033001c0e1800302a21a2c00c801d11a6070401c86030c16039c21980771172019c45e86c106560bf445b80f300a2230c2c481e30d5a0e3442487a514b2026438288bb0c2a03e406340518376001a00ec0190039008618e8020809706e40e9872f0a5a02fc21a8cfe80430abc00186ab000e0164044806a803b17cc0a880030d16160c356884b1022001c17582f500b222ec45c829d00aa03ec0fd80bf0db90066001868b02a215c435688510eea006401088d280330544001868b0ae21ab4425881110aa1eec4248a5914161fbc3d2850d000e070c21f88bf038200e42f086030c162bf429480e7003a06fc17a81c5086622e40dd80190096230c45e80510656026409380bc80cb024c001404f85d6000a00fc04f004e007c003800305d602a445d401f804e1b44027801f000e000c35581f111a6021430286f10d9e12c4461840d0312141c40082f514b222e461981db0571007e469800300ca235c3448069003e212a034c0030d122ef403e406580061aac0f880070106019405080688107234c00180930312000c18e88bd04fa161c03ec0b9157d01ce001800702a21a2c17a805905d622e445d831d053a01cc356856d0ae2160c2c480f9029a051c46988c3022a324408380bf00d2031c0c2893a80e7000c17a88b9063a22f419586c105d622ec02c8189000e054443b88bf1092215442987a514b21eec4048bed0e0e1c141a381271196137c30a825304e209f4469807300fa180c375860b0cae039c20188450a0e04cc263830d0456089a03ec615053a194c2018507098e089c31080f9029e11a406340738b7603cc00088c280db000c049800703b608540c68683017e0b0a031c02b116d016e0a880030e0a009c003805b00720704469861b05fa01b445b405b82a21c1c26f800715b2232c218804f03b6028c59c88d3042a16bc0c685190a9202fc1b8836d190e211403e809c809f0164001403f802e244c17f88b9002e244c1758a8b007e23e2021c0251361010605c80f9027e062a018c69d006100de00b89e6806b051407c81288023143434f868b0b1200d401b8010806b143434f868b0b1200d4297803790222ab201ac3830a1a1a7c2c481c5037e)) (q (ReplayFast.packedGroup 5 0x1601180170006001400a81a3000e006414e800d004e003a00cc027006e10cc26a80fb00be0aa40b380e100e1001601b801d000a140400c401d85ea2aa200cc2eb11b5005601b84890051003e023805700890036013806f009210d401e803b00c9002e017801c800f01dc00b8015007e001c4ef800b001e00d417e88f68017010401a8038800f000c005800f000e00a4071806708e6006c643838d0b22013c077804900e6010c22c84b10019001e00180070016007c007c06d00c2012c00c80ef009200ac2ea86108017000c007800b0006001c00fc301006a006a005c06300ba00cc012829d003e012c03480ef0016012404d8167094a084c05b40338066014c02a404180ba018c00f806d0096006402c883b01de03740208c8080e7018c06280c1021e176c317400182ee0002024c04900010096012800080e3215c000402980520002025c04b000100b6016800080df02a40004035806a000200cc0190001017e02f800080db01bc000403d807a0002013c02700010026004800080d70244000406996060002033c11700010196088800080c701fc000406181aa000202ec075000100c60188000807700ec000405b862e000202cc0cd0001015e302800080ab1514000405383be0002027c1d70001011e3068000808714f4000403386ee0002017c5af000100860ed8000803f0db40004015803e00cc0038003001f00e4002c00101c601fc0748b0d03b602442a28011058500060178007000200840e480048003000c0108001000a0bfc00384c90d3a003c35a80430d161224239879312f500461508178801f000c0ff80010d120bac01c804f1252015c03040018006003c0ff800300a60bfc003848903fe000c01c8015063a00440e1818909620bfc00380e308e6015459a8c8700c2074c27381530a0603f4400804714b202cc0008ab88023000c01c81ff05fe001c071818508e611641ac81c900aa2cd4643806106fa074c273815f01fa011c059801101ee2ae202ac00305d61aac0ba8917124a24a45748070802b1abc51c8015023a054a029c0030072000c51381ff0d56067c2e3805501c6321c03081c9130e02540b5805280ab1aac244819e80a3003c001404f85fe233a026c0a70d59003634e86b50019012603f81d880871a2c068400d8d12003201ac029006900262d78008803301fc00c403181ca027a015c0d310bd00a6030814b08b60e32012c3c50091008e0128004801f0bd401f4005800607dc00182ff00062a9c0018007000a010c17e82f511d2241c2d781170122008c4234005800a000c36886ab0c661c540144005805623a4007893d136a000c17a82ff120e) (q (ReplayFast.packedGroup 2 0xdc0e4800305fa00dc000805101c600e4175806b004200b416380cb00621bbc0384001806e014407180170002277c00288f700b6171a002c01700020bf44ef40018006001400086890d3e1324003400185fa00dc02880e30036001401b801300d60024010800b000200b40088054800f00142bb85f70099) (ReplayFast.packedGroup 0 0x46)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478469 : (runProg 6 (evenMask 217) (s2478469,get4 s2478469 0) p2478469).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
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
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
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
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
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
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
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
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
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
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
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
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h14 h22 h28 h32 h63 h64 h108 h122 h123
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u86 := (R u22 Z1076 22)
  have u92 := (R u28 Z1394 28)
  have u30 := (R u32 (R u22 (R u14 Z1514 14) 22) 32)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478469 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3758,(R u1 Z15 1),(R u1 Z15 1)⟩,Z973,(R u101 (R u71 Z2000 71) 101),Z2780⟩,⟨⟨(R u71 Z330 71),Z3904,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u32 Z1200 32),(R u108 Z2260 108),(R u121 Z2942 121)⟩,⟨⟨Z525,Z4022,Z525,Z525⟩,(R u28 Z1414 28),(R (R Z2456 u44 44) u64 64),(R u63 Z3231 63)⟩,⟨⟨(R u32 (R u14 Z770 14) 32),Z4109,(R u32 (R u14 Z770 14) 32),(R u32 (R u14 Z770 14) 32)⟩,Z1765,Z2657,Z3508⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3789,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1022 u92 92),Z2057,(R u63 Z2817 63)⟩,⟨⟨(R u71 Z369 71),Z3926,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u121 Z1270 121),(R u37 Z2294 37),(R u57 Z3002 57)⟩,⟨⟨(R u28 Z563 28),Z4040,(R u28 Z563 28),(R u28 Z563 28)⟩,(R (R (R Z1550 u78 78) u86 86) u96 96),Z2537,Z3321⟩,⟨⟨(R u1 Z823 1),Z4126,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1831,Z2678,Z3585⟩⟩,⟨⟨⟨Z141,Z3835,Z141,Z141⟩,(R u22 Z1092 22),Z2126,(R Z2884 u64 64)⟩,⟨⟨(R u65 Z428 65),Z3947,(R u65 Z428 65),(R u65 Z428 65)⟩,(R (R Z1337 u92 92) u122 122),Z2341,(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨Z637,Z4058,Z637,Z637⟩,(R u32 (R u28 Z1611 28) 32),(R Z2588 u122 122),Z3382⟩,⟨⟨Z873,Z4145,Z873,Z873⟩,(R u101 Z1890 101),Z2696,Z3645⟩⟩,⟨⟨⟨Z247,Z3876,Z247,Z247⟩,(R u71 Z1161 71),(R Z2194 u44 44),(R u57 Z2917 57)⟩,⟨⟨Z481,Z3986,Z481,Z481⟩,(R (R Z1392 u92 92) u123 123),Z2383,Z3187⟩,⟨⟨(R u7 Z713 7),Z4091,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1727,Z2636,Z3434⟩,⟨(R Z913 u86 86),(R u37 Z1912 37),Z2753,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3762,(R u65 Z22 65),(R u65 Z22 65)⟩,Z997,Z2024,Z2791⟩,⟨⟨Z334,Z3908,Z334,Z334⟩,Z1227,(R u108 Z2264 108),(R u57 Z2947 57)⟩,⟨⟨Z535,Z4026,Z535,Z535⟩,(R Z1469 u30 30),Z2485,(R (R u63 Z3235 63) u64 64)⟩,⟨⟨(R u32 (R u14 Z774 14) 32),Z4114,(R u32 (R u14 Z774 14) 32),(R u32 (R u14 Z774 14) 32)⟩,Z1791,Z2661,Z3530⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3801,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u22 Z1030 22),(R u57 Z2070 57),Z2833⟩,⟨⟨(R u1 Z389 1),Z3930,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u121 Z1277 121),(R u101 Z2317 101),(R u57 Z3013 57)⟩,⟨⟨(R u108 Z581 108),Z4044,(R u108 Z581 108),(R u108 Z581 108)⟩,(R u32 Z1556 32),Z2562,Z3331⟩,⟨⟨(R u65 Z843 65),Z4132,(R u65 Z843 65),(R u65 Z843 65)⟩,(R Z1843 u44 44),Z2683,Z3593⟩⟩,⟨⟨⟨Z160,Z3858,Z160,Z160⟩,(R (R u22 Z1100 22) u30 30),(R Z2141 u44 44),Z2894⟩,⟨⟨(R u14 Z447 14),Z3951,(R u14 Z447 14),(R u14 Z447 14)⟩,Z1341,(R u14 Z2345 14),(R u121 Z3138 121)⟩,⟨⟨(R (R Z649 u69 69) u78 78),Z4062,(R (R Z649 u69 69) u78 78),(R (R Z649 u69 69) u78 78)⟩,(R u37 (R u1 Z1666 1) 37),(R Z2593 u122 122),Z3388⟩,⟨⟨Z880,Z4150,Z880,Z880⟩,(R u101 Z1896 101),(R u37 Z2710 37),Z3653⟩⟩,⟨⟨⟨(R u22 (R u14 Z267 14) 22),Z3880,(R u22 (R u14 Z267 14) 22),(R u22 (R u14 Z267 14) 22)⟩,(R u71 Z1169 71),(R u108 Z2205 108),(R u57 Z2921 57)⟩,⟨⟨(R Z488 u78 78),Z3990,(R Z488 u78 78),(R Z488 u78 78)⟩,(R u32 (R u28 Z1400 28) 32),Z2389,Z3194⟩,⟨⟨(R u7 Z723 7),Z4095,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1735,(R Z2645 u123 123),Z3452⟩,⟨Z938,(R u101 Z1933 101),Z2758,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3776,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1006,Z2030,(R Z2803 u86 86)⟩,⟨⟨(R u7 Z341 7),Z3916,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u57 Z1242 57),(R u108 Z2268 108),(R u57 Z2951 57)⟩,⟨⟨Z545,Z4030,Z545,Z545⟩,Z1477,(R u57 Z2497 57),Z3304⟩,⟨⟨Z791,Z4118,Z791,Z791⟩,Z1817,Z2665,Z3563⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3824,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R (R Z1072 u69 69) u86 86),(R u121 Z2093 121),(R Z2858 u127 127)⟩,⟨⟨(R u1 Z398 1),Z3934,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u28 Z1290 28),Z2329,(R (R (R Z3100 u92 92) u122 122) u123 123)⟩,⟨⟨(R Z593 u92 92),Z4048,(R Z593 u92 92),(R Z593 u92 92)⟩,(R u63 (R u32 Z1563 32) 63),Z2566,Z3338⟩,⟨⟨(R u65 Z853 65),Z4136,(R u65 Z853 65),(R u65 Z853 65)⟩,(R u108 Z1859 108),Z2687,Z3614⟩⟩,⟨⟨⟨Z179,Z3862,Z179,Z179⟩,(R u7 Z1135 7),(R u108 Z2147 108),Z2907⟩,⟨⟨(R u14 Z458 14),Z3955,(R u14 Z458 14),(R u14 Z458 14)⟩,Z1367,(R u14 Z2349 14),Z3158⟩,⟨⟨(R u14 Z665 14),Z4083,(R u14 Z665 14),(R u14 Z665 14)⟩,(R u101 (R u65 Z1692 65) 101),Z2615,Z3415⟩,⟨⟨Z884,Z4155,Z884,Z884⟩,(R u101 (R Z1904 u69 69) 101),Z2722,Z3661⟩⟩,⟨⟨⟨(R u7 Z316 7),Z3884,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1182,(R u108 Z2252 108),(R u57 Z2925 57)⟩,⟨⟨Z503,Z3994,Z503,Z503⟩,(R u32 (R u28 Z1405 28) 32),Z2404,(R Z3205 u122 122)⟩,⟨⟨(R u71 Z742 71),Z4099,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1755,Z2649,Z3467⟩,⟨Z950,(R u101 Z1939 101),Z2765,Z3718⟩⟩⟩,⟨⟨⟨⟨Z35,Z3783,Z35,Z35⟩,(R Z1017 u92 92),Z2049,(R u63 Z2808 63)⟩,⟨⟨(R u71 Z362 71),Z3922,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u57 Z1253 57),(R u108 Z2274 108),(R u57 Z2955 57)⟩,⟨⟨(R u28 Z552 28),Z4036,(R u28 Z552 28),(R u28 Z552 28)⟩,Z1498,(R u121 Z2519 121),(R (R Z3314 u96 96) u127 127)⟩,⟨⟨(R (R Z810 u78 78) u96 96),Z4122,(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,Z1822,Z2674,Z3575⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3829,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u22 Z1080 22),(R u121 Z2106 121),Z2865⟩,⟨⟨(R u65 Z421 65),Z3942,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1319,Z2335,(R u57 Z3111 57)⟩,⟨⟨(R u14 Z605 14),Z4054,(R u14 Z605 14),(R u14 Z605 14)⟩,Z1590,Z2577,Z3352⟩,⟨⟨Z864,Z4141,Z864,Z864⟩,(R u37 Z1880 37),Z2691,Z3618⟩⟩,⟨⟨⟨Z186,Z3868,Z186,Z186⟩,(R u7 Z1148 7),(R Z2168 u122 122),Z2911⟩,⟨⟨Z469,Z3981,Z469,Z469⟩,(R Z1388 u92 92),Z2369,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨(R (R u14 Z676 14) u30 30),Z4087,(R (R u14 Z676 14) u30 30),(R (R u14 Z676 14) u30 30)⟩,Z1712,Z2620,Z3425⟩,⟨⟨Z904,Z4160,Z904,Z904⟩,(R u37 Z1908 37),(R u101 Z2738 101),Z3670⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3896,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u22 Z1195 22),(R u108 Z2256 108),(R u57 Z2929 57)⟩,⟨⟨Z519,Z4017,Z519,Z519⟩,(R u28 Z1410 28),Z2435,(R Z3210 u122 122)⟩,⟨⟨(R u71 Z751 71),Z4105,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1759,Z2653,Z3501⟩,⟨Z964,(R u37 (R u7 Z1974 7) 37),(R u22 Z2769 22),Z3724⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3759,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u28 Z978 28),Z2011,Z2781⟩,⟨⟨(R u71 Z331 71),Z3905,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1201,(R u108 Z2261 108),(R u121 Z2943 121)⟩,⟨⟨Z526,Z4023,Z526,Z526⟩,(R u28 Z1418 28),(R (R Z2458 u44 44) u64 64),(R (R u63 Z3232 63) u64 64)⟩,⟨⟨(R u14 Z771 14),Z4110,(R u14 Z771 14),(R u14 Z771 14)⟩,Z1773,Z2658,Z3515⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3791,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1023,Z2059,(R u63 Z2821 63)⟩,⟨⟨(R u71 Z370 71),Z3927,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u121 Z1271 121),Z2299,(R u63 (R u57 Z3010 57) 63)⟩,⟨⟨(R Z568 u44 44),Z4041,(R Z568 u44 44),(R Z568 u44 44)⟩,(R (R (R Z1552 u78 78) u86 86) u96 96),Z2541,Z3322⟩,⟨⟨(R u1 Z828 1),Z4127,(R u1 Z828 1),(R u1 Z828 1)⟩,(R Z1839 u44 44),Z2680,Z3586⟩⟩,⟨⟨⟨Z156,Z3839,Z156,Z156⟩,(R u22 Z1095 22),(R Z2138 u44 44),(R Z2885 u64 64)⟩,⟨⟨Z436,Z3948,Z436,Z436⟩,(R (R Z1338 u92 92) u122 122),(R u14 Z2342 14),(R u57 Z3124 57)⟩,⟨⟨Z638,Z4059,Z638,Z638⟩,(R u32 (R u28 Z1612 28) 32),(R Z2589 u122 122),Z3384⟩,⟨⟨(R u22 Z875 22),Z4147,(R u22 Z875 22),(R u22 Z875 22)⟩,(R u101 Z1891 101),Z2698,Z3647⟩⟩,⟨⟨⟨(R u22 (R u14 Z261 14) 22),Z3877,(R u22 (R u14 Z261 14) 22),(R u22 (R u14 Z261 14) 22)⟩,(R u71 Z1163 71),(R Z2195 u44 44),(R u57 Z2918 57)⟩,⟨⟨Z482,Z3987,Z482,Z482⟩,(R u32 (R u28 Z1395 28) 32),(R u63 Z2385 63),Z3188⟩,⟨⟨(R u7 Z714 7),Z4092,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1728,(R Z2641 u123 123),Z3439⟩,⟨(R Z915 u86 86),(R u37 Z1913 37),Z2754,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3763,(R u65 Z23 65),(R u65 Z23 65)⟩,Z999,Z2025,Z2793⟩,⟨⟨(R u7 Z337 7),Z3912,(R u7 Z337 7),(R u7 Z337 7)⟩,(R (R Z1229 u86 86) u96 96),(R u108 Z2265 108),(R u57 Z2948 57)⟩,⟨⟨Z538,Z4027,Z538,Z538⟩,(R Z1470 u30 30),Z2488,(R (R u63 Z3236 63) u64 64)⟩,⟨⟨(R u32 Z775 32),Z4115,(R u32 Z775 32),(R u32 Z775 32)⟩,Z1799,Z2662,Z3531⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3806,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u22 Z1032 22),(R u57 Z2074 57),Z2839⟩,⟨⟨(R u1 Z392 1),Z3931,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u121 Z1279 121),(R u101 Z2320 101),Z3052⟩,⟨⟨(R u108 Z585 108),Z4045,(R u108 Z585 108),(R u108 Z585 108)⟩,(R u63 (R u32 Z1557 32) 63),Z2563,Z3333⟩,⟨⟨(R u65 Z845 65),Z4133,(R u65 Z845 65),(R u65 Z845 65)⟩,(R Z1844 u44 44),Z2684,Z3595⟩⟩,⟨⟨⟨Z161,Z3859,Z161,Z161⟩,(R (R u22 Z1102 22) u30 30),Z2142,Z2896⟩,⟨⟨Z450,Z3952,Z450,Z450⟩,(R u28 Z1344 28),Z2346,(R u121 Z3149 121)⟩,⟨⟨(R u14 Z654 14),Z4063,(R u14 Z654 14),(R u14 Z654 14)⟩,(R u37 (R u1 Z1672 1) 37),Z2594,Z3390⟩,⟨⟨(R u22 Z881 22),Z4151,(R u22 Z881 22),(R u22 Z881 22)⟩,(R u101 Z1898 101),(R u37 Z2712 37),Z3654⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3881,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u71 Z1172 71),(R Z2222 u123 123),(R u57 Z2922 57)⟩,⟨⟨(R Z491 u78 78),Z3991,(R Z491 u78 78),(R Z491 u78 78)⟩,(R u32 (R u28 Z1401 28) 32),(R u63 Z2392 63),Z3199⟩,⟨⟨Z728,Z4096,Z728,Z728⟩,Z1750,(R Z2646 u123 123),Z3454⟩,⟨Z945,(R u101 Z1934 101),(R u22 Z2760 22),Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3778,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1008,Z2031,(R Z2804 u86 86)⟩,⟨⟨(R u7 Z343 7),Z3919,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u57 Z1244 57),(R u108 Z2269 108),(R u57 Z2952 57)⟩,⟨⟨Z546,Z4031,Z546,Z546⟩,Z1494,(R u57 Z2499 57),Z3307⟩,⟨⟨Z802,Z4119,Z802,Z802⟩,Z1818,Z2666,Z3570⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3826,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R (R Z1073 u69 69) u86 86),(R u121 Z2096 121),Z2859⟩,⟨⟨(R u1 Z404 1),Z3935,(R u1 Z404 1),(R u1 Z404 1)⟩,(R u28 Z1291 28),Z2330,Z3105⟩,⟨⟨Z599,Z4051,Z599,Z599⟩,(R u63 Z1566 63),Z2567,Z3339⟩,⟨⟨(R u65 Z854 65),Z4137,(R u65 Z854 65),(R u65 Z854 65)⟩,Z1867,Z2688,Z3615⟩⟩,⟨⟨⟨Z181,Z3863,Z181,Z181⟩,(R u7 Z1139 7),(R u108 Z2154 108),Z2908⟩,⟨⟨(R u14 Z459 14),Z3956,(R u14 Z459 14),(R u14 Z459 14)⟩,Z1378,Z2358,(R Z3179 u64 64)⟩,⟨⟨(R u14 Z670 14),Z4084,(R u14 Z670 14),(R u14 Z670 14)⟩,(R u101 (R u65 Z1698 65) 101),Z2616,Z3420⟩,⟨⟨Z892,Z4156,Z892,Z892⟩,Z1905,(R u101 Z2729 101),Z3663⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3885,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u32 (R u22 Z1184 22) 32),(R u108 Z2253 108),(R u57 Z2926 57)⟩,⟨⟨Z506,Z3995,Z506,Z506⟩,(R u32 (R u28 Z1406 28) 32),Z2409,(R Z3206 u122 122)⟩,⟨⟨(R u71 Z745 71),Z4100,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1756,Z2650,Z3477⟩,⟨Z952,(R u37 (R u7 Z1962 7) 37),(R u22 Z2766 22),Z3719⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3784,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1018 u92 92),Z2051,(R u63 Z2811 63)⟩,⟨⟨(R u71 Z366 71),Z3923,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u57 Z1254 57),(R u108 Z2275 108),(R u57 Z2956 57)⟩,⟨⟨(R u28 Z554 28),Z4037,(R u28 Z554 28),(R u28 Z554 28)⟩,Z1499,(R u121 Z2523 121),(R (R Z3315 u96 96) u127 127)⟩,⟨⟨Z811,Z4123,Z811,Z811⟩,Z1824,Z2675,Z3578⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3830,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u22 Z1083 22),(R u121 Z2109 121),Z2869⟩,⟨⟨(R u65 Z422 65),Z3943,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1320,(R u14 Z2336 14),(R u57 Z3112 57)⟩,⟨⟨(R u14 Z606 14),Z4055,(R u14 Z606 14),(R u14 Z606 14)⟩,Z1591,Z2580,Z3353⟩,⟨⟨Z868,Z4142,Z868,Z868⟩,(R u37 Z1885 37),Z2692,Z3619⟩⟩,⟨⟨⟨Z187,Z3873,Z187,Z187⟩,(R u7 Z1149 7),Z2170,(R u57 Z2914 57)⟩,⟨⟨Z470,Z3982,Z470,Z470⟩,(R (R Z1389 u92 92) u123 123),Z2372,(R Z3183 u30 30)⟩,⟨⟨(R (R u14 Z678 14) u30 30),Z4088,(R (R u14 Z678 14) u30 30),(R (R u14 Z678 14) u30 30)⟩,Z1723,Z2624,Z3427⟩,⟨⟨Z905,Z4162,Z905,Z905⟩,(R u37 Z1909 37),(R u101 Z2740 101),Z3689⟩⟩,⟨⟨⟨(R u71 Z322 71),Z3899,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u32 (R u22 Z1196 22) 32),(R u108 Z2257 108),(R u121 Z2939 121)⟩,⟨⟨Z520,Z4018,Z520,Z520⟩,(R u32 (R u28 Z1411 28) 32),Z2437,(R u63 Z3225 63)⟩,⟨⟨Z758,Z4106,Z758,Z758⟩,Z1760,Z2654,Z3503⟩,⟨Z966,(R u101 (R u71 Z1988 71) 101),Z2770,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3760,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u28 Z981 28),Z2022,Z2784⟩,⟨⟨(R u71 Z332 71),Z3906,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u32 Z1202 32),(R u108 Z2262 108),(R u121 Z2944 121)⟩,⟨⟨Z529,Z4024,Z529,Z529⟩,Z1447,(R (R Z2460 u44 44) u64 64),(R (R u63 Z3233 63) u64 64)⟩,⟨⟨(R u32 (R u14 Z772 14) 32),Z4111,(R u32 (R u14 Z772 14) 32),(R u32 (R u14 Z772 14) 32)⟩,Z1787,Z2659,Z3519⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3792,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u22 Z1025 22),Z2064,(R u63 Z2824 63)⟩,⟨⟨Z386,Z3928,Z386,Z386⟩,(R u121 Z1274 121),(R u101 Z2310 101),(R u63 (R u57 Z3011 57) 63)⟩,⟨⟨Z574,Z4042,Z574,Z574⟩,Z1553,Z2557,Z3327⟩,⟨⟨Z833,Z4128,Z833,Z833⟩,(R Z1840 u44 44),Z2681,Z3589⟩⟩,⟨⟨⟨Z157,Z3840,Z157,Z157⟩,(R (R u22 Z1097 22) u30 30),(R Z2139 u44 44),Z2887⟩,⟨⟨Z440,Z3949,Z440,Z440⟩,(R Z1339 u122 122),Z2343,(R u121 Z3136 121)⟩,⟨⟨Z644,Z4060,Z644,Z644⟩,(R u32 (R u28 Z1623 28) 32),(R Z2591 u122 122),Z3385⟩,⟨⟨(R u22 Z877 22),Z4148,(R u22 Z877 22),(R u22 Z877 22)⟩,(R u101 Z1892 101),Z2699,Z3651⟩⟩,⟨⟨⟨(R u14 Z262 14),Z3878,(R u14 Z262 14),(R u14 Z262 14)⟩,(R u71 Z1165 71),(R u108 Z2198 108),(R u57 Z2919 57)⟩,⟨⟨Z486,Z3988,Z486,Z486⟩,(R u28 Z1397 28),Z2386,Z3192⟩,⟨⟨(R u7 Z720 7),Z4093,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1729,(R Z2642 u123 123),Z3443⟩,⟨Z917,(R u37 Z1915 37),Z2755,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3764,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1000,Z2028,Z2796⟩,⟨⟨(R u7 Z338 7),Z3914,(R u7 Z338 7),(R u7 Z338 7)⟩,(R (R Z1232 u86 86) u96 96),(R u108 Z2266 108),(R u57 Z2949 57)⟩,⟨⟨Z540,Z4028,Z540,Z540⟩,(R Z1471 u30 30),(R u57 Z2490 57),Z3301⟩,⟨⟨(R u32 Z777 32),Z4116,(R u32 Z777 32),(R u32 Z777 32)⟩,Z1813,Z2663,Z3534⟩⟩,⟨⟨⟨Z87,Z3820,Z87,Z87⟩,(R Z1049 u5 5),(R u57 Z2076 57),(R Z2853 u127 127)⟩,⟨⟨(R u1 Z395 1),Z3932,(R u1 Z395 1),(R u1 Z395 1)⟩,(R u121 Z1280 121),(R u101 Z2322 101),(R (R Z3073 u44 44) u64 64)⟩,⟨⟨(R u108 Z587 108),Z4046,(R u108 Z587 108),(R u108 Z587 108)⟩,(R u63 (R u32 Z1560 32) 63),Z2564,Z3335⟩,⟨⟨(R u65 Z847 65),Z4134,(R u65 Z847 65),(R u65 Z847 65)⟩,(R u108 Z1846 108),Z2685,Z3596⟩⟩,⟨⟨⟨Z162,Z3860,Z162,Z162⟩,Z1129,(R Z2143 u44 44),Z2900⟩,⟨⟨(R u14 Z453 14),Z3953,(R u14 Z453 14),(R u14 Z453 14)⟩,(R u28 Z1347 28),(R u14 Z2347 14),(R u121 Z3150 121)⟩,⟨⟨(R u14 Z659 14),Z4079,(R u14 Z659 14),(R u14 Z659 14)⟩,(R u37 (R u1 Z1677 1) 37),Z2595,Z3394⟩,⟨⟨(R u22 Z882 22),Z4153,(R u22 Z882 22),(R u22 Z882 22)⟩,(R u101 Z1899 101),(R u37 Z2714 37),Z3656⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3882,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u71 Z1174 71),(R u108 Z2250 108),(R u57 Z2923 57)⟩,⟨⟨Z493,Z3992,Z493,Z493⟩,(R u28 Z1402 28),(R u63 Z2394 63),Z3200⟩,⟨⟨(R u71 Z733 71),Z4097,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1752,Z2647,Z3456⟩,⟨Z947,(R u101 Z1936 101),(R u22 Z2762 22),Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3780,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1009,Z2034,Z2806⟩,⟨⟨(R u7 Z344 7),Z3920,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u57 Z1245 57),(R u108 Z2270 108),(R u57 Z2953 57)⟩,⟨⟨Z548,Z4032,Z548,Z548⟩,Z1495,(R u57 Z2503 57),(R (R Z3312 u96 96) u127 127)⟩,⟨⟨(R (R Z807 u78 78) u96 96),Z4120,(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,Z1819,Z2667,Z3572⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3827,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u22 Z1077 22),(R u121 Z2100 121),Z2862⟩,⟨⟨(R u65 Z415 65),Z3936,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u28 Z1302 28),Z2332,(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨(R u14 Z600 14),Z4052,(R u14 Z600 14),(R u14 Z600 14)⟩,(R u63 Z1568 63),Z2571,Z3341⟩,⟨⟨(R u65 Z856 65),Z4138,(R u65 Z856 65),(R u65 Z856 65)⟩,(R u37 Z1873 37),Z2689,Z3616⟩⟩,⟨⟨⟨Z183,Z3864,Z183,Z183⟩,(R u7 Z1145 7),(R u108 Z2156 108),Z2909⟩,⟨⟨Z460,Z3957,Z460,Z460⟩,Z1381,Z2361,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨(R (R u14 Z673 14) u30 30),Z4085,(R (R u14 Z673 14) u30 30),(R (R u14 Z673 14) u30 30)⟩,(R u101 (R u65 Z1703 65) 101),Z2618,Z3422⟩,⟨⟨Z894,Z4158,Z894,Z894⟩,(R u37 Z1906 37),(R u101 Z2734 101),Z3665⟩⟩,⟨⟨⟨(R u71 Z319 71),Z3886,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u32 Z1191 32),(R u108 Z2254 108),(R u57 Z2927 57)⟩,⟨⟨Z514,Z3996,Z514,Z514⟩,(R u32 (R u28 Z1407 28) 32),(R Z2432 u127 127),(R Z3207 u122 122)⟩,⟨⟨(R u71 Z746 71),Z4103,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1757,Z2651,Z3483⟩,⟨Z958,(R u37 (R u7 Z1971 7) 37),Z2767,Z3721⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3786,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1020 u92 92),Z2054,Z2813⟩,⟨⟨(R u71 Z367 71),Z3924,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u121 Z1265 121),(R u37 Z2278 37),(R u63 (R u57 Z3000 57) 63)⟩,⟨⟨(R u28 Z558 28),Z4038,(R u28 Z558 28),(R u28 Z558 28)⟩,Z1533,(R u121 Z2525 121),Z3318⟩,⟨⟨(R u1 Z814 1),Z4124,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1825,Z2676,Z3582⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3831,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u22 Z1088 22),Z2112,(R Z2880 u64 64)⟩,⟨⟨(R u65 Z424 65),Z3944,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1331,(R u14 Z2339 14),(R u63 (R u57 Z3116 57) 63)⟩,⟨⟨(R u14 Z609 14),Z4056,(R u14 Z609 14),(R u14 Z609 14)⟩,(R (R Z1603 u96 96) u127 127),Z2583,Z3357⟩,⟨⟨(R u22 Z869 22),Z4143,(R u22 Z869 22),(R u22 Z869 22)⟩,(R u37 (R Z1888 u5 5) 37),Z2693,Z3620⟩⟩,⟨⟨⟨Z189,Z3874,Z189,Z189⟩,Z1151,(R Z2191 u44 44),(R u57 Z2915 57)⟩,⟨⟨Z476,Z3983,Z476,Z476⟩,(R (R Z1390 u92 92) u123 123),(R Z2379 u78 78),(R (R Z3184 u30 30) u64 64)⟩,⟨⟨Z705,Z4089,Z705,Z705⟩,Z1724,Z2630,Z3430⟩,⟨⟨Z906,Z4163,Z906,Z906⟩,(R u37 Z1910 37),(R u101 Z2742 101),Z3690⟩⟩,⟨⟨⟨(R u71 Z327 71),Z3900,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u32 (R u22 Z1197 22) 32),(R u108 Z2258 108),(R u121 Z2940 121)⟩,⟨⟨Z522,Z4020,Z522,Z522⟩,(R u32 (R u28 Z1412 28) 32),Z2444,(R u63 Z3229 63)⟩,⟨⟨(R u32 (R u14 Z761 14) 32),Z4107,(R u32 (R u14 Z761 14) 32),(R u32 (R u14 Z761 14) 32)⟩,Z1761,Z2655,Z3505⟩,⟨Z969,(R u101 (R u71 Z1997 71) 101),(R u22 Z2771 22),Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3761,(R u65 Z21 65),(R u65 Z21 65)⟩,Z993,Z2023,Z2790⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3907,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1215,(R u108 Z2263 108),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z531,Z4025,Z531,Z531⟩,(R Z1468 u30 30),(R (R Z2461 u44 44) u64 64),(R (R u63 Z3234 63) u64 64)⟩,⟨⟨(R u14 Z773 14),Z4112,(R u14 Z773 14),(R u14 Z773 14)⟩,Z1788,Z2660,Z3528⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3795,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u22 Z1028 22),(R u57 Z2067 57),Z2829⟩,⟨⟨Z387,Z3929,Z387,Z387⟩,(R u121 Z1276 121),(R u101 Z2311 101),(R u63 (R u57 Z3012 57) 63)⟩,⟨⟨(R u108 Z576 108),Z4043,(R u108 Z576 108),(R u108 Z576 108)⟩,(R u32 Z1554 32),Z2560,Z3328⟩,⟨⟨(R u65 Z840 65),Z4129,(R u65 Z840 65),(R u65 Z840 65)⟩,(R Z1842 u44 44),Z2682,Z3591⟩⟩,⟨⟨⟨Z159,Z3854,Z159,Z159⟩,(R (R u22 Z1098 22) u30 30),(R Z2140 u44 44),Z2889⟩,⟨⟨Z444,Z3950,Z444,Z444⟩,(R (R Z1340 u92 92) u122 122),(R u14 Z2344 14),(R u121 Z3137 121)⟩,⟨⟨(R (R Z647 u69 69) u78 78),Z4061,(R (R Z647 u69 69) u78 78),(R (R Z647 u69 69) u78 78)⟩,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R Z2592 u122 122),Z3386⟩,⟨⟨Z879,Z4149,Z879,Z879⟩,(R u101 Z1895 101),(R u37 Z2703 37),Z3652⟩⟩,⟨⟨⟨(R u22 (R u14 Z264 14) 22),Z3879,(R u22 (R u14 Z264 14) 22),(R u22 (R u14 Z264 14) 22)⟩,(R u71 Z1167 71),(R u108 Z2200 108),(R u57 Z2920 57)⟩,⟨⟨(R Z487 u78 78),Z3989,(R Z487 u78 78),(R Z487 u78 78)⟩,(R u32 (R u28 Z1399 28) 32),(R u63 Z2388 63),Z3193⟩,⟨⟨(R u7 Z722 7),Z4094,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1732,(R Z2644 u123 123),Z3446⟩,⟨Z924,(R u101 Z1932 101),(R u22 Z2757 22),Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3775,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1002,Z2029,(R Z2802 u86 86)⟩,⟨⟨(R u7 Z340 7),Z3915,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1235,(R u108 Z2267 108),(R u57 Z2950 57)⟩,⟨⟨Z541,Z4029,Z541,Z541⟩,Z1475,(R u57 Z2493 57),Z3302⟩,⟨⟨(R u32 Z778 32),Z4117,(R u32 Z778 32),(R u32 Z778 32)⟩,Z1814,Z2664,Z3543⟩⟩,⟨⟨⟨Z88,Z3823,Z88,Z88⟩,Z1060,(R u57 Z2080 57),(R Z2856 u127 127)⟩,⟨⟨(R u1 Z396 1),Z3933,(R u1 Z396 1),(R u1 Z396 1)⟩,Z1288,Z2325,(R u108 Z3095 108)⟩,⟨⟨(R u108 Z590 108),Z4047,(R u108 Z590 108),(R u108 Z590 108)⟩,(R u63 (R u32 Z1562 32) 63),Z2565,Z3337⟩,⟨⟨(R u65 Z849 65),Z4135,(R u65 Z849 65),(R u65 Z849 65)⟩,(R u108 Z1853 108),Z2686,Z3613⟩⟩,⟨⟨⟨Z164,Z3861,Z164,Z164⟩,(R u7 Z1132 7),(R u108 Z2145 108),Z2906⟩,⟨⟨Z456,Z3954,Z456,Z456⟩,(R u28 Z1349 28),(R u14 Z2348 14),(R Z3155 u127 127)⟩,⟨⟨(R u14 Z663 14),Z4080,(R u14 Z663 14),(R u14 Z663 14)⟩,(R u37 (R u1 Z1678 1) 37),Z2600,Z3397⟩,⟨⟨(R u22 Z883 22),Z4154,(R u22 Z883 22),(R u22 Z883 22)⟩,(R u101 Z1901 101),(R u37 Z2716 37),Z3658⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3883,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u71 Z1175 71),(R u108 Z2251 108),(R u57 Z2924 57)⟩,⟨⟨Z500,Z3993,Z500,Z500⟩,(R u28 Z1404 28),(R u63 Z2401 63),Z3204⟩,⟨⟨(R u71 Z739 71),Z4098,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1754,Z2648,Z3458⟩,⟨Z948,(R u101 Z1937 101),Z2764,Z3716⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3782,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1012,Z2035,Z2807⟩,⟨⟨Z360,Z3921,Z360,Z360⟩,(R u57 Z1248 57),(R u108 Z2271 108),(R u57 Z2954 57)⟩,⟨⟨(R u28 Z549 28),Z4034,(R u28 Z549 28),(R u28 Z549 28)⟩,Z1496,(R u121 Z2516 121),(R (R Z3313 u96 96) u127 127)⟩,⟨⟨(R (R Z808 u78 78) u96 96),Z4121,(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,Z1821,Z2672,Z3574⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3828,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u22 Z1079 22),(R u121 Z2102 121),Z2863⟩,⟨⟨(R u65 Z418 65),Z3940,(R u65 Z418 65),(R u65 Z418 65)⟩,(R Z1313 u30 30),(R u14 Z2333 14),(R u57 Z3110 57)⟩,⟨⟨(R u14 Z602 14),Z4053,(R u14 Z602 14),(R u14 Z602 14)⟩,(R u63 Z1569 63),Z2573,Z3351⟩,⟨⟨Z859,Z4140,Z859,Z859⟩,(R u37 Z1879 37),Z2690,Z3617⟩⟩,⟨⟨⟨Z184,Z3866,Z184,Z184⟩,(R u7 Z1146 7),(R u108 Z2158 108),Z2910⟩,⟨⟨Z464,Z3958,Z464,Z464⟩,Z1384,Z2367,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨(R (R u14 Z675 14) u30 30),Z4086,(R (R u14 Z675 14) u30 30),(R (R u14 Z675 14) u30 30)⟩,(R u101 (R u65 Z1704 65) 101),Z2619,Z3424⟩,⟨⟨Z899,Z4159,Z899,Z899⟩,(R u37 Z1907 37),(R u101 Z2736 101),Z3668⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3895,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u32 (R u22 Z1193 22) 32),(R u108 Z2255 108),(R u57 Z2928 57)⟩,⟨⟨Z515,Z3997,Z515,Z515⟩,(R u28 Z1408 28),(R Z2433 u127 127),(R Z3209 u122 122)⟩,⟨⟨(R u71 Z748 71),Z4104,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1758,Z2652,Z3500⟩,⟨Z961,(R u37 (R u7 Z1973 7) 37),(R u22 Z2768 22),Z3722⟩⟩⟩,⟨⟨⟨⟨Z61,Z3787,Z61,Z61⟩,(R Z1021 u92 92),Z2056,(R u63 Z2815 63)⟩,⟨⟨(R u71 Z368 71),Z3925,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u121 Z1268 121),(R u37 Z2291 37),(R u57 Z3001 57)⟩,⟨⟨(R u28 Z560 28),Z4039,(R u28 Z560 28),(R u28 Z560 28)⟩,(R (R (R Z1547 u78 78) u86 86) u96 96),(R u121 Z2529 121),Z3319⟩,⟨⟨(R u1 Z817 1),Z4125,(R u1 Z817 1),(R u1 Z817 1)⟩,Z1830,Z2677,Z3583⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3833,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u22 Z1089 22),Z2117,(R Z2881 u64 64)⟩,⟨⟨(R u65 Z427 65),Z3946,(R u65 Z427 65),(R u65 Z427 65)⟩,(R (R Z1336 u92 92) u122 122),Z2340,(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨(R Z625 u5 5),Z4057,(R Z625 u5 5),(R Z625 u5 5)⟩,(R (R Z1604 u96 96) u127 127),Z2586,Z3359⟩,⟨⟨(R u22 Z871 22),Z4144,(R u22 Z871 22),(R u22 Z871 22)⟩,(R u101 Z1889 101),Z2694,Z3632⟩⟩,⟨⟨⟨Z190,Z3875,Z190,Z190⟩,(R u71 Z1158 71),(R Z2193 u44 44),(R u57 Z2916 57)⟩,⟨⟨Z480,Z3985,Z480,Z480⟩,(R (R Z1391 u92 92) u123 123),Z2382,Z3186⟩,⟨⟨(R u7 Z710 7),Z4090,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1726,Z2632,Z3433⟩,⟨⟨Z910,Z4165,Z910,Z910⟩,(R u37 Z1911 37),(R u101 Z2745 101),Z3691⟩⟩,⟨⟨⟨(R u71 Z328 71),Z3903,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u32 Z1199 32),(R u108 Z2259 108),(R u121 Z2941 121)⟩,⟨⟨Z523,Z4021,Z523,Z523⟩,(R u32 (R u28 Z1413 28) 32),Z2450,(R u63 Z3230 63)⟩,⟨⟨(R u32 Z768 32),Z4108,(R u32 Z768 32),(R u32 Z768 32)⟩,Z1763,Z2656,Z3506⟩,⟨Z970,(R u101 (R u71 Z1999 71) 101),(R u22 Z2772 22),Z3757⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478469 ok2478469)
