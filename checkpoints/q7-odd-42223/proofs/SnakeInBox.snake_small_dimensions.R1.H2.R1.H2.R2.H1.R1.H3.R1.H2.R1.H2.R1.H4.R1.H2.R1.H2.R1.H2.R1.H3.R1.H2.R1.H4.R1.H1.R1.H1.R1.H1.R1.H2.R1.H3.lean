import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2296181 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 126456722931776) (lf 286725) (lf 286725)) (lf 128655344124075) (lf 778319) (lf 1007667)) (node (node (lf 11879456905) (lf 139654083887216) (lf 11879456905) (lf 11879456905)) (lf 864788446912544912) (lf 122060556427418) (lf 3326217)) (node (lf 51129237069837) (lf 106115557073053) (lf 9445746397716005191888) (lf 3162443)) (node (lf 106113677893785) (lf 55531042021381) (lf 7584194667) (lf 102265050841116))) (node (node (node (lf 1122313) (lf 13422461000) (lf 1122313) (lf 1122313)) (lf 8707709976289488486564) (lf 101553901283135817486237712) (lf 8523833435)) (node (lf 10537345173) (lf 12349390998) (lf 6241755165) (lf 3277079)) (node (lf 8117414157133615939732) (lf 106115691405471) (lf 486445941139456036) (lf 3318163)) (node (lf 6644080675) (lf 44535120437257) (lf 130307833036972) (lf 12885426216))) (node (node (node (lf 112711552966797) (lf 15436734566) (lf 112711552966797) (lf 112711552966797)) (lf 12819226795) (lf 50583239802900) (lf 572024230804963390)) (node (lf 13745439023113) (lf 33539064487963) (lf 52232909938719) (lf 3309863)) (node (lf 12819112095) (lf 35738356260921) (lf 57731273498697) (lf 12482723847)) (node (lf 1368103) (lf 647245) (lf 140203907735783) (lf 109962706092076))) (node (node (node (lf 1433759) (lf 126458199326806) (lf 1433759) (lf 1433759)) (lf 35737416605713) (lf 123709622509721) (lf 141304291786944)) (node (lf 7969822190145161576584) (lf 4362575931) (lf 53332689952801) (lf 3277117)) (node (lf 53328528777233) (lf 141300197630113) (lf 132506789404873) (lf 102264782405656)) (node (lf 3837174995301750325256) (lf 6241755205) (lf 141303419363565) (lf 12482936890)))) (node (node (node (node (lf 1409359877) (lf 13422362691) (lf 1409359877) (lf 1409359877)) (lf 59926672416805) (lf 1827023) (lf 549504032302579762)) (node (lf 7674638256168252833928) (lf 1548473) (lf 53332555816989) (lf 3162383)) (node (lf 3394345040695296950284) (lf 35738356244527) (lf 9445746397715736690848) (lf 3293515)) (node (lf 123708011454621) (lf 1630279) (lf 7584194661) (lf 10469629980))) (node (node (node (lf 40134926082057) (lf 131954818023496) (lf 40134926082057) (lf 40134926082057)) (lf 1433647) (lf 132506252353737) (lf 8255283293)) (node (lf 1237015) (lf 66524816023593) (lf 123160135155916) (lf 3326235)) (node (lf 1302559) (lf 17114341567) (lf 4353927054535982596166) (lf 3309933)) (node (lf 6644129827) (lf 468418346611163144) (lf 62129856929839) (lf 1695784))) (node (node (node (lf 253969) (lf 1695864) (lf 253969) (lf 253969)) (lf 16040583343) (lf 531476438915366982) (lf 141304358756543)) (node (lf 252215324504653832) (lf 4501275802401721630746) (lf 105785658228184424664121374) (lf 3260715)) (node (lf 14966579351) (lf 35738356162593) (lf 66527500755017) (lf 1695751)) (node (lf 10847144907794660253702) (lf 12175328519692063703106) (lf 140203773452463) (lf 117659287601196))) (node (node (node (lf 1187857) (lf 15033204832) (lf 1187857) (lf 1187857)) (lf 62125695639569) (lf 119311374549144) (lf 3187075)) (node (lf 1270064574955225115) (lf 4362575917) (lf 53332622835744) (lf 3244351)) (node (lf 53330676293657) (lf 9445602264933595480224) (lf 1925227) (lf 10201194520)) (node (lf 32438613270563) (lf 14027432133) (lf 9445818464107210014928) (lf 126456320278586)))) (node (node (node (node (lf 2483134469) (lf 15033172035) (lf 2483134469) (lf 2483134469)) (lf 3984712917445207425036) (lf 62128917192781) (lf 8523800679)) (node (lf 10335994004) (lf 1548437) (lf 53332555767885) (lf 3293455)) (node (lf 88521223397525) (lf 69823350956063) (lf 6778806307) (lf 3244369)) (node (lf 123708011454609) (lf 98531217821735768159698950) (lf 7584194605) (lf 123155772080156))) (node (node (node (lf 10201727113) (lf 1695828) (lf 10201727113) (lf 10201727113)) (lf 7449485359) (lf 5839167571) (lf 8188166236)) (node (lf 1253527) (lf 1515673) (lf 1826911) (lf 3293473)) (node (lf 6375612447) (lf 12819325087) (lf 131407143297191) (lf 3342703)) (node (lf 55528088969251) (lf 128106595147913) (lf 69826438324271) (lf 819240))) (node (node (node (lf 385031) (lf 15033172052) (lf 385031) (lf 385031)) (lf 35737416622125) (lf 122610110881991) (lf 140754602934462)) (node (lf 119307817394327) (lf 855787295844155546) (lf 140202833862815) (lf 3211569)) (node (lf 53328528793629) (lf 292768064666533920) (lf 62129454227497) (lf 819207)) (node (lf 26940786663461) (lf 1794255) (lf 62129856716849) (lf 131952938975276))) (node (node (node (lf 3288604689) (lf 139653010145376) (lf 3288604689) (lf 3288604689)) (lf 91882494649641645491191824) (lf 6241869907) (lf 3260675)) (node (lf 12550643867) (lf 12953559227) (lf 141302345490653) (lf 3178821)) (node (lf 87046201075363972919820304) (lf 581699) (lf 7449960547) (lf 123155503644696)) (node (lf 10994520702001000833058) (lf 15906480325) (lf 9445818464106941382832) (lf 12885450816)))) (node (node (node (node (lf 73735) (lf 983107) (lf 73735) (lf 73735)) (lf 95119232770189) (lf 53331750363153) (lf 1007723)) (node (lf 46730922074117) (lf 12819161239) (lf 6510321693) (lf 3277077)) (node (lf 88521223348365) (lf 11732696719620923834398) (lf 59930162520133) (lf 3277149)) (node (lf 8265006124671490523280) (lf 126458200178887) (lf 110016382146554406048989228) (lf 10469965852))) (node (node (node (lf 9887797121270329483268) (lf 15034081376) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 7449600047) (lf 51132995624981) (lf 7248511036)) (node (lf 1761431) (lf 34638710399027) (lf 69825498701911) (lf 3309861)) (node (lf 6375596055) (lf 17114325167) (lf 130857387475110) (lf 10200743943)) (node (lf 55528088969221) (lf 8560262142083443769540) (lf 110621361574202983892762670) (lf 17046683688))) (node (node (node (lf 9961593105864873607174) (lf 983124) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 62126769446959) (lf 118761685827734) (lf 141304358904001)) (node (lf 6789122479188201341064) (lf 104466155389082) (lf 9371950412022486253726) (lf 3277107)) (node (lf 18143888220177) (lf 141300197744817) (lf 66528037642313) (lf 17046683655)) (node (lf 2066251531580122365960) (lf 1679437) (lf 508967238281003056) (lf 12482797626))) (node (node (node (lf 10805715085) (lf 17046683748) (lf 10805715085) (lf 10805715085)) (lf 106114751766673) (lf 4501428942933745877018) (lf 3350935)) (node (lf 14698373275) (lf 12685107357) (lf 141302345474265) (lf 3211591)) (node (lf 106113677910169) (lf 46734412161093) (lf 16040943787) (lf 10201530392)) (node (lf 102816082665643) (lf 8707854109071898083468) (lf 974931) (lf 12885590080))))) (node (node (node (node (node (lf 548869) (lf 131954281152576) (lf 548869) (lf 548869)) (lf 1417261) (lf 909391) (lf 811091)) (node (node (lf 14026940553) (lf 17046683768) (lf 14026940553) (lf 14026940553)) (lf 1080961229026328720) (lf 1810525) (lf 3178765)) (node (lf 33537319477269) (lf 12684992669) (lf 8302034753247350751392) (lf 3195211)) (node (lf 123705863938201) (lf 97926090784102505085681668) (lf 7315742821) (lf 105563585773596))) (node (node (node (lf 22541666164741) (lf 117661166649416) (lf 22541666164741) (lf 22541666164741)) (lf 8707709976289488486540) (lf 101553901350691461298487312) (lf 8523833403)) (node (lf 1253525) (lf 12752044182) (lf 105180088500219139439820828) (lf 3326231)) (node (lf 8117414157133615939724) (lf 140200686117051) (lf 468429893160960036) (lf 3342687)) (node (lf 2886000675) (lf 57729259970569) (lf 1957999) (lf 548904))) (node (node (node (lf 112160656195725) (lf 16107044943) (lf 112160656195725) (lf 112160656195725)) (lf 16040452267) (lf 46734747664404) (lf 572024230268092478)) (node (lf 18143619768329) (lf 4501284810151336230954) (lf 69825364451359) (lf 3326247)) (node (lf 12819095707) (lf 35738356260913) (lf 57731273498665) (lf 12885426183)) (node (lf 25841275035683) (lf 745551) (lf 132507192058031) (lf 11543371820))) (node (node (node (lf 1695903) (lf 131955757547606) (lf 1695903) (lf 1695903)) (lf 62126769446957) (lf 119311441666201) (lf 141304291655872)) (node (lf 7969822190145161560200) (lf 4094124077) (lf 53332555735073) (lf 3309885)) (node (lf 53330676293661) (lf 7121298999747529801888) (lf 16108036326) (lf 105563317338136)) (node (lf 3837174995301750308872) (lf 7315497029) (lf 132507191877809) (lf 117660227125306)))) (node (node (node (node (lf 2483101701) (lf 1695811) (lf 2483101701) (lf 2483101701)) (lf 59927477755949) (lf 1958095) (lf 8523817079)) (node (lf 1237141) (lf 12416491669) (lf 6241869909) (lf 3211535)) (node (lf 3394471143134332141588) (lf 35738356244511) (lf 9445746396616225063072) (lf 3342667)) (node (lf 106113677861009) (lf 56630687899719) (lf 62129722662989) (lf 13892812828))) (node (node (node (lf 79791760533807327459983364) (lf 13422755912) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 3288719403) (lf 123709085524113) (lf 8255283261)) (node (lf 47830836387863) (lf 66524816023577) (lf 123160135155868) (lf 3178785)) (node (lf 2214846491) (lf 140200686117039) (lf 4353927054535982596134) (lf 3211631)) (node (lf 3615787041520735256611) (lf 468418346611146760) (lf 69826572574823) (lf 688168))) (node (node (node (lf 385041) (lf 17046683727) (lf 385041) (lf 385041)) (lf 8781505959783715651750) (lf 531476438915366934) (lf 140203773386943)) (node (lf 252219172996694024) (lf 4501284809600976371738) (lf 105785658223678075989245982) (lf 3309867)) (node (lf 14966841503) (lf 35738221944865) (lf 66527500754985) (lf 688135)) (node (lf 10847144907794593103878) (lf 1695949) (lf 1974385) (lf 123156845821996))) (node (node (node (lf 2214731785) (lf 126458870415456) (lf 2214731785) (lf 2214731785)) (lf 62126769446929) (lf 123159866572952) (lf 3195139)) (node (lf 1270064576834289691) (lf 4362575901) (lf 53332488618016) (lf 3277119)) (node (lf 53330676293649) (lf 9445602264933327044768) (lf 7449976939) (lf 13892780056)) (node (lf 58827831877675) (lf 14832771277) (lf 9445818464107210014896) (lf 131953878499386)))) (node (node (node (node (lf 2483200005) (lf 819267) (lf 2483200005) (lf 2483200005)) (lf 3984766962290204688396) (lf 53331750395921) (lf 8523800663)) (node (lf 1220629) (lf 1351829) (lf 6510321749) (lf 3326223)) (node (lf 88521223397517) (lf 69823216705583) (lf 7181492323) (lf 3260753)) (node (lf 8265006124671624773784) (lf 127008023060679) (lf 7315693645) (lf 10469802012))) (node (node (node (lf 13422952585) (lf 14362001487) (lf 13422952585) (lf 13422952585)) (lf 4228243499) (lf 6107603027) (lf 8188166204)) (node (lf 10671562903) (lf 12953526425) (lf 53332690034775) (lf 3326241)) (node (lf 2080595991) (lf 17114325179) (lf 130857454854342) (lf 3252619)) (node (lf 55528357404707) (lf 128107668971721) (lf 69826438291503) (lf 15435874344))) (node (node (node (lf 385055) (lf 819284) (lf 385055) (lf 385055)) (lf 62125695688749) (lf 122609976533143) (lf 1153061708313116862)) (node (lf 101715094462601) (lf 104466222637226) (lf 140202699612375) (lf 3309873)) (node (lf 35736342749209) (lf 292768064398032928) (lf 66527500738633) (lf 15435874311)) (node (lf 26940786663433) (lf 1925327) (lf 62129722695729) (lf 11543707692))) (node (node (node (lf 5436088337) (lf 15435874404) (lf 5436088337) (lf 5436088337)) (lf 106114751783085) (lf 6241869851) (lf 3285391)) (node (lf 14698127515) (lf 106115557187757) (lf 123710025212065) (lf 3195205)) (node (lf 88521357631641) (lf 680003) (lf 7449960491) (lf 10201366552)) (node (lf 10994736874783114616866) (lf 13758931085) (lf 9445818463007429755056) (lf 109964048269376)))) (node (node (node (node (lf 188423) (lf 17046683715) (lf 188423) (lf 188423)) (lf 97318390243469) (lf 62127843385361) (lf 1007707)) (node (lf 46731190509573) (lf 104465954029718) (lf 6241820749) (lf 3326229)) (node (lf 121506840682637) (lf 11732696719070832476190) (lf 59930162520101) (lf 3211615)) (node (lf 2617548835) (lf 1646665) (lf 132507057873069) (lf 139648446742556))) (node (node (node (lf 95118293082253) (lf 819279) (lf 95118293082253) (lf 95118293082253)) (lf 11879702695) (lf 46734814781461) (lf 2089087)) (node (lf 14429708439) (lf 34638710399019) (lf 53332690001951) (lf 3326245)) (node (lf 6375858207) (lf 17114325151) (lf 1908841) (lf 10469212167)) (node (lf 10773096719422698307588) (lf 7969930299079227113608) (lf 132507192090855) (lf 102266124582956))) (node (node (node (lf 1302673) (lf 17046683732) (lf 1302673) (lf 1302673)) (lf 35737416605737) (lf 999917878962077846) (lf 141304358772929)) (node (lf 7969714099905612644488) (lf 1548349) (lf 1843297) (lf 3309875)) (node (lf 35736342732825) (lf 141300197744801) (lf 66528037642281) (lf 85772107743256)) (node (lf 3837174995301750325284) (lf 5436448837) (lf 508967238280806448) (lf 109963645616186))) (node (node (node (lf 11879456909) (lf 131956831289446) (lf 11879456909) (lf 11879456909)) (lf 132504104607917) (lf 14967087323) (lf 3178761)) (node (lf 981886983952629915) (lf 103916399599773) (lf 141302345474257) (lf 3227975)) (node (lf 123705863954585) (lf 55530505183301) (lf 130857723322538) (lf 139648178307096)) (node (lf 129204361732267) (lf 1695823) (lf 974899) (lf 117660629778496))))) (node (node (node (node (node (lf 286727) (lf 12885884992) (lf 286727) (lf 286727)) (lf 59926672416811) (lf 1712335) (lf 811059)) (node (lf 11879587985) (lf 3959840803) (lf 53332555817045) (lf 3195149)) (node (lf 51131384602653) (lf 864795044787617948) (lf 9445746397716005191840) (lf 3244363)) (node (lf 106113677893777) (lf 97926681079912863791333380) (lf 59930565189677) (lf 10469531676))) (node (node (node (lf 22541666230281) (lf 123158724870216) (lf 22541666230281) (lf 22541666230281)) (lf 8707709974640019669132) (lf 132506252353741) (lf 8255266875)) (node (lf 1286293) (lf 1515577) (lf 123709890977949) (lf 3195163)) (node (lf 8117414155484147122316) (lf 12953575599) (lf 486445941139210276) (lf 3178861)) (node (lf 3422871587) (lf 468418346611163204) (lf 62129856929895) (lf 13422362664))) (node (node (node (lf 112161729937549) (lf 16107823216) (lf 112161729937549) (lf 112161729937549)) (lf 12819226791) (lf 50583239688212) (lf 572022031244836926)) (node (lf 18143619751945) (lf 4501284810151336230938) (lf 69825364418591) (lf 3195179)) (node (lf 14966579355) (lf 35738356260897) (lf 66528037642343) (lf 548871)) (node (lf 56627600613411) (lf 876623) (lf 140203907735727) (lf 13892943916))) (node (node (node (lf 1695919) (lf 14362280022) (lf 1695919) (lf 1695919)) (lf 35737416572945) (lf 123709622395033) (lf 141303352131776)) (node (lf 1269787) (lf 4094124061) (lf 53332622934096) (lf 3326269)) (node (lf 35736342700049) (lf 9445602264933595545776) (lf 15638249672) (lf 10201096216)) (node (lf 1400875) (lf 7315628109) (lf 141303419347177) (lf 123157785346106)))) (node (node (node (node (lf 4630585349) (lf 688195) (lf 4630585349) (lf 4630585349)) (lf 2213825486369090469900) (lf 1712209) (lf 8121147495)) (node (lf 1269909) (lf 1515685) (lf 51133398294557) (lf 3244303)) (node (lf 3394471143134332141580) (lf 69823350956091) (lf 6913040483) (lf 3178833)) (node (lf 123705863905425) (lf 98530627489893313900199942) (lf 62129722662957) (lf 10469670940))) (node (node (node (lf 79791760605864921497911300) (lf 139651399532616) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 3288719399) (lf 132505178546321) (lf 8255152189)) (node (lf 1252017190694215686) (lf 66524279021593) (lf 121510666272924) (lf 3211553)) (node (lf 2214846487) (lf 140200686117023) (lf 4353900032388126785574) (lf 3285391)) (node (lf 1351717) (lf 119311039013063) (lf 69826572574767) (lf 14362001448))) (node (node (node (lf 647185) (lf 17047347326) (lf 647185) (lf 647185)) (lf 1450033) (lf 531472590289027094) (lf 140754603065566)) (node (lf 252219172996677640) (lf 105016045559963) (lf 140202833862875) (lf 3326251)) (node (lf 1318945) (lf 2398355985748246003744) (lf 66528037642341) (lf 14362001415)) (node (lf 15503581351) (lf 1794253) (lf 62129856946257) (lf 11543543852))) (node (node (node (lf 3288473609) (lf 131956428636256) (lf 3288473609) (lf 3288473609)) (lf 91880723694654925561987088) (lf 1794139) (lf 3227907)) (node (lf 10671595675) (lf 4094009373) (lf 123710025212121) (lf 3309887)) (node (lf 87045020344130017658339344) (lf 9445602263833815416992) (lf 7315742819) (lf 10201235480)) (node (lf 32438747488291) (lf 15906513101) (lf 8892402629997261095088) (lf 12483231802)))) (node (node (node (node (lf 4630683653) (lf 15435874371) (lf 4630683653) (lf 4630683653)) (lf 97318390292645) (lf 62127843418129) (lf 7986798679)) (node (lf 15944596496389) (lf 103366442385556) (lf 53332555767837) (lf 3178773)) (node (lf 121506840682651) (lf 69823216705567) (lf 6913024035) (lf 3293521)) (node (lf 8265006124671624773776) (lf 117661570236615) (lf 7315693613) (lf 126454307012636))) (node (node (node (lf 1155085) (lf 14362992726) (lf 1155085) (lf 1155085)) (lf 4228243495) (lf 6107619411) (lf 8188035132)) (node (lf 14429659287) (lf 12953526425) (lf 69825498701915) (lf 3178789)) (node (lf 4228112411) (lf 140200551866543) (lf 130857454854310) (lf 3187075)) (node (lf 24741763391493) (lf 119311039013001) (lf 110620845065368920025317422) (lf 16107044904))) (node (node (node (lf 647199) (lf 15435874388) (lf 647199) (lf 647199)) (lf 35737416622121) (lf 122060287959238) (lf 140203706269886)) (node (lf 119307280507017) (lf 104466222637210) (lf 9371954918371161129118) (lf 3326257)) (node (lf 53328528793625) (lf 292766964886405152) (lf 66527500738601) (lf 16107044871)) (node (lf 26940786647049) (lf 1925339) (lf 62129722499121) (lf 139649520484396))) (node (node (node (lf 5436219409) (lf 16107044964) (lf 5436219409) (lf 5436219409)) (lf 132503030849709) (lf 6376087635) (lf 3293443)) (node (lf 120409073885339) (lf 106115557187741) (lf 123710025179345) (lf 3227973)) (node (lf 106113677910173) (lf 811075) (lf 4501501009324950700074) (lf 126454038577176)) (node (lf 10994736881380318609451) (lf 15906611405) (lf 1007735) (lf 12885549120)))) (node (node (node (node (lf 319495) (lf 13422420040) (lf 319495) (lf 319495)) (lf 130303739076749) (lf 62128917192721) (lf 1007675)) (node (lf 1243008891927830532) (lf 12752191654) (lf 51132995575837) (lf 3211543)) (node (lf 6936696433977169445004) (lf 12953575611) (lf 59930162274341) (lf 3244383)) (node (lf 2885984291) (lf 44535120453701) (lf 132507057627309) (lf 11543085096))) (node (node (node (lf 112710479126669) (lf 1695844) (lf 112710479126669) (lf 112710479126669)) (lf 12819243183) (lf 51132995510293) (lf 572024230805094494)) (node (lf 1253401) (lf 34638710399003) (lf 69825498701855) (lf 3211559)) (node (lf 3468267126628559306774) (lf 9371810785588751483038) (lf 62129454243941) (lf 327687)) (node (lf 10773348923200854310916) (lf 8560226109437932765320) (lf 140203907735787) (lf 105564659515436))) (node (node (node (lf 1433745) (lf 123159664394326) (lf 1433745) (lf 1433745)) (lf 26941055115281) (lf 122060220711062) (lf 141303419248833)) (node (lf 7969822190145161576596) (lf 35738222026797) (lf 53332690051153) (lf 3195197)) (node (lf 53328528777241) (lf 141300197728433) (lf 62129453998121) (lf 10200875032)) (node (lf 3837138962656239321096) (lf 6241787981) (lf 508967238012370992) (lf 12482895930))) (node (node (node (lf 14026940557) (lf 15436021862) (lf 14026940557) (lf 14026940557)) (lf 132503030833297) (lf 14832853147) (lf 3211529)) (node (lf 1286173) (lf 12953559213) (lf 141302345474209) (lf 3260743)) (node (lf 123708011454623) (lf 55531042054213) (lf 1941613) (lf 10469310492)) (node (lf 129205167038635) (lf 663631) (lf 1007715) (lf 123158187999296))))) (node (node (node (node (node (lf 1161964990027055108) (lf 139650862661696) (lf 1161964990027055108) (lf 1161964990027055108)) (lf 33538393350181) (lf 1695943) (lf 679987)) (node (lf 14027071633) (lf 168229171781666) (lf 6510321755) (lf 3326221)) (node (lf 51131384569877) (lf 1564735) (lf 9445746397716005126304) (lf 3260747)) (node (lf 123705863938193) (lf 1671365) (lf 7315742765) (lf 109961632350236))) (node (node (node (lf 40134926016521) (lf 13422592072) (lf 40134926016521) (lf 40134926016521)) (lf 8707709976289488437388) (lf 132505178579089) (lf 8255135803)) (node (lf 10537345173) (lf 35737953443865) (lf 123709890863261) (lf 3277083)) (node (lf 8117414157133615890572) (lf 12953575583) (lf 1892455) (lf 3195245)) (node (lf 6644097059) (lf 468414498119122952) (lf 69826572574827) (lf 647208))) (node (node (node (lf 139271) (lf 983119) (lf 139271) (lf 139271)) (lf 16040452263) (lf 1761367) (lf 141304358887647)) (node (lf 252219172996694036) (lf 4501284810151336165402) (lf 105784551419033653416149022) (lf 3244331)) (node (lf 12819095703) (lf 35738356228129) (lf 62129454243881) (lf 13422362631)) (node (lf 56628003282983) (lf 876611) (lf 140203773485287) (lf 11543412780))) (node (node (node (lf 113261375897744) (lf 139652339056726) (lf 113261375897744) (lf 113261375897744)) (lf 62126769446953) (lf 123159866687688) (lf 3162371)) (node (lf 1270046982769180699) (lf 35738221912093) (lf 53332622934048) (lf 3211583)) (node (lf 53328528744465) (lf 9445602264933595545760) (lf 16108036296) (lf 109961363914776)) (node (lf 32438747504683) (lf 7315496973) (lf 141303419314353) (lf 12483067962)))) (node (node (node (node (lf 1409392645) (lf 14362001475) (lf 1409392645) (lf 1409392645)) (lf 3984766962290204688420) (lf 53331750395977) (lf 8121147479)) (node (lf 1269911) (lf 1548453) (lf 6241869853) (lf 3260687)) (node (lf 3394471143134332092428) (lf 69823350956079) (lf 7181475939) (lf 3211601)) (node (lf 123708011454617) (lf 98531217785703672605851654) (lf 7584194637) (lf 117658213859356))) (node (node (node (lf 110511187435657) (lf 688207) (lf 110511187435657) (lf 110511187435657)) (lf 4228259887) (lf 132506252353681) (lf 7315628093)) (node (lf 1252047977422446598) (lf 1581241) (lf 123160135041180) (lf 3277089)) (node (lf 4228128799) (lf 12819325103) (lf 4353927054535982366758) (lf 3309935)) (node (lf 24741763391523) (lf 128107668906183) (lf 69826438324327) (lf 15033172008))) (node (node (node (lf 253959) (lf 14362001492) (lf 253959) (lf 253959)) (lf 26941189365801) (lf 531476438915268630) (lf 140754603065534)) (node (lf 119307280507029) (lf 105015911211163) (lf 140202833862871) (lf 3178801)) (node (lf 35736342749213) (lf 292768064666533936) (lf 62129454227529) (lf 15033171975)) (node (lf 15436464295) (lf 1925325) (lf 62129856946225) (lf 126455380754476))) (node (node (node (lf 5435957257) (lf 15033368672) (lf 5435957257) (lf 5435957257)) (lf 91882494582086001678942224) (lf 6376104027) (lf 3252619)) (node (lf 102815008792731) (lf 11658630518499585654812) (lf 123710025212113) (lf 3350935)) (node (lf 87046200935750735069642768) (lf 565315) (lf 7315742763) (lf 117657945423896)) (node (lf 58827831861283) (lf 14832738501) (lf 9445818464107209818288) (lf 139650460008506)))) (node (node (node (node (lf 4630814725) (lf 16107044931) (lf 4630814725) (lf 4630814725)) (lf 97318390292621) (lf 62128917192777) (lf 1040507)) (node (lf 46731190542357) (lf 12819308695) (lf 6510321741) (lf 3227925)) (node (lf 121506572230797) (lf 11732417495893935505438) (lf 7181459491) (lf 3342673)) (node (lf 8265006124671624741008) (lf 126457663258823) (lf 7315497005) (lf 131951865233436))) (node (node (node (lf 9887797112474236461060) (lf 15033172047) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 7449468967) (lf 51132995625029) (lf 67077457805372)) (node (lf 1302679) (lf 1531963) (lf 53332690034719) (lf 3227941)) (node (lf 4228112407) (lf 140200551866527) (lf 127558852591782) (lf 3219847)) (node (lf 55528357437477) (lf 128107668906121) (lf 110621361578709332567638062) (lf 983080))) (node (node (node (lf 647215) (lf 16107044948) (lf 647215) (lf 647215)) (lf 62125695688745) (lf 122060287959190) (lf 141304358904033)) (node (lf 119309428072601) (lf 103366643761306) (lf 9371954918370892693662) (lf 3195187)) (node (lf 53330676293663) (lf 141300197744825) (lf 57731139051561) (lf 983047)) (node (lf 57727649128457) (lf 128657491869900) (lf 508967238281003088) (lf 105565599039546))) (node (node (node (lf 9731940489) (lf 983140) (lf 9731940489) (lf 9731940489)) (lf 132504104607919) (lf 6376087579) (lf 3326211)) (node (lf 12550660251) (lf 12685107373) (lf 141302345490593) (lf 3293509)) (node (lf 123705863954589) (lf 1613893) (lf 16040960235) (lf 131951596797976)) (node (lf 10994736881380318601250) (lf 14832738445) (lf 974947) (lf 13893107776)))) (node (node (node (node (lf 581639) (lf 13893173320) (lf 581639) (lf 581639)) (lf 6936768500368374268044) (lf 101553310987325458780586000) (lf 8523833451)) (node (lf 1243039678521843716) (lf 12752191638) (lf 6241820701) (lf 3227927)) (node (lf 8117288054694580748428) (lf 106115691405487) (lf 486445941139456068) (lf 3277151)) (node (lf 3422855203) (lf 40136939708425) (lf 131957302051020) (lf 12482723880))) (node (node (node (lf 112711552868493) (lf 15435874383) (lf 112711552868493) (lf 112711552868493)) (lf 11745452199) (lf 50583239802948) (lf 572024230805094462)) (node (lf 18143619768341) (lf 33539064487979) (lf 69825364451415) (lf 3260711)) (node (lf 10805829783) (lf 1581121) (lf 66527500755045) (lf 11543085063)) (node (lf 1409189) (lf 8560262138234951729288) (lf 132507192090799) (lf 11543273516))) (node (node (node (lf 1695889) (lf 14362116182) (lf 1695889) (lf 1695889)) (lf 62125695672361) (lf 123709622509769) (lf 141304291786976)) (node (lf 7969822186296669536392) (lf 35738222026781) (lf 53332690051105) (lf 3244349)) (node (lf 35736342732817) (lf 141300197728417) (lf 66527500509225) (lf 94568200896536)) (node (lf 3837174991453258285064) (lf 7315529805) (lf 508966138500743216) (lf 13893058618))) (node (node (node (lf 10805715081) (lf 16107110512) (lf 10805715081) (lf 10805715081)) (lf 132504104607889) (lf 14967070875) (lf 3227913)) (node (lf 51129237069845) (lf 12953559197) (lf 141302345441441) (lf 3342663)) (node (lf 88521223381137) (lf 55531042086981) (lf 62129722712165) (lf 94568469331996)) (node (lf 128654538801323) (lf 647239) (lf 1007699) (lf 12885721152))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x221624484b309cd 0x1f84443c37d087d 0x1e92444c7db0fce 0x5dc033488b8aaa) (w 0xb3c111488d830e 0x1cd4367488f85f6 0x187431948918d12 0x19b439987049127)) (q (w 0xdfc44ac0070792 0x22662a587a4912f 0x19b6003866f0cd9 0x16433587370d15) (w 0x2c4150466f800e 0x227621785069137 0x88a44fc16906a1 0xec04448a18402))) (q (q (w 0x229624c84e69147 0x19e602c86790d25 0xec11346938dfe 0x22a60c68066914f) (w 0x1fca455c49f0c69 0x12941eb48ad85d2 0x12c431e48af894e 0x22ce0ad83549163)) (q (w 0xa7a45ac4b909cd 0x22e618388b78152 0xd4a45dc08f053d 0x58c27348bd854e) (w 0xa7a460c495117f 0x1cdc38148c38162 0x1641e4868b118b 0xa7c12281ce918f)))) (q (q (q (w 0x1cb435f48c98542 0x232e23188648d7f 0x1b22466c2b50f41 0x1cdc36246c98e5a) (w 0x1a9639b86a48d8b 0xb52467c4310885 0xc9414d48d18646 0x23560a0806691a7)) (q (w 0x197a190c32100cd 0x235e1b683630652 0x148a46cc3290c9d 0x18d246dc50d0a7e) (w 0x187431a48dd8bfe 0x23862ca863291bf 0xe4c22c48e38c2e 0x1bf639686fc88b3))) (q (q (w 0xa7a472c5c500cd 0x90403348e78676 0x23a618e829e8483 0x23ae195832d00cd) (w 0x902476c333053d 0x90616a82d70282 0xc82477c4b90c81 0x133c3284321863e)) (q (w 0x23ce19782d291e3 0xf2247ac2f705a9 0x7e447948f78e06 0x3bc19882d491e7) (w 0x23ee479806711f3 0x23ea47ec6010c69 0x180432048ff8076 0x17d432146018bf6))))) (q (q (q (q (w 0x181c22146438c8a 0xe9c03783a48c8b 0x240e218844a9203 0x24160a2847f09a9) (w 0x15c62b585710a3d 0x241e036806b06a5 0x64e0c9805b0331 0x19520ccc6170c65)) (q (w 0x19aa484c2d508fe 0x1434290490b8e6e 0x243e05a8458921b 0x66c10380170375) (w 0x17f4290851f03a2 0x244635a86310c72 0x19a633487010791 0x18c430c861b1222))) (q (q (w 0x1c0439a86f09223 0x10b40334701870a 0x2456195864e9227 0x245e13f827700cd) (w 0x1df248cc3930a65 0x5341a8491b8ab6 0x247e0598066923b 0x18ca490c5bb0a65)) (q (w 0x1cb437549238b12 0x16418d86eb8d1e 0x249e18e82d4924b 0x24a629085fd0c65) (w 0x22a2495c0b50541 0x17f429048a982f6 0x322497c637125b 0x8fc10049318052)))) (q (q (q (w 0x24d602082269267 0x1c1a49bc1c10a59 0x1c64339c3c90ce6 0xb7616e834e8e33) (w 0x49a49cc1b503c5 0xa4066493b8302 0xa7a49fc15d127b 0xdf42224941816a)) (q (w 0x25161be88ce9287 0x110a4a3c26706a9 0x31a4a4c5230c06 0x153c292494b82d2) (w 0x143428f494d86fa 0x2546218843e929f 0xf224a9c15b06a1 0x2e415049558e0a))) (q (q (w 0x256615387b892af 0x24fa4adc41709d5 0xaa41aa495d812e 0x258605880d892bf) (w 0xd524b1c4310881 0x1cd4344496582c6 0xa724b3c0590e1a 0xc1c4a049698382)) (q (w 0x48c046812692d7 0x25be286852892db 0x13aa4b8c68b00b1 0x224402c497382ba) (w 0x19a136c26d1123 0x14b24bac27904e6 0x7040f049778716 0x25ee0e2852c92f3)))))) (q (q (q (q (q (w 0xa824a7c37d129d 0x17fc220497d8382 0x2606010897892ff 0x22524c1c4930881) (w 0xa524c2c5130a2a 0xb84449498785fe 0xa7c12288d49313 0x10641d448d58542)) (q (w 0x1c2e38583c89317 0x18744c6c4990c69 0x26462e08532931f 0x1f5c4c9c3330c9d) (w 0x185c30e85a3100e 0x153424986310bb2 0x1ff440286650ff2 0x19fa4cac8030b12))) (q (q (w 0x2a4226467f8e66 0x12e43268806932f 0x124c3fc49998962 0x175c2d1899909ca) (w 0x1ff440286650a9a 0x266640187ff0b12 0x14ac02c822d0bb1 0x240c1c7812d0a7a)) (q (w 0x266e21884e70892 0x113425d80970159 0x1b841c7899b05de 0x1cb437d869f0d16) (w 0x1c1c29587330e6e 0x244410387050e06 0x265429083c90ba2 0x17f430e861b0c32)))) (q (q (q (w 0x124c4c186390c62 0x1fd43f887430862 0x107420884170b12 0x2664402854d0c1e) (w 0x2b640187fd0ffe 0x1a345c7330de9 0x1fe2333c7350cce 0x5fc09340ad815a)) (q (w 0x1c1647d88ff0deb 0x190237ac03b0de9 0x158429a47078c2e 0x3c409049118b82) (w 0x26662bc81fe932b 0x18d24cdc5c10c99 0xf34255499d8c2e 0x840ef44ab895e))) (q (q (w 0x267e20b85de895f 0x21d24d0c3d50951 0x11324d1c5950b22 0x17fc21f49a58862) (w 0xb524d4c635134f 0x2d407049ab85ea 0xce419d8066935b 0xc9c1928066935f)) (q (w 0x22c62d188b09363 0xfbe1f783eb0771 0x3724d9c14700cd 0x10ec29149b58126) (w 0xe4c22a49b78c06 0x16f42cd85ee88ab 0x26ee07e84ac9373 0x26f62b085c10be1))))) (q (q (q (q (w 0xda2457c8af0f01 0x17ba4dfc2f30646 0xec08e49c18b3a 0x228e21688a29387) (w 0x1f943f784b90fc5 0xf2c1e884a8938b 0x11f623e82d4938f 0x272613d81851145)) (q (w 0x1a3a4e5c57d0c61 0x1bac02c468f8e5a 0x273633486f08dd7 0x193a380c7010791) (w 0x1cd435549cf8b8e 0x1640b686ab8d12 0x13941ce844893a3 0x1aae355805893a7))) (q (q (w 0x275632c85c10bd5 0x231a4ebc9b7087d 0x36a4ecc4c5097e 0xfd42f740db811e) (w 0x197c1b349db87d6 0x277e30b863093bb 0xb4a4f0c5bd0c9d 0x279617d89e383fa)) (q (w 0x279e2f584fb0bd9 0x19a4f4c08f01b9 0x2d422d49eb8fbe 0xd8c27e836493db) (w 0x27c605d829e93df 0x27ce23284290a05 0x16d438187370e55 0xbc45147038792)))) (q (q (q (w 0x27d607482c89147 0x27de13e827500cd 0x134428385e30ca5 0x27e623280dc8bc7) (w 0x18c24fdc0b9053d 0x168c29549fd8926 0x169c13488c693ff 0x78a500c5d70bbe)) (q (w 0x156c43a4a0380de 0x24c0904a058aaa 0x19ae3358006940f 0x131c1e488c50e35) (w 0xc5e3758316918b 0x1bae003890b0d39 0x1e42347c68f00b1 0x25fc31a490b8cba))) (q (q (w 0x16ac286852a9413 0xca432c836a9417 0x24162048904941b 0x135a4ccc2431331) (w 0x102426c44d78812 0x135620484d489b3 0x2ba507c3330ca9 0xff421140af8036)) (q (w 0x107e1fe841e8847 0xe3a1c6c01f0719 0x7c1c8438f803e 0xae00c802a8723) (w 0xe0a016c0190059 0x1004264438386de 0x131e20084c68993 0x16e2265c4010995))))))) (q (q (q (q (q (q (w 0x100c2da45b98806 0xe161b783848b6b 0x16da210c3fd0841 0x740e445b78806) (w 0x72e00e81ca8393 0x2432445c5531115 0x1f7c457490d8a7e 0x26ae18e89aa915f)) (q (w 0x23fa498c2ad1261 0xdd44c248ff85f6 0x1c0e2018702930b 0x1a382c2fb0e09) (w 0x19c400346778cee 0x1e33a80068ce3 0x16233ac68d00b1 0x1a4402c46898d12))) (q (q (w 0x1a3636b828680b3 0xa1a348c6d9050d 0x1c241e442878db6 0x1a2639a86888793) (w 0x1b72342c7370d09 0x1cdc37946d78e6e 0x1b6e39b87268db3 0x23da335c7370cd5)) (q (w 0x1cdc34646dd8e6e 0x1bce39986fa8d1b 0x1a7a34bc7330d2d 0x1ccc35b469f8e66) (w 0x1bee39687128d6f 0x1c52338c72d0ce1 0x1c8435847098e42 0x1bde39086f68d63)))) (q (q (q (w 0x162003c721000d 0x1c841e440598e42 0x1a0637786808793 0x1a6a343c6ef0d0d) (w 0x1bbc351469b8dde 0x1aa637786a88d47 0x1aea359c6ef0d65 0x1bbc36146bb8dde)) (q (w 0x1b3637786cc8d87 0x1b9236ac6ef0da9 0x1bbc33b46e58dde 0xe361b8838c8cef) (w 0xe421c7c371071d 0xffc1c6439186e2 0xe3e1ff838e871b 0xe5a1c8c3ff0721))) (q (q (w 0x101c1ca4397880e 0xe662038398872b 0x11f2377c2fb11f5 0x7f41eb447d85f6) (w 0x3e416b47139062 0x128430c89548e2b 0x1c8631c8633091e 0xc8403380ef05a1)) (q (w 0x1ec42c487b48e4f 0x1cce28886088e5b 0xbcc13982790e4d 0x1cd607c82d48e4f) (w 0x22239bc0f51355 0x198247bc02f085a 0x23ee28285030852 0xa7a4d5c9e307ad))))) (q (q (q (q (w 0xacc1b189750166 0x1c8a508c31d05e6 0x11bc26380710cf2 0xd441a786350262) (w 0x229a509c6170e0e 0x16044634a1585f6 0x195c2854a1784b2 0x1d3c3374a19885e)) (q (w 0x19ba50dc811106e 0x1eba50ec7a70f46 0x42a50fc8690aaa 0x78a510c49902c6) (w 0x16c1414a23836e 0xffc3498390944b 0x28a612f85de944f 0xb72515c4b109cd))) (q (q (w 0x104446342dd84b6 0x28be07983d6945b 0x281a518c58d1299 0x1fdc1eb4a0781ca) (w 0x28d601181de9467 0x28de014855d03c5 0x28e601281670199 0x28ee25a84bd118d)) (q (w 0xe3a51ec50d0a59 0x290633a8a3f8de6 0x290e30885ab0c7d 0x73a477c61311dd) (w 0x10342834a458a4e 0x2926186834e948f 0x23ba525c37d0a45 0x12542204a4d8c46)))) (q (q (q (w 0x56c3c84a4f812e 0x6dc2904a5182d2 0x188c18688ee94a7 0x295e33b871694ab) (w 0x296621086690e19 0x296e18783110ce9 0x14ca52ec04112d9 0x32252fc3890b46)) (q (w 0xa8a530c01b0032 0x48a531c1c10152 0xc9c4ba4a65811a 0x1a0a533c36d06ce) (w 0x70429a4a698cd2 0x184c4324a6b83b6 0x29be18a864094db 0x29c62d3857f0bb1))) (q (q (w 0x29ce15083570545 0x29d621984850881 0x15fe2bf850f0a41 0x29de27485d10c85) (w 0x245a53cc3070c7d 0x2943be4a7b864e 0x29fe3d483d694fb 0x15fc292837f0db9)) (q (w 0x6c40dc866a9503 0xc4c2d6863e9507 0x26dc3044a858c46 0x29ba543c1b10a22) (w 0x2ba544c623097a 0x2a1a545c68f0d42 0x100431e4a8d850a 0x1aac0b84a8f8806)))))) (q (q (q (q (q (w 0x4bc09886409523 0x188c09c8a6e9527 0x1bae37580ae94df 0x12d423c4a958862) (w 0x110254bc433090a 0x31a54cc43308de 0xd4a54dc1530272 0x31a54ec26502ca)) (q (w 0x2a7e3118a9314de 0xd3a550c71b098d 0x322551c2550612 0x1a841c28023015e) (w 0x2984344868f0de2 0x54c1858350954b 0xdcc1b78442954f 0x2aae54c84c69553))) (q (q (w 0x76a556c1050881 0x2abe0f481a304e2 0x110a558c6bd0395 0x78a559c44107c2) (w 0x177255ac023002e 0xa420b81e1046e 0xa14336441784ae 0xff420084e8956f)) (q (w 0xa14399838489d3 0x1c2c33486770de2 0x76c28e85d89573 0x2aee12b82350472) (w 0x76a55ec26706a5 0x11120d1c19d0346 0x2af21eec3dd07b6 0x2afe156830b02a6)))) (q (q (q (w 0x2b061fe84030bb9 0x139a561c42109d5 0x640654ac5896e 0x2bc0654ac78036) (w 0x2b2e24284e69593 0xb2a566c02903bd 0xc3416e4acf8ae6 0x78c062835295a3)) (q (w 0x25c42d4895495a7 0x78256ac66b0cda 0x13aa005c1db0016 0x5940664ad782da) (w 0x19b452d4ad9804a 0x2b7609b80c695b7 0x148256fc2af06c5 0x99c3de4ae18362))) (q (q (w 0x5a41aa4ae384be 0x2b9e45b844a95cb 0x141a574c45f0ff5 0x183c4814aeb8852) (w 0x18fc11b81da95db 0x2bbe3118313049e 0x56601281590199 0x78a578c4250a0d)) (q (w 0x6c43364af384ba 0x2bde41883d695eb 0x88257cc30715bd 0xec4754afb83f6) (w 0x2bfe2d1857a95fb 0x107a4b3c967083d 0xca414f4b0194ae 0xa72582c2af1607))))) (q (q (q (q (w 0x1b72583c2af0652 0x162e2bf8a810b16 0x19b2584c0a91609 0xda585c099151a) (w 0x7ac1078213036a 0x2c3653181e083d7 0xfe2587c5a90bb1 0x23c1514b118082)) (q (w 0x189c1bf870a9627 0x6c454685230c4a 0x19e433a866d0a22 0x2c560ae80c68c4f) (w 0x2b0a58bc60b153d 0x2c661bf837d087a 0x2c6e0f1819b03c1 0x6e40f14b1d8cda))) (q (q (w 0x26bc3294b1f8046 0x1822590c4cf113a 0xec4b64b23850a 0xda592c4d100ce) (w 0x7a4107820d07ce 0xe3429643e7835e 0x2ca62678506964f 0xd9a595c1650ce9)) (q (w 0xca41b44b2d855e 0x2cc61948b2c965f 0x6f2596c3071659 0x178c48b4b338d6a) (w 0x8c49c45e386d2 0xdb453d83669273 0x12c444e4a7b855e 0x2cd618389b10c82)))) (q (q (q (w 0x194a59bc2ff14f5 0x233c0574b398652 0x2cf62d285289677 0x20ec4098751118d) (w 0x1cfc3df88c6967f 0x2aa44634b418f86 0x1adc0de4b4394c2 0x78c00e819b0cea)) (q (w 0x2d0c04c80c503c2 0x163c2c0848b1582 0x2a8c31986350b22 0x248c55f835502ca) (w 0xb8413382ad0c3a 0x2afe49188528337 0x2b060cd82e10c3a 0x2ae25a2cb010bbd))) (q (q (w 0x15fc29285f70c06 0x2d145a3c1d50a42 0x24f40668023004a 0x16a436e4b49855a) (w 0x2d2e0b88a910d5a 0x32420f802314ad 0x1cc5a5812d1262 0x295e15685df0bb2)) (q (w 0x2d22570c51115c1 0xab45708ac71552 0x2d3628788949693 0x26421e851f06ea) (w 0xab45708ac71692 0xff420185d69693 0x122c24d8b49169f 0x18742c486310926)))))))) (q (q (q (q (q (q (q (w 0x2d46386841e9693 0x2c5c01289671401 0x2a14563893d019a 0xe125a9c2ad0c16) (w 0x24f406684450046 0x3240118b4696ab 0x9a4548812d1262 0x29845548a5704ae)) (q (w 0x28025a3c2ad15c2 0x2a145498a9100e6 0x21a432d88790c16 0x18c4249848b0936) (w 0x1d44409883b0c3a 0x2d6655a838496af 0x110c2eb8607159d 0x1bc43868385083e))) (q (q (w 0x19bc09b81330cce 0x24f45638b4504ae 0x3340128023018e 0x4cc1654acf855a) (w 0x74c0d54b5b826e 0x1c3420f85df03aa 0x15d42d48b5b0d12 0x2b3c142851703de)) (q (w 0x94063893d158e 0x16e22d4c2ad019a 0x17e4301838d0a5a 0x110c467825703a6) (w 0x107c1c285d70bbe 0x1cbc37c870f0de2 0x16a41e486dd0cd2 0x94011893d16a6)))) (q (q (q (w 0x107a2d4c2ad019a 0x2d52567c5df146e 0x27365548a75139a 0x2d4e1b9836f087d) (w 0x20dc547865b1095 0x17e421986f10cd2 0x2d765a9844116aa 0x9a44b881f316b5)) (q (w 0x1ad40de8a3704ae 0x19b4333866b0d8e 0x105c3788b588d8f 0x105e463866904ae) (w 0x28de1fe840109c9 0x29842228a75082d 0xb2a20bca3716a6 0xa145adc12f0256))) (q (q (w 0x176452b8b4b0ae6 0x15ce1568b4f14c2 0x295e13480730bbd 0x2c6c5ac8ab50d8d) (w 0x1b1e01282690192 0x2d2e24d858f0c61 0x28e44e68155082d 0x86c1b14417946e)) (q (w 0x2d7e15789cd930e 0x24c093803b11d6 0x20f43c987cd082e 0x199431885890b02) (w 0x172c26d84930cbe 0x2d8630e82ad1696 0x2d24318848b168d 0x2d2c3fa87ff0b12))))) (q (q (q (q (w 0x2d242d44b638c3a 0x122c5a78aa91696 0x2d5a2d4c61d0c62 0x2d3c24585a9168e) (w 0x2d8c30e8b4b0c62 0x2bc01280c896cb 0x2a1454986a30cf2 0x17e421988790e16)) (q (w 0x2d744b184410cb6 0x1604317883b10d2 0x2aa45b18b650b12 0x18741568b4b14c2) (w 0xc1c5af4b5d85ca 0x18240d482ca96bf 0x169c3858677050a 0x21e43058b5f0c7e))) (q (q (w 0x49c090865b01ca 0x1e4c40987cd10d2 0x2d2c5638b490ffe 0x2d965b0861d055a) (w 0x2b845a6cb4d0a3d 0x2d9e3f887430ffe 0x1acc33b804f02e1 0x147c1ba850f0e16)) (q (w 0x295c5b38b5715c2 0x122c21e843916ca 0x18745a58631169e 0x2d5e04c809316c2) (w 0x19dc30381a30595 0xab45a5870b16ca 0xa41d441a38c3a 0x117c1c4882716cb)))) (q (q (q (w 0x23c42f845708ba 0x2c6a5b4c4b1097e 0x68c33b8b6b818a 0x17342e78b690e16) (w 0x182c5af86410c7e 0x48432d80e510f2 0x1d443e68869024e 0x1ffc41d87931026)) (q (w 0x2645ab85890b02 0xb945b08b5d0126 0xab45a582db05c6 0x16ac55841a38c3a) (w 0x2c6c0f080730bba 0x2cfc0128269019a 0x21e43058a85162e 0x20ec43486dd0cb6))) (q (q (w 0x2ac61568aa90ffe 0xb125abc0a50f21 0x181c05781370266 0x1bc41c28443119e) (w 0x2aa438586690d46 0xbf43bf4b5d8046 0x2d7c1624b6185fe 0x48433b80e5050a)) (q (w 0x1f345b0870b024e 0x20ec3c988130ea2 0x2ac404980990ffe 0x160424f84930916) (w 0x248c31986350b22 0x68e30e8b4b0346 0x2ac61568b09018d 0x5542718ad50bad)))))) (q (q (q (q (q (w 0x1d2c2bf81b91562 0x28e43fc882f101a 0x177a56ac2ad15c2 0x55427188c704ae) (w 0x125c2438ad51562 0x136c32f8a390c62 0x1d2c2e582ad0c3a 0x16243fc882f101a)) (q (w 0x8c012866e89c7 0x20343a582ad019a 0x295c5484ab1905e 0x1d2c1568b171562) (w 0x2ac63058a85105e 0x25d2251c7190945 0xabc38cc36313e2 0x2ac256ac831060e))) (q (q (w 0x214432d885b15c2 0xb943fc858909c6 0x2ac62d3863e89c7 0x2732271c4e310a5) (w 0x273601d82af1362 0x20c43e3878d0126 0x1e342718093024e 0x1fe416d82e305ca)) (q (w 0x56458b867889c7 0x16244294b09855a 0x68c2718abe96bf 0x18fa0d1c61d1582) (w 0x21e2271c60b061a 0x2afe43a88690cae 0x1c3401484230751 0xc2c3448aa5144e)))) (q (q (q (w 0x183c30682c30886 0x2b6453085fb0bf2 0xc0c3e54aa5855a 0xc0c3e84b698f22) (w 0x138c55f4b6d8f2e 0x2dbe30e856b0b06 0x210c27186571095 0xd525b8c403106e)) (q (w 0x2dd61328b7382ca 0x2dde3a78811118d 0x2de63aa8817118d 0x2dee3ac881b118d) (w 0x231c50983710899 0x1d1422688c496fb 0x190405f8b7d003e 0x2dec305830d06a2))) (q (q (w 0x10e45bb8b790cae 0x2a9c5b88b751686 0x124c1f2848b16de 0xb8455186330c6a) (w 0x1482462c2ad0c3a 0x2cea541c50f1506 0x1a7c0118a83070a 0x24f406380cd0db2)) (q (w 0xab454889710cea 0xc4c2d8863e9507 0x2c5c3058a8316df 0x16bc0e54a83855a) (w 0xafc33585750d7a 0x2c7c28f84370c12 0x7843ff8b718a1e 0x9406680711636))))) (q (q (q (q (w 0x1d0c3f887f51506 0x2dfe156860b16de 0x1fd404c843d16cd 0x10c455c88ce96cf) (w 0x3343208023098e 0x2d0c0b88313127a 0x1acc1568b170c16 0x2e0636e871b0e16)) (q (w 0x2cea5c1cb1f0cd9 0x2e0c59dc1bd156a 0x3240388b1b03c6 0x1aec5c08025019a) (w 0x2dfc38589550d46 0x201c5b386bb962e 0x122c24d87fd0cae 0xab430e86310926))) (q (q (w 0x1d0c3f887f51006 0x132a5bfc2e305ca 0x108427584e502aa 0x250c36e870f0e36) (w 0xab453a89631472 0xc6455782ca970b 0x17ec36986ed0362 0x25c431380590cd6)) (q (w 0xa43878420970f 0x4e425b80cb0dba 0x2e1c0aa84e709d6 0x2e1e5c28099055a) (w 0x1c2c5c4c433087d 0x2c6c0f186770a3a 0x940b384eb00ea 0x3b40338229170e)))) (q (q (q (w 0x49c090803b01ca 0x18ec5c280930132 0x1fd415684db0cc6 0x2e1e3fb87430fe2) (w 0x9458d80710199 0xe043858b810cee 0xab422084450866 0x1fcc57488fa9717)) (q (w 0x11e41be84b1097e 0x3943858433087e 0x26454681210cee 0x201c3058b8b0126) (w 0x164c5c387fd0cae 0x2dfc31787ff0b06 0xb8c17287bd0f06 0x1fd4401861d05b6))) (q (q (w 0x1ffa47dc7430fe2 0x6d433b4ae98b06 0x78c5c1859916ff 0x9406680711636) (w 0x255438582ad1702 0x3a25c3c3c90e52 0x6a416482c3026a 0x10e433b82850c12)) (q (w 0x1c2c3548b870132 0x195c403860b15d2 0x124c1f2848b0ffa 0x23ec3198635093e) (w 0x200c3fa87f10e86 0x21a20d4c61d118a 0x1c458d81e116e2 0x2a0c5b78025019a))))))) (q (q (q (q (q (q (w 0x21b432c88710c16 0x29841e383c5067e 0x2dc443a48fb855a 0x3340388b1b03c2) (w 0x182c5418b6f004a 0x23ec32e865b1102 0xf1419f82ad14c2 0x273409348fb878e)) (q (w 0x20e43c887cb1717 0x1e5c5c587d0971b 0x2e4632e8b8f908a 0x23ec5c6c093171a) (w 0x2e0c43448fb85b6 0x9406680711636 0x255432c88711702 0x298419f883710da))) (q (q (w 0x21d25c9c2ad1552 0x3340388b1b1706 0x22044aa8b81004a 0x2e4c32e865b1086) (w 0xcfc1568a611552 0x19b457088689707 0x1d3c41b881112aa 0x2e0c04980991722)) (q (w 0x124c245849b11f6 0x18c416d82e305ca 0x2b7a47dc61d0c66 0xc1c56fc7cd04f6) (w 0x196443c860b0c7e 0x15ac2c18b9190ea 0x23ec17182db0c3a 0xc4c0f682ca9727)))) (q (q (q (w 0x2a2433b88c701d2 0x1ca42cc8b850702 0x28e438583c90d52 0x10cc1f18b83146e) (w 0x110422286070bf2 0x1aa61568b5314c2 0x1f525c7c093171d 0x2e56426879b1716)) (q (w 0xaf43834b978c16 0xaf630e84b5152e 0x11c028827103c1 0x1b5433b8019003a) (w 0x2e5415e8b998e16 0x2e3c32c8b97151a 0xb6c19f861d0b26 0x18bc5a982e505c6))) (q (q (w 0xf243944b958126 0x1b4c13847298b32 0x7411b80591737 0xa540d681df03c6) (w 0x59c0628adf06ae 0xaf439483df09d6 0x196443c8b971512 0x28dc5ca8b9110ea)) (q (w 0x24c1568b53067e 0x18bc5c986a90132 0x23ec16d82e305ca 0x197443443578c3a) (w 0x1aa41ab8b8c972b 0xb8c172862f1726 0xd5e47d861d05b6 0x1aa62c18b9510e9))))) (q (q (q (q (w 0x196c33b8b971519 0x205c421886d0e16 0x19da5c6c0930eaa 0x20445cb870b151a) (w 0x197432c874f106e 0x1ca25c6c093171a 0x21d4201865d1022 0x2e0c04c8b8d1722)) (q (w 0xa140f482c89707 0x48433b80e5171b 0x2e465c380930132 0x21b4385865b1102) (w 0x1d5440b88430f2e 0x2e443854b93867e 0x20dc408879110e2 0x2e4c32e86590e9e))) (q (q (w 0x1e5a5c1c33f1706 0x1aa45c182ff1216 0x127c24983e50916 0x6a447d83570c6a) (w 0x160c42941a98c3a 0x1fe4170861d0c66 0x182c186870686af 0x11bc428865710b6)) (q (w 0xf941ab870b090e 0x2dd431986350cf2 0x1fe41708aa3154e 0x20bc406874b0c3a) (w 0x2c7c3354357855a 0x9c442982ad15c2 0x28e402c89710da6 0x20bc406874b055a)))) (q (q (q (w 0x182c5b78a89067e 0x23ee0498b8a8d53 0x1e343e388310d52 0x242e4d883628d53) (w 0xa441089c9055e 0x190426f80cd0042 0x1d2c51c86790626 0x9ec544882f1062)) (q (w 0x1aa438589c991f6 0x125c24387c70f1a 0x18c416d82e305ca 0x2034156861d0c66) (w 0x182c42b882f1062 0x12e456a884e8d53 0x242a56ac63d0c7e 0x6b411382af0076))) (q (q (w 0x20c411b823103b6 0x28ec2c988529217 0x20bc406874b1216 0x9ec2b5878d0afa) (w 0x28e2485c8570f8e 0x2be4320890b11f6 0x1f1c3c6827b15aa 0x187416d82e305ca)) (q (w 0x1f1a485c8571062 0x18742c3856b15aa 0xbfc41889c895ab 0x2e0e0da866c9393) (w 0x27a577caef035e 0x28e412e81e30026 0x1f1c5778679004a 0x1c2c4aa869b1392)))))) (q (q (q (q (q (w 0x121c3c682ff15aa 0x242c31a83e50932 0x216c3058a890d52 0xd5c32e865910a2) (w 0x1d2c406882f10ae 0xab430e81a30352 0x2e0452b85a88347 0x18c424584931696)) (q (w 0x9c458d41a98c3a 0x25c402c866b0da6 0x1a6e2c4877286af 0xb8430e86a98c66) (w 0x994463490b8ec6 0xd441a7856b1526 0x1dec305830d09c6 0x1dc448587770cae))) (q (q (w 0x18d424983e50916 0x1d9430e8aa30c66 0xb8415487690e72 0x2945c549c98ec6) (w 0xb943ad875f0ed6 0x252256ac2db05c6 0x1dda577c3810372 0x124c3b8865d0d36)) (q (w 0x187456a86330c6a 0x68e0d1876d1392 0x24f4221812d1529 0x2d14156837d1262) (w 0x2b841338b1f15b2 0x15c4385469b855a 0x2b8434d843d0cee 0xab413385d9163e)))) (q (q (q (w 0x1f643a0869b8fce 0x1d843eb84db0fba 0x19943188b4b0916 0xa41c249c98b96) (w 0x19dc3458ae11636 0x541ed870b12aa 0x186430d843f0882 0x1d044e485ff0c5a)) (q (w 0x99c2ef87dd0fb2 0x27263b082ad0fae 0x126c0a98239118d 0xd541a786190c36) (w 0x2b565ba86330c72 0x1d0413385d91392 0x1d8415687dd0fb2 0x10451749c98fae))) (q (q (w 0x1f7c05281270242 0x1b163628970945f 0x22543dd8569145d 0x1f743ec874115de) (w 0x10f45a64b4595c2 0x1d045708b450132 0x122c24d87dd0fb2 0x2e463b08b458c62)) (q (w 0x147c2208015112d 0x18b45c9c6190c36 0x2b845c885fd0bfe 0xbac17487810fce) (w 0x1f5c3ee87d90e82 0x1f925c8c1a30fc2 0x18e43f784930cae 0xb6c5c84b958332))))) (q (q (q (q (w 0x1f844e487eb172a 0x4dc1a949c98346 0x6ac06680c703a6 0x8a45a181f502a6) (w 0x484076803b13d6 0x1b3433b80a5024e 0x180c219851d0e16 0x11042228aef0c0e)) (q (w 0x1f743ec874115b2 0x26bc32a41f58f76 0x182430587ef0b7a 0x10fc23c85190962) (w 0xa1c236843307ae 0x1f7c33b80070e16 0x2e463ee87d90e82 0x1f9432a81691455))) (q (q (w 0x28ae3ef8657135e 0x1bcc46384c50719 0x117c3f14b9592aa 0xe245ca84bf0776) (w 0x9941a1852d0c82 0x6942b081db0fd2 0x182c2148a870bda 0x16fc51587ef0cc6)) (q (w 0xdf44fb89eb0452 0x26dc29180ed1112 0x2e440d88511145e 0x1f743ec87410fbe) (w 0x1f9c2be87d7055a 0x39401d87e10132 0x49c02083870242 0x49c01d80310126)))) (q (q (q (w 0x164c3f581f50126 0x1eec3f385890b06 0xba4315862f0f02 0x1d843f082ad05d6) (w 0x28ae4e481a30fae 0x2a1e12a830f069d 0x231c0a9831106a1 0x1fbc5ceca871723)) (q (w 0x124c24587e50cae 0x2dd43ee87d90e82 0x5a458c8b84973f 0x195c36e87e50e1e) (w 0x18d44d487ef0c36 0x164c3f58b9f133a 0x1f743ec85890b06 0x1eea58cc2ad16ea))) (q (q (w 0x96c5724ba18b0e 0xf8c32b87290fca 0x26a43f786190c36 0x1f9a5d1c99d0c6a) (w 0x1d843f08a2b1632 0x28ae4e481a30fae 0x1eec0ad83030f01 0xb6c133859106aa)) (q (w 0x2e7c1818ba0974b 0xb6c24f83e50f02 0x1fac5d18ba50fd6 0x28ac16d8b19174a) (w 0x1f743ec87d71392 0x68c3b087e1055a 0x95c0f885749393 0x7c62878a710b4e))))))))) (q (q (q (q (q (q (q (q (w 0xbbc37086c90ce6 0x1c3c0128ace9457 0x97c0db8a8103c6 0x1f9432d87ef1456) (w 0x124c316848b0936 0xcfc3ee87d9093e 0x17fc5c94a2b95c2 0x2b8451586310bfa)) (q (w 0x1f9c3ee87d90e82 0x124c4ef4a2b855a 0x197432c87e50fde 0x124c32d87e49503) (w 0x28ac0cc86390fde 0x1f9a515ca810fd6 0x281c54b4a818b12 0xbbc370867314ea))) (q (q (w 0xb6c3ee87d90f02 0x29d452c84ea940f 0x25c4ae815d02b2 0x16542c18593140e) (w 0x18bc31587dd0fb2 0x19643f287ef0fce 0xab454087eb0cba 0x28aa503ca2b067e)) (q (w 0x124c4ce4a2b9502 0x19643f287ef159f 0x281c51587eb0cba 0x68c3b087e11392) (w 0x124c1728b628347 0x18c424d848b16ce 0x272630e863305c2 0x281e2668a5d1465)))) (q (q (q (w 0xea4054838908b9 0x11a43f980291262 0x141c282840d0852 0x9d45924a07940e) (w 0x1ffa4dcc5071372 0x1fcc01483ab06fa 0x281c4dc840d0852 0x1aec40349b98fee)) (q (w 0x2d9c4e488031372 0x1d0c3de87830ffa 0x122c24d87f50fe2 0xb8417182e50926) (w 0x68c319863105b6 0x1ffa35dc2ad0c3a 0x66e0cd89c98b12 0x21a24fac60713e9))) (q (q (w 0x124c41b8b770b06 0x332503c49b0916 0x2ad41638a2b8692 0xa1433680e90046) (w 0x1a9c4fa84430c12 0x298455286750d1e 0xa141644a5d855a 0x19d433680e5154b)) (q (w 0x2643c987510242 0x15bc2c18a5d0126 0x18741e283c70ada 0x122c249849f0c5e) (w 0x2ca44194b198936 0x182440e860f0852 0x2ca6221851906fa 0x20cc41f84cf1335))))) (q (q (q (q (w 0x17e430184310a52 0x2c824cdc40307fe 0x20fc4198b638b82 0x14642fd85290892) (w 0x100c1ff84431652 0x2cfc4cd840107f6 0x266e1568b431086 0x7840f98349058d)) (q (w 0x740028ac70d9a 0x16463870b0032 0x194432785c51649 0x2c96093803b135e) (w 0x48407280051016 0x1cec3c288c69653 0x2ca65bc8b2916cf 0xfec4218b250f11))) (q (q (w 0x2c644cd80931652 0x122c24f819b0c3a 0x2a8c5538a070936 0x266e156862f16ea) (w 0x26433680e91549 0x15bc2c186a714ba 0x281e33a868f0ada 0x1f0c39f87bf1682)) (q (w 0x124c24f862f0c3a 0x2d9a52ec49b0916 0x1e2439d8785140e 0x2a9c52e899b0606) (w 0xab430e8b751546 0x124c24f862f0336 0x19b24cdc49b0916 0x2c92503c9550a22)))) (q (q (q (w 0x1ef418189b90126 0x1fdc40187830ffa 0x1aec0cd81a31336 0x2df24cdc493093e) (w 0x39405f80050e8a 0x182c186812106a2 0x2d0c5bd80930872 0x124c24f861d16ce)) (q (w 0x2a8c5ba849b0916 0x212a002c2ad154e 0x12552c40309c6 0x2dd45518aa71632) (w 0xab4552819b0c5e 0x15ac27140058c3a 0xc0c3cd8b6709c7 0x2a9c52e8aa5000a))) (q (q (w 0xab430e8b751546 0x122c24f862f0336 0x2c2c5c340058936 0x182c574872912aa) (w 0x1fd43f88743100e 0x66c30e899b000a 0x122c249849f0d76 0x2a9c59f40058936)) (q (w 0x266e1568b751546 0x334063893d16b9 0xf9c3364a5d855a 0x5c41278a5d0132) (w 0x1acc34389550cf2 0x7a433b43e78e16 0x4ac06482c70046 0xab452e812d025e)))))) (q (q (q (q (q (w 0x4d41614ae98e16 0x19b414281e90592 0x4d64aa8ae90132 0x97458d8b7f03c5) (w 0x1c2c09a83e7004a 0x266c3fa87f10e86 0x126c00285950b0e 0x18bc24f84930916)) (q (w 0x1635d82ad0c3a 0x7a60e181ed0355 0x181c301851d0cda 0x2d4c220844515de) (w 0x6c428881e883db 0x26433681e9850a 0x1ff20f6cb5303da 0x2c5c4038b851372))) (q (q (w 0x200c3fa82ad16a6 0x7041838b128587 0x144455781ab0596 0x19b407282850362) (w 0x2c7c16180930242 0x1ef43a188c704e2 0x1fd438586d512aa 0x78a161c2ad16a6)) (q (w 0x33428e86d580e2 0x2b224cdc025088a 0x2c6c30789b980e2 0x266c04c866d151a) (w 0x7b41618049004a 0xab45a989550d3e 0x1932161c7430fea 0x12d44038aaf8b7a)))) (q (q (q (w 0x11e42588aeb0ffa 0x48402080e51466 0xdf404987f3024e 0x11b4219843f0882) (w 0x1ffc2c185930586 0xb9440187830f7a 0x18d416d82e105c6 0x68c35d819b000a)) (q (w 0x10f428f40058c3a 0xb945a4850f168e 0x126c24584930c66 0x66e5a7861d0c62) (w 0x15cc12682af06d9 0xb6c19f85a914ae 0x122c249863305ca 0xf1c30e86310936))) (q (q (w 0xb2c30583188587 0xa1428b81ef0c12 0x1a9433586ed01d2 0x7be1e3897100b2) (w 0x2e2a18cc257161d 0x145e3e68793107a 0x78c2b9c6671665 0x24c28b46bb9636)) (q (w 0xcfc0cd82c30ddb 0x18cc17282e305b6 0x180c296419b8c3a 0x16e40e984430c1a) (w 0x8c2eb85df070a 0x24c4064838d083e 0x14c098812d15da 0x1c3c39586f102e2))))) (q (q (q (q (w 0x2d1c52b86f90d5a 0x16a40d486dd0cd2 0x18cc1728a611552 0x18c424d848b0926) (w 0x6a61568b4f0c3a 0x14940d682af0529 0x1efc5c587848587 0xb0c37645a99016)) (q (w 0x66c0d48093087a 0xb9417182db067e 0x66e30e86310c66 0xdb43ea827b1101) (w 0x7820d4c2af1662 0x94066807116e2 0x6a43058a8316de 0xf1416d833f15c2))) (q (q (w 0x2ba61568a61078e 0xab4498812d1279 0xcfc54181a89617 0xab453083c7078a) (w 0x2c3e30581a89507 0x1ae422186f70709 0x14a237bc1bd152a 0x1afc1c681cb0b5e)) (q (w 0x180c05786a10dfa 0x1bdc55a8443119e 0x15ca35fc3c7055a 0xf1c35f83ab156a) (w 0xab40f081e31636 0x1c458785738352 0x9406480cd00e6 0x2ba4541804b0092)))) (q (q (q (w 0x1afe16d82ad14c2 0x6a237bc50f0a3d 0x1bdc28b4a8396de 0xb6c35f8093087a) (w 0x9ec21489bc8a2f 0x210c425881d107e 0x1afe5a18b41106e 0xcfc0d48a8f1701)) (q (w 0xab45878aa914c2 0x2a540268894952b 0x2aa45308ae115de 0x2cec0f14ae9855a) (w 0x1a7435c80711636 0x1b741e480c9019a 0x2a540268049004a 0x2a561568aa915d2))) (q (q (w 0x6a2574c2310e05 0x2ba4126836914f2 0x26140d381a103b6 0x255433682850c12) (w 0xb0c58787511076 0x26421e84390b52 0x66c28b8a950126 0xb94249848b0936)) (q (w 0x18cc31882db05c6 0xe120cdc2ad0c3a 0x1ab437881711616 0x2aa436e866914ba) (w 0x5c409680c88343 0xab452e81a10046 0x68655486dd0d5a 0x4bc0d3c12b0589))))))) (q (q (q (q (q (q (w 0x1ab422181710c0e 0x2aa436e8a5d0342 0x27d455a84428343 0x2c6c0f181f3037a) (w 0x12c024802504d2 0x68436586b90d4e 0x122c41d83c90ce6 0x1874317849f0926)) (q (w 0x16442c48581067e 0x6f61568aa90b1e 0x2d6c1c2800103e5 0x2d540b880531616) (w 0x19a435686cb0de2 0x111415686dd0792 0x9a437886c684d3 0x181c219883b0cd2))) (q (q (w 0x105c220844505ca 0x298455481bd0c6a 0x160419f82ad0c3a 0x6f62c785910b12) (w 0x9a65b08b31172d 0x25c2c48b610dd9 0x6a20dec1bd0b22 0x2aa4530833f170e)) (q (w 0x210a161cb61055a 0xb0c20bc3fb14f6 0x160c30e84930916 0x66c2ca8b610b26) (w 0x145e58b81a88587 0x29844aa81ed1686 0x10cc4cd8b611552 0x1afa0f6c2ad0882)))) (q (q (q (w 0x15c51b8a8f0a52 0x7b41ff840300aa 0x17e4301843306fa 0xb0c22084451336) (w 0x160c2ca82ad0c3a 0x22aa0f6c19b0b26 0x2b1a161c61d05ca 0x11c0b8c04f02e2)) (q (w 0x1ab41348a8d0cda 0xcfc15686dd12aa 0x2d8404985a90132 0x1874249848b082e) (w 0x16545b085930b06 0x1ae65b08b0e882f 0x2d8435fc2bd0351 0x8c40ed46c78b2a))) (q (q (w 0x2bac3a346ed846e 0x26e2313c6271436 0x9433581e30d3a 0x130c3768627008e) (w 0x18fc38384b1097e 0xdf430481a90572 0x1b1c21f85190a3a 0x16a419f8b990866)) (q (w 0x2e3c35c8a8d0c6a 0x2d8404c85930b06 0x66c2ca8093082e 0xab416181ed0c3a) (w 0x178c57e81268c4f 0x28dc3e188371096 0x189c54783fb0f12 0x24c20b8b8f0d72))))) (q (q (q (q (w 0x18742ca8b6103da 0x145a0f6c2c30336 0x27d220bcb61055a 0x2a0c0f789710d4a) (w 0x2a420f7cb61067e 0x7bc01180cd1506 0x2d841568a61067e 0x1cc038857283df)) (q (w 0x12c01280c9019a 0x2984394856f03de 0x2d8458784171552 0x2a3c0d441ef855a) (w 0x7be5b08b0f03de 0x9458d8b8303c5 0x255452e81a100e2 0x6861568aa914c2))) (q (q (w 0xfec4218b370f11 0x126c0f785870342 0x187431784930916 0x7b4161819b067e) (w 0x6a453c83668343 0x105e2b581ef855e 0xf8c28bc83b0e52 0xb6c17185f90866)) (q (w 0x68431a8441088a 0x7b40cd861d1552 0x15ce41d87288343 0x2d8458785a90a2d) (w 0x5c409a83e68a2f 0x4d636e86ad055a 0x11c012825d1639 0x4d61568955026a)))) (q (q (q (w 0xbfc40b880b14f5 0x20ec09a41718f0a 0x126c28b858702e2 0x187431784930916) (w 0x26404982c3067e 0x1aec11881ee826b 0x29ea0b8c33f06ae 0x59c06281710e92)) (q (w 0x2641ef84eb02aa 0x1ca20b8c87516a6 0xb8c20b81710d7e 0x18745a9863505b6) (w 0x20f459a886882e3 0x5c443a81a915be 0x187431a82db05c6 0x18d417182691076))) (q (q (w 0x7b40d08093026a 0x140cd81bd0586 0x16156861d0346 0x216c4278b6310a9) (w 0x20c4305860f0c1a 0x8c5158b1e826b 0x5c60f982c70cda 0x148a0cdc2850e65)) (q (w 0x181404f80150026 0x66c0f981710592 0x11c42398851026a 0x1654463848f090e) (w 0x2034156861d0b06 0x19d434b83e505c2 0x1d2c41780590d96 0x1874319863510a6)))))) (q (q (q (q (q (w 0x215c5538b751546 0x2b0415687f905c2 0x4d600281a30ff2 0x1f1c0b8c2af14cd) (w 0x187431982db05c6 0x295c06641a19062 0xbf40b841a9804a 0x20c42c887c7037b)) (q (w 0xb6c53d41a18342 0x215c418861d0c66 0x215c4188a7a83db 0x19b40d7820c83df) (w 0x93c16489390202 0x245c506410183ce 0x2c2433c885b0252 0x56441788310e96))) (q (q (w 0x24e455b4129855a 0xabc094824f0202 0x123c2c3870b12aa 0x18d43c687c707ca) (w 0x7bc16d82ff05fa 0x20bc406874b0c3a 0x4060f682ad10ae 0x161c3858b8d0ced)) (q (w 0xf9404a848f01fe 0xbf431a878d0f8e 0x4040f782db05fe 0x20343a5861d03da) (w 0x1409a81a1105e 0x160c3b940058346 0xc2c0d3835081ff 0x2c8405d88e48203)))) (q (q (q (w 0xa8c0548aed0ede 0x1dec26481c10ed6 0x1ac183830d03c2 0x1a41328355069e) (w 0xaa45518739118e 0x1d9436e871b0ee2 0x4ac16341298ed2 0xb741a8828503e6)) (q (w 0x1b34094830b0202 0x2a8c3b487650e16 0x242c3bb80ff0552 0x126c24584930c66) (w 0x1d8c170861d0c6a 0x4e427340ff8eda 0x5c43af4101825a 0x4a63b582db05c6))) (q (q (w 0x18cc2c881bd0ebd 0x1d6a095c76b0c3a 0x4ac3bb82c3166e 0x3fc3b5876d0252) (w 0x23aa002c1a3000a 0x3fe1b3836d04f2 0x18c4249848b0d35 0x1f743ec87411696)) (q (w 0x143b087e10fae 0x1f9c57086768253 0x10fc04c83db0e16 0x18b430c861b0882) (w 0x2a042ef81290bfe 0x1f743ec874104ce 0x143eb87610fc2 0x27dc2df85ee8253))))) (q (q (q (q (w 0xec51780ed13d6 0x7d404981270242 0xf7c2be87e70b06 0x124c2758631081a) (w 0x1d8415687df02d2 0x1eec175878105b6 0x193a095c7d705d2 0x49c2de803b135e)) (q (w 0x68c3ef80a5145e 0x1f9a09ac0050f02 0x1d843f08781168a 0x26dc44441a1800a) (w 0x8842f781ad0852 0x27ac4fb81fb0b7e 0x48401d8a2f01da 0x18bc0fa8093024e))) (q (q (w 0x6842c185930afa 0x68c09587e50fce 0x1d8415687e10fbe 0x1eec175878105b6) (w 0x4a43f587d705d2 0x2b8444b4129800a 0x110421f80990fce 0x18b430c861b0c56)) (q (w 0x1f643a081290bfe 0x143b087e10fba 0x4ae01d81268253 0xb6c0b8c7df02e1) (w 0x182c59687068343 0x141c2588b310fde 0x177c249840d0fca 0x69e2c8825f0c62)))) (q (q (q (w 0x1faa0dec50f14a5 0x1eec0d381ed94f6 0xb6c3f087df0342 0x69e59887ee8343) (w 0xb6c09481a10c2e 0x1f9a094c0050346 0x2dd45ce41a18b06 0x1fac49187e683df)) (q (w 0x6840f787ef026a 0x1f5c3ee87d90e82 0x127c24d848b0c66 0x1d8415681290c6a) (w 0x19da0d0c0050fc2 0x231c11a81db035e 0xd3c49c870b02a6 0x1eec12d858706aa))) (q (q (w 0x1f643a081a103eb 0x18cc3eb8b750fba 0x4a431a849b0916 0x143f08761055a) (w 0x68418181f48343 0x127c245849b0f02 0x1f643a086350c66 0x1f843eb8b750fba)) (q (w 0x143b082ad0252 0x99c56a85d88343 0x231c119821283eb 0xd3c49c8153006e) (w 0x8363dd825b06aa 0x1a0c0fa87eb026a 0x18e424f849b0cd2 0x2dd43ee87d90e82)))))))) (q (q (q (q (q (q (q (w 0xab409487e10fae 0x1fbc30d86190ec2 0x7d600281a10c2e 0x1f9c2c481350fd5) (w 0x110404b86170fde 0x6842ff81f50c52 0x4d600287e10ec2 0x1eec12d8b6b06a9)) (q (w 0x1c2c33b8135049f 0x26a422083e3002a 0x1f643a081f50c52 0x1d8415687e10fba) (w 0x17fc00287d70252 0x4d60d0861b0c32 0x19a418186830419 0x18e424f849b0f02))) (q (q (w 0x2dd43ee87d90e82 0xc0c12741f5855a 0x25c38587810cee 0x26a422083e3002a) (w 0x186c09a81f50c52 0x1f5c0d085ff0c32 0x1f843ee87d90e82 0x4a40028761055a)) (q (w 0x6860cc81a6826b 0x7b20d3c279114d 0x6840b887bb0b22 0x127c50441718fbe) (w 0xbfc3c080970343 0x68c094813502e2 0x1600287610fc2 0x1082094c2e10ffd)))) (q (q (q (w 0x124c275843f07b6 0x23143ff413582d2 0x10a42e085e882e3 0x14ec4138873143e) (w 0x7b605287948347 0x68c39484e310f1 0x1ffc0b8883b1026 0x122c24d857d10ea)) (q (w 0x80c31a86330926 0x152c2ad81290c3a 0x224a0fac5550abe 0x18d2106c5550252) (w 0x97630e824f8926 0x142aa855b02e1 0x20941c9885c82e3 0x10a422f850a84d3))) (q (q (w 0xb76438882d10ce 0x68a1abc83716ed 0x15f42a5855f0aaa 0x2d0427187d48347) (w 0x2b442c38b7a87cf 0x2a8c5538aa507ce 0xf9e156861d16ea 0x2bac30588b10bd1)) (q (w 0x1fcc40387fd0852 0x157c29d81a307ce 0x126c106857d0c3a 0x21d409484930916) (w 0x18d20d1c5550ab6 0x68c30e85550252 0x4a600281f502e2 0x1dca0b8c3070ca5))))) (q (q (q (q (w 0x68e00285550252 0x182c30e8af90c7d 0xf8c47d844483eb 0xaf40fa856b0e52) (w 0x26744ef82e50f26 0x20f440988790c16 0x9ec10186591076 0x7d632e8a1f0926)) (q (w 0x1f3443c82e31339 0x19740fa8a1f0926 0x15542ad88750cb2 0x7d441e8a7a83eb) (w 0x68c2ad855510ea 0x142aa8853000a 0x7d616d825c8347 0x165c2c3848b0e15))) (q (q (w 0x127c4ce420d8cf2 0xbfc1618792857b 0x68c00285550252 0x214c00285550ee6) (w 0x15543f380050aaa 0xecc2824005800a 0x2fc27341298a0e 0x184c25c89830896)) (q (w 0x22ca0d1c4930862 0x2e422c43b384ce 0x1f2c180879087cf 0x3fe17e80fe882f) (w 0x24f222cc48b0c69 0x11c6153809702b6 0x11ce28f8603087d 0x294a271c37d0aae)))) (q (q (q (w 0xbf41b645178b2a 0x297c31e45a984f6 0x1e022f1c6130892 0x186c385462785fe) (w 0x2782314c6310c32 0x2702341c6570666 0x19ba213c27d084e 0xac415040ab8156)) (q (w 0x6f62c281bc8d37 0xa7414f81cd123d 0x3322c2c2b31362 0x73a04ac023012a) (w 0x1a4c1c646ad864a 0x1a4e2958529038e 0xe3435cc6f312a9 0x1afe07882d48d77))) (q (q (w 0x1b1e12282470c9d 0x231a366c15706a1 0x5a445e473387be 0x229e2c685d88f87) (w 0x28b2458c1d50199 0x188446348bd883a 0xc3c12c8352918b 0x23ee218844891cb)) (q (w 0x18fa462c61f1189 0x17462e888bd0c3e 0xd3a485c97506c9 0x12ec492491f85d2) (w 0x70434d49398972 0x26e62fe86309337 0x282a4e0c4830c69 0x70429749e18a7a)))))) (q (q (q (q (q (w 0x27d60ae88a48a5f 0x282e2d685a7118d 0x231c50dc6190c65 0x286a50bc259142e) (w 0xc444634a1b8b02 0x54c4924a2b861e 0x2dd41aa834f046a 0x26e428f4a2d83c2)) (q (w 0x5d44d8890a945f 0x4fc14f490b830a 0x295e2fe851e94a7 0x297625d84b3118d) (w 0x297e132816b06a9 0xd8a533c16b118d 0x255253cc307029a 0x18d431983e5090e))) (q (q (w 0x2a5630d86349507 0x122c4634aa5890e 0x2ade04c866a956b 0x1f9c560c5890bb1) (w 0x160c0d8889495a3 0x2b7e24984e695ab 0x1c6c2644af982d2 0x124c46e898295fb)) (q (w 0x1eec2ca87e691bb 0x19cc38f84ca9613 0x18642c386328997 0x2c3e2e2864e9617) (w 0x193a589c0b311cd 0x52c3274b1791d6 0x193258cc5c10c9a 0x18ca58ec4cf0cae)))) (q (q (q (w 0x1bc2ef4a5794ae 0x15543cf4b2180da 0x2c644894b258fce 0xfdc0224913937a) (w 0x2c5a1fbc121023a 0x5d40334b178cb2 0x2cb62ad879e9653 0x1fb2592cb250fd9)) (q (w 0x16ec29a4b2d965a 0x2cce2dd89189663 0x802594c1851651 0x2cd6113821f0b36) (w 0x14aa59bc5c11639 0x37a59dc231045a 0x24525a2c0e3027e 0x12cc4e949158b92))) (q (q (w 0x40c08384ea968f 0x123e2478a949693 0x26f42e0842d162d 0x143c503442d8cb2) (w 0x122425a84e6937b 0x110c301851e8913 0x18642c18632940f 0x19641948364952b)) (q (w 0x2d6e4bf8630962f 0x2d763f782e50f35 0x26323c5c78b07ad 0x2b43fd4b638c2e) (w 0x2dae24f8962815b 0xb125b7c4cd0ca1 0x1a9c46380e90c4a 0x2dc14f46258d1e))))) (q (q (q (q (w 0x101c1c383b896e3 0x14aa5bbc3cb080a 0x19325bcc50d0a7a 0x19a5bec40b0812) (w 0xc0c14a4b7196e2 0x2dc64d88b7096ff 0x277a4f0c61113c1 0x14f42904b818b12)) (q (w 0x2e162c48b838a1a 0xd92587c32b161d 0x11dc0754b87863a 0xbd4594836281d7) (w 0x1fe413187c69717 0xfc61f88386971b 0x1e4a5c7c2e911c5 0x127c2204b93814a))) (q (q (w 0x16240cc4b97812e 0x2e7605b88e69733 0x184418785b30c7d 0x162429e85d8973f) (w 0x16440cc4ba18b56 0x2e96045829e9747 0x2e9e24c816309d5 0x2ca25d4c49f0c6d)) (q (w 0x2eae1b683650656 0x12e447785ff0891 0x15042868976975b 0xbec078812492ef) (w 0x2ec605c845c975f 0x18d251ec5411479 0xb6c1b14bb385b6 0x26c44f88066976b)))) (q (q (q (w 0x163412985d893e3 0x12e425a86ba84a7 0x2ede18e829c8d77 0x176a5dcc37d0885) (w 0xeca5ddc07300e2 0x21341eb43b3854e 0x2efe0fe82d6977b 0xb4a5e0c47b09b1)) (q (w 0xe3459e4bc383f2 0x10cc33b86ff0e16 0x2f1617d8994967b 0xf5a5e3c84907ad) (w 0x15845994bc98fbe 0x289e00f8a269667 0x2a5a0d3c301034d 0x19645874a978c42))) (q (q (w 0x253e2a0894e961f 0x2b62510c2eb1441 0xa9c5ba4ad9854e 0x2f2e30d845896eb) (w 0x243a4c7c2e5131d 0x1cf450e490f88c6 0x2d9e3c48b66943b 0x2dea55ec2a91579)) (q (w 0x100435d4b7b9096 0x28ee2008a3a8d77 0x2aa4ecc40113b1 0x100452e40ab8036) (w 0x22f61fe88bc94bb 0x242a505c4031415 0x100449c490b8602 0x2eb63098bac9273))))))) (q (q (q (q (q (w 0x273255dc5511575 0x10d45a349cd85fa 0x2d1e2008b94886b 0x28020f7c2a703dd) (w 0x2aa43374a01969e 0x28b61538a2c8cdf 0x2ae250bc26b142d 0xdc435d4ab986de)) (q (w 0x2d1e1b88b468d77 0x15ea2e8c3fd0ba1 0x15ee0fe859b0b76 0x288a2ddc6c70545) (w 0x1aac0b746c78aae 0x288e159829e8d57 0x231a5cac0290195 0x66431a8593090e))) (q (q (w 0x18e25e6c617152a 0x26525e7c593092e 0x2f4605182f90306 0xd9c11e80811365) (w 0x3d416a49b386da 0x2f560fd822297a7 0x23aa5ebc5950c6d 0x2f661b6836704fe)) (q (w 0x32a5edc0590e5d 0x2f7e0b38bdd804a 0x2f8632082390c79 0x281a5f1c4930889) (w 0x2f9e2a98be586fa 0x2f7a0f3c1e7058d 0xfb42f54be9815e 0x1d450143ed8be2)))) (q (q (q (w 0x2fae18f82d09407 0x2bba5f6c32305a5 0xf3c4d04aef8132 0x9e013898a9343) (w 0x220c437865710fd 0x2fbe05580c69317 0x1eca5f8c5890a49 0x14f63d887b50a7a)) (q (w 0x2fce2a1855110f5 0x2fcc439854710e9 0x185c477453d8a7a 0x1ebc133886c8a8f) (w 0x21dc2c4887e97e7 0x15f40d6852097eb 0x2d4210fc223043e 0x8c40ee4b518cd2))) (q (q (w 0x155442c4bf7846e 0x2cfa5fcc7ab10a6 0x24c5ad4bfb8916 0x6e41c08bf097fb) (w 0x29c14a4bff8aa2 0x1ed42d585d89803 0x21fa601c7b90f66 0x18e2602c7b5140a)) (q (w 0x12643c54c078926 0xf2c0c781811072 0x20c2604c3d107a6 0x3c40914c0b93fa) (w 0x102c2038532981b 0x30461578364981f 0x20d43b58ad917dd 0x140422f814d0306))))) (q (q (w 0x120c21e88390252 0x2b843188c0b0372 0x20c45cf890d0a3e 0x159431982eb0f16) (w 0x101420483cb1092 0x202c1fd83d107a6 0x14ec41e850d0a4e 0x141a094c7a90c2e)) (w 0xbb4241878b0312 0x10241e581990c62 0x185c1e883d3080a 0x17df))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,8117405149934025383977),(3,1823994135250518020),(5,3837174995301750325253),(19,3837359656632314044433),(21,9740205143287027277828),(22,9740205152083120300036),(44,14942214005766452543494),(74,2066220001434324377605),(85,1764762774112797123438590556241924),(86,1080987070234099776),(87,152837887868951),(109,7969714101005325598856),(117,1270067325613359131),(127,77380661222661497512370336),(128,53332488216599),(148,633895727680631315946749304888),(149,66497856833787026402869393),(154,6815166954715348629109898171588624),(172,2066219999784788459537),(184,1153061708313116735),(201,1008911880453062808),(204,8523710524),(205,4501537034272000925731),(208,46733270949908),(209,572010484829167641),(211,8707732492637753811089),(212,279807093712800528567304880145),(222,481942341511651369),(228,1324114368627277863),(229,1324114368627269666),(243,36874525164759746202673178),(244,454896001111892003),(245,364800644087595141809786119943969086603280),(246,126453837250588),(247,172881056492390895521514969159671704920070),(248,3322983918296477800260832206160638402688786466),(250,103910359081019),(262,18112617917136001540838338345992060934),(271,465518653890705165458709717090),(288,7600905337913423904912),(295,67076719550524),(297,4169459613798752444461),(302,53332018692155),(308,8523404677778193956936),(310,1582186420220897410657437207363590),(323,222105241542690),(350,69824693108765),(353,5704736797),(366,5192925804920682521529201118068808),(395,193137991266184144307630505990),(396,4169450608248966471721),(400,927847638929727632),(427,554629177676250378731163729936),(449,11953868503918762827780),(450,11953940561512800755716),(454,179226167279687),(455,179227241021511),(456,179227241136199),(458,14362935495),(459,15436677319),(460,15436792007),(473,4169256927622238281753),(484,14942340130748496445506),(494,46734680629268),(499,127008090284233),(502,9445818464106941358256),(503,8560284664479895593158),(504,1941701),(507,56825859922511189674983568),(523,8265010643660253265948),(527,12396644407632368042000),(528,12396716465226405969936),(529,12396716473473078755344),(531,9445818464105129156753),(534,77077913371520915002106032),(538,35666890761363059643064389),(554,1040453574210543817),(556,67076316897340),(568,3136275291040301424665),(569,3984965149814021595204),(574,8154447273364171366557),(580,572010485097168925),(583,6107398173),(593,2150173130585465956269840052797468),(597,15034196124),(599,5054876281346741026852),(611,12913153249393756520478),(612,12913288357932669026334),(613,2555846082063747991168796903096350),(618,1144037465621479582),(619,1144037465621446814),(620,1144036915530088606),(625,3984951634066867298345),(628,6510207008),(651,468429893160771625),(663,6161744005855139651654),(670,16108011625),(675,69825498636350),(696,499958389490360388),(697,277331515939669833294700625964),(701,1085496718316232877),(703,508965588745101348),(706,1040444776573509776),(709,7971266780119782930207345771823140),(724,9445818439364708245664),(730,13503521126143666995246),(731,13503584177088541573166),(732,13503584176538450182190),(733,1153061705091506326),(744,1416257952161194309489453994390389930370252806),(753,70126220505434775140098130),(768,69825297104947),(786,8221816542505878541786731590477595162114372272134),(787,869298644414054428),(788,15053029603489520123970),(801,69826371108926),(802,46733808001044),(819,1751936541212590084),(820,14352044320389790793794),(821,1769950939722072068),(822,1787965338231554052),(823,1724197948860421944642633392504836),(824,1805979736741036036),(825,14794766178158820032578),(826,14610172612439680614406),(827,1842008533760000004),(828,15089787958356128956422),(831,3252489),(832,3350793),(833,1148550411903049915),(834,3219725),(835,3350797),(836,14351918195407746891782),(837,3252549),(838,216057927589922),(839,14794640053176776130566),(840,219906218287138),(841,1315893708236805254329856215789287278739849222),(843,3252501),(845,11141324950),(847,3252503),(849,3350807),(850,3219739),(852,684614221153402904),(853,1947304454500553425822304321011718),(854,126456790769831),(856,3318049),(857,3350817),(859,3252517),(860,12064648055249806393410),(861,38387305919409498479984711),(863,104466222637213),(865,3350823),(866,11031504262140027600902),(867,30528070422132118687916040),(868,3285291),(870,3578961118364319547423),(874,31434137529983992158363656),(875,3219773),(876,3219781),(877,3219821),(878,14499618272979467206722),(882,3350845),(885,25994340245071138465562628),(886,4095645589514247020580),(887,927844339186638992),(889,3252551),(890,66497856833785376866992273),(891,486447590608248900),(893,3285329),(894,3285319),(896,2150183033198643116711202311913476),(897,277332120402588647808542720046),(898,66498520979631221555536020),(899,69826907979838),(900,3318097),(901,15053020595190753755202),(905,8043699253277296517204),(906,120409141239978),(908,532376483693722671356650561696),(912,14610307738023104053277),(915,62266800995636303092859037),(916,2271899778577775274351287710793772),(918,16107020328),(921,18112881600841156542584293692463513606),(922,120409275465915),(923,120409476784285),(965,1053962173263609884),(993,3578961118363514118169),(1090,436899197472735261),(1091,454914145604223049),(1092,900822186230169658),(1093,109959283810405),(1094,1013423177534283933),(1095,584365431650461100515561529484),(1096,11252865191024542220294),(1097,7248248891),(1098,262470492037476332791580901380),(1099,17614319690375003757726382732043403268),(1100,900786452974854216),(1101,12349391001),(1102,77380144799411771899379857),(1103,3578961118364319547417),(1104,584378427639960483573290868876),(1105,596747853952022052270171693201),(1106,53332622442525),(1107,4169459613798752452653),(1108,1013423177534283929),(1109,67075914039325),(1110,900825483422703661),(1111,8634089657920746111004),(1112,16926769440191959816937492),(1113,2398346976349430980633),(1114,572010485164728352),(1115,12752191511),(1116,12348547095),(1117,12752191643),(1118,2292174757820739162940200003551238),(1119,436900847075991581),(1120,436900846606229533),(1121,12752191641),(1122,2576170576490284032236265043787782),(1123,2150158270771006118235229424582662),(1124,15436546198),(1125,977391630326628438),(1126,101715093749800),(1127,47834460618772),(1128,1148524020469555354),(1129,869295894897672342),(1130,927842689113833616),(1131,72543814187520866886484128),(1132,140754603065537),(1133,544992186539212836),(1134,53332018692116),(1135,6174507067),(1136,67076987781165),(1137,69825766850605),(1138,4685981937218005360672),(1139,140200081875094),(1140,106115422945430),(1141,1148531167630712976),(1142,140200283406486),(1143,572024229395619902),(1144,1153061707440644286),(1145,103366643802285),(1146,104466155413658),(1147,72845197015620544632070284),(1148,103366643671197),(1149,531476438915391558),(1150,6174507059),(1151,927844339186638989),(1152,468414498119122961),(1153,531476438915391510),(1154,139653010940059),(1155,292768064397778953),(1156,9408911454712460968123),(1157,77378853383190530279874717),(1158,544994935452770340),(1159,127008023060633),(1160,1148550411634417830),(1161,633902378027486221663353569454),(1162,1153061707843117231),(1163,1085480772847411358),(1164,1071984270166909129),(1165,702628069907439644),(1166,725115278295793720),(1167,292768064398032941),(1168,1085496718383702214),(1169,67077793423420),(1170,311984466277949301900057903110),(1171,106115490078874),(1172,486445941139144740),(1173,118209849376921),(1174,554002134774620196),(1175,3984965149814021390372),(1176,4464440851152175808532),(1177,128655344099495),(1178,71334187369106840803901597),(1179,6161744002556537618502),(1180,240189082819596848264240037894),(1181,66498041368780108373065868),(1182,2693476858882863341588),(1183,29319144602513640148639764),(1184,118210252177561),(1185,454914145604149268),(1186,454911396825079828),(1187,4169256927623245013024),(1188,3837377677627759034388),(1189,3578961115063435575316),(1190,4169450604949156732964),(1191,486445391383535689),(1192,50583374045252),(1193,2398355985748245848089),(1194,14610298737421724516418),(1195,14429913254),(1196,1143983578947199001),(1197,508960090381426720),(1198,29319587400940849985724441),(1199,4464404832802060967968),(1200,828750302635262088),(1201,50583374045204),(1202,3578961117264539418653),(1203,1947311891813782304172406491709446),(1204,12752191527),(1205,118209849270335),(1206,990895282853224588),(1207,4353927054535982620742),(1208,14462598659850004201478),(1209,436899746758762521),(1210,927847637990088862),(1211,4353895527688249614374),(1212,6161680925769783910408),(1213,35667149065323534627446819),(1214,12349259815),(1215,67626139820052),(1216,6161829570946303131689),(1217,53332018872340),(1218,31133492715770148257054724),(1219,869295894159401108),(1220,7248289851),(1221,1157494381520748640),(1222,67076719345693),(1223,6510043165),(1224,1148550411701772486),(1225,140754603065531),(1226,8117414171977224265876),(1227,680108420758126662),(1228,16040427691),(1229,10268885031),(1230,8523579452),(1231,4169450606599229481008),(1232,15772418269),(1233,16107020333),(1234,531472590490353686),(1235,67626139820100),(1236,50583239688252),(1237,65894058146394448562970797),(1238,7969961814928219381896),(1239,140201558532240),(1240,113262651236496),(1241,633887566915114844498489958537),(1242,7969822190145161576469),(1243,3837377677628765667349),(1244,7248568412),(1245,121510666272797),(1246,250093812170447533426222350340),(1247,77380661164111403284799648),(1248,14832058428),(1249,56825896815999337094086801),(1250,9371954913421210411066),(1251,15034196175),(1252,105560700461120),(1253,15905800284),(1254,62266800932576561386913933),(1255,1153061708111863998),(1256,1582186419313723367543556622385158),(1257,292183169190877664491053064261),(1258,77077913394053208803385520),(1259,31435797966661147397750805),(1260,2576128491667288936085706539925510),(1261,9445818464106203160752),(1262,628946083771160701615421718688),(1263,8523710556),(1264,572019281996062758),(1265,1058450378654703789),(1266,1058450378587480221),(1267,72846562344937564032180400),(1268,7969822190145295818900),(1269,837765198806908986),(1270,999917878962077849),(1271,68010231683502665004155056),(1272,7933027799333567053968),(1273,72846082666534654119772313),(1274,53332622417945),(1275,1085480771773636766),(1276,68009493773190824952250516),(1277,14429962424),(1278,67077457846357),(1279,8818075149170713051174),(1280,1416251145683230370221536005524320078893662214),(1281,3837287589690481082385),(1282,131949516365865),(1283,3984965149813551693844),(1284,50583239622676),(1285,2576145827663652890332513010057222),(1286,9408924951217289167008),(1287,140203706269883),(1288,7600927855912366112921),(1289,172883050456098838162288916306713312083974),(1290,71333523232275341860118673),(1291,18777171050467883509459415511735713798),(1292,77077913344507014825640081),(1293,7584178236),(1294,1697280617460084637700),(1295,123153423343712),(1296,436884899929210900),(1297,106115624018070),(1298,1080961229026328735),(1299,3763523139640452431888),(1300,4169450606598088400937),(1301,21103644591356310488466182758950109190),(1302,171519594474287088917853276868329018032134),(1303,486445941139406916),(1304,4169419070954866581540),(1305,1053962173263904832),(1306,31434137529985091871383557),(1307,6510313551),(1308,3578920574420452016145),(1309,2576128492272046993798200480104454),(1310,4353895527687310065702),(1311,218259903807559),(1312,252563344724350988826827685894),(1313,572024230469492798),(1314,11678310503),(1315,9445746397716004733009),(1316,4685765761687313907760),(1317,3837377684775725768740),(1318,572010484828979259),(1319,436895898602283033),(1320,1008892082800304153),(1321,104465953988767),(1322,572010484829003835),(1323,486445941139210300),(1324,2271892346101135253292025345753104),(1325,119688341966159519812812806),(1326,2150175607069896720337866078683142),(1327,3578961117264539361297),(1328,30788003463175),(1329,12751003671),(1330,8117414157133615898764),(1331,144295842289536806560234485344763241545734),(1332,9924825742699498405954),(1333,589329584920242826548722606116),(1334,117656267980919),(1335,572022027821768727),(1336,4685981960310971211824),(1337,141300197539990),(1338,53332421550100),(1339,38387564173825979718180896),(1340,7121289990348714008609),(1341,9445818446512137928864),(1342,9999548444),(1343,128657491853352),(1344,102262165577786),(1345,119688157624837165476757564),(1346,572022031445876783),(1347,4685765761687112507433),(1348,572022030372134943),(1349,25994783020972103023329286),(1350,2474746156930573076588095393259541),(1351,69827176611919),(1352,1947304459941199242945950717706246),(1353,572024230804463647),(1354,7181475900),(1355,572010485097603098),(1356,52232909922324),(1357,3505174138769000046612),(1358,2398355983548215926801),(1359,38387748470109038172119060),(1360,14462679751585358856222),(1361,2398346977999235440681),(1362,6510305340),(1363,2398346977999235309593),(1364,5704802324),(1365,105784551419031454325391380),(1366,3136315821237387632660),(1367,1153061708514549982),(1368,4686022498755535527998),(1369,46734747738132),(1370,17614157418716658457524364714881187846),(1371,118780098020886115820675078),(1372,1360506088001651258648640794274103314287214596),(1373,34155880957199176178196521),(1374,4464621008333893345312),(1375,1157494380983779424),(1376,508967238012543024),(1377,831929559901807477600748306448),(1378,436899747496984607),(1379,30788473266183),(1380,84023517555416579017220104),(1381,436900847009046560),(1382,31434764786839241808445465),(1383,69825498619964),(1384,6862697762657965391920),(1385,2109531549725297279084583215898645),(1386,18112780188792231516080483941178458116),(1387,5841574154027548064305274052345872),(1388,292756517445337105),(1389,2576059158259565047280618096869380),(1390,2324541972460802875412),(1391,53332622876704),(1392,486445941138989091),(1393,864785694038827049),(1394,3578961117264539418649),(1395,7010591475218560770130),(1396,277332120402588647808542720049),(1397,77380144799411771899715744),(1398,544987237797502998),(1399,3837377677625947004933),(1400,77380144799411771899748512),(1401,31434137548001139648241672),(1402,119989614136314952796913668),(1403,128657491853396),(1404,436900846606229529),(1405,71335294173751263511290020),(1406,14462814860124271362078),(1407,129758144053359),(1408,1947311891209171793384306454347780),(1409,140200686059670),(1410,17114341526),(1411,17114341542),(1412,102266125000762),(1413,7181140013),(1414,57427813606690187548745736),(1415,140203907358895),(1416,71334740861516989100040349),(1417,140200081875097),(1418,3578920567823382265876),(1419,9408924951217557668016),(1420,1153061708514517151),(1421,3837174995301750300680),(1422,1148550412104376535),(1423,31435797804511218035269637),(1424,508966138500227081),(1425,4501537032622733484067),(1426,12483108922),(1427,807172572763133262769930436646),(1428,927847637788663965),(1429,980472087565787576298069237766),(1430,102262165545018),(1431,9445881489759759892640),(1432,1085496718383702182),(1433,1085496718316462281),(1434,596743925312056704696082268300),(1435,1148550411634614487),(1436,1153061708313116865),(1437,4353900032388126613551),(1438,723422461428338222297947442793271527132944177917847453700),(1439,32040223973968166032490512),(1440,425883413369146834369548369936),(1441,144294679113628446740218321935185498767376),(1442,7969822189595405746312),(1443,21103644603739337658805854290623725574),(1444,436893148413927445),(1445,67077793292365),(1446,147019264522536842875273355035995319353348),(1447,62129655578703),(1448,2150173129678439523142843855552528),(1449,6174711875),(1450,53835762298056117725980685443004571668),(1451,123155302318108),(1452,53835843447498852730618935167643099161),(1453,59379802611732),(1454,1144016570403504189),(1455,7584194644),(1456,106115556016156),(1457,69825498415133),(1458,3837283095438648746009),(1459,386269332112014665571836854288),(1460,1008910226822627356),(1461,47834460299284),(1462,1080967821934297116),(1463,1153061707440677054),(1464,927847638459859088),(1465,2398346976349430947857),(1466,292766963879583761),(1467,127557846032585),(1468,4353940568633399615526),(1469,628911625031406149845175746576),(1470,17181958351),(1471,828757450199113876),(1472,69826572492892),(1473,508966138433806372),(1474,62129320009764),(1475,9445602263834016809136),(1476,50583642480708),(1477,510089633866978101422948991133),(1478,864785694039113777),(1479,69825766891565),(1480,11601851308324177642391557139300670295669666349062),(1481,10000039964),(1482,2693476858882863341590),(1483,46734747344921),(1484,69826572492860),(1485,122105640140007374858846224),(1486,17114267807),(1487,572024229798092847),(1488,572019281996062768),(1489,69826572156973),(1490,12752191637),(1491,53331683188765),(1492,549498533871845405),(1493,633902376736042989821099376797),(1494,572010484829044798),(1495,8117409660680814100620),(1496,14899929286),(1497,12684574812),(1498,7121298997547969544253),(1499,106115422945446),(1500,454910297112125460),(1501,508967238280421393),(1502,1144042962843959422),(1503,1058449279075852442),(1504,1144036915731415198),(1505,855787295844196525),(1506,8117409660681015500948),(1507,128657491853432),(1508,1053962173263855674),(1509,6107603004),(1510,21103543196639452411147473351751106566),(1511,55531847393340),(1512,1013430874988060825),(1513,986392784616775837),(1514,71335294173751263511289996),(1515,549494686050910253),(1516,633902378027373624524971376800),(1517,13540261456164526620678),(1518,2066220001434055917585),(1519,3578920574420452032529),(1520,572024230804963375),(1521,53332018757652),(1522,3984965149813551734804),(1523,4464598510128509558804),(1524,688323981466889292400577159185),(1525,7121289991997915218074),(1526,1148524020469555370),(1527,77379554422520670740906029),(1528,508963939276062756),(1529,1080987062314213425),(1530,16107110509),(1531,4095645584566042001416),(1532,860244),(1533,262473514905468229470814191632),(1534,81920864780373),(1535,508962288934658053),(1536,846777896022548633),(1537,76775645018571628081446952),(1538,16107044969),(1539,59380138156092),(1540,932351236543553629),(1541,113807641641057),(1542,8117414171977224265868),(1543,15571149007),(1544,1153027620231151792)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2296181,get4 s2296181 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2296181 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x231a459c2ab1165 0x283c4264c1384c2 0x102c30e86171792 0xf441e984090796) (w 0x1160228c0c982b 0x2102606c6591671 0x2b640554c0f981e 0x20d4010876b0192)) (q (w 0x2ddc22f83bd08ca 0x20c44a7843d103e 0x6e41bb8c0b1072 0x14344868b9f0a3e) (w 0x185c5708631181e 0x202c20383fb080a 0xaa441e85550afa 0xef63d488490fee))) (q (q (w 0x302c41c865716f9 0xef44268b77982a 0x16821dec57d108a 0xf2c20585f104f6) (w 0x302a607c3d3080a 0x197442688390c2e 0x21141de8c0f0cb2 0x302c41c43bd8afa)) (q (w 0x10242058b38981f 0x303e60a8c0e9673 0xabc2d481890f15 0x303c3188831093e) (w 0xf441e983cb182a 0x15f41e983cb0b42 0x303e42283bd0bca 0x243260bc37d0a49)))) (q (q (q (w 0x80c2d04c19836e 0x207c60b88309837 0x14ec48688410ac2 0x182c5be884c983b) (w 0x126c2458b4c983f 0x185c318883106fa 0x158440f8b7d109a 0x14ec405874907f6)) (q (w 0x2ddc094884c903f 0x6c40dc881f1082 0xef42f2857d183a 0x1fdc154883d108a) (w 0x4a642487a9181e 0x2f240c0831d06cd 0xb6c17682e30f16 0xef61e883d30796))) (q (q (w 0x20c22f2c5951079 0x29e4273481f8926 0x2d3625c88ef14f3 0x101c20480b508b9) (w 0x2d34604836296ef 0x2df630b88ef060e 0xb6c40fc81f1339 0x21345bb883516fa)) (q (w 0x20e415985e70cb2 0xacc1de881e8bcf 0x1f1459c884d1072 0x102c2f385ef04f6) (w 0x179e0948845080a 0x120c3e283bd1339 0x2ce4283827b109a 0x179c32e818f0bde))))) (q (q (q (q (w 0x1014204840b0566 0x2fba1dec129108a 0x1f1459c884d0bca 0x20d2283c65d04f6) (w 0x141c2f745e59762 0x1014094840b0cba 0x10245d84507908a 0x68c41845e7880e)) (q (w 0x10242058c0c903f 0x2ce440f884c9673 0x20e42f38835108a 0x1fdc1de876b0a0e) (w 0x101c204845c877b 0x179e15487a88a0f 0x2a1c0b581571799 0x202c3a483fb06aa))) (q (q (w 0x7841d2802a903f 0x19fc1c881b90a3a 0x2e7c37682370de6 0x164c2c18a3b12aa) (w 0x12d426f84e113be 0x5a438388ef0c7e 0x202c3a483fb068a 0xb4a270c6170c16)) (q (w 0x29c1588295042a 0x160c51d8ade9673 0xc3c60588310b26 0x202c3a484e106a6) (w 0x141a270c24d0c2e 0x68c5ef88350152 0xc1c59c88310ed6 0x1e2c270816b06a6)))) (q (q (q (w 0xb6c17082eb1792 0x2e3c3e287a9103e 0x9341e883d30796 0x212429d85e7107a) (w 0x102c31d86630bde 0xcfc0948845080a 0x2f22270c4db077a 0x26a2283c2e1141e)) (q (w 0x207e24985e786fa 0x10241e5840b0a0d 0x179241ac3d107a6 0x93c4184b778c1e) (w 0x13844268835182a 0xc1c1a744e1877a 0x17bc329824d106b 0x1014204840b0cae))) (q (q (w 0x27625bec129108a 0x160c41e4bcd8ad6 0x3026019896097df 0x60c05382b113e6) (w 0x10245f781ef0ed6 0x202c3a483fb00be 0x120c5be884d07ca 0x211441c8c150c6a)) (q (w 0x20c424f848b0f16 0xf4c1e586330c6a 0x7be1548c1507a2 0x182c60f86571099) (w 0x7be0f787a893e7 0x17bc08e84fd0249 0x3c416b82150432 0x101420580a5052a)))))) (q (q (q (q (q (w 0x24216bc129108a 0xa5e07886bf052e 0x2f243c580a505ae 0xba417082eb0f8a) (w 0xf4c1e581ef05b6 0x138441c83bd07a2 0x14cc42041ef9092 0x1fdc2838662877b)) (q (w 0x16543e2863504f6 0x20f4418849313fa 0xf4c20483cb0816 0x17b460a883907a2) (w 0x4a442281ef0bd2 0xb5a270c40b080a 0xbac5e4878b0562 0xf4c1e582db05c2))) (q (q (w 0xbec59c42d787a2 0xc1c186878b1792 0xb5c4ce834f093e 0x9341e883d30796) (w 0x1941408657109a 0x1ea4154805f0bda 0x21142f4865d0fee 0x20c420584050252)) (q (w 0xb5e0f7884909c2 0x202c3a486710d21 0x1382348c1c509c3 0x182434881db0362) (w 0xef42a58b1f0a1a 0x101c2058431107a 0x195c4268617049a 0x1fdc17089f30f52)))) (q (q (q (w 0x101c20485e50cba 0x4a442285e90bda 0x2124418840b080a 0x13860f782d70ed6) (w 0x20c42458bef0db9 0x2dd41f28a9312e2 0x26741aa8a870332 0x202c3a483fb09c2)) (q (w 0x27cc16b876b049a 0x185c32e87f71092 0x1ea42f48657109a 0x101420581ef0bda) (w 0xa02270c129108a 0xa06032805f067e 0x179624c82ed1339 0x1e2c4e380450009))) (q (q (w 0x19643d4884d0bca 0xa043fb835d06c2 0x17c1e983cb0f8a 0x2b92022c83907a2) (w 0x9ec3fb86630a0e 0xf4c20483cb0816 0x20e43b5824d07a2 0x17b442484e1008a)) (q (w 0x4a442281ef0bd2 0x11616b840b080a 0x1dac02282ad0f51 0x6aa022c84905ae) (w 0x40c55641298a22 0xa06158829e83df 0xb5e159818106c5 0x40e083810309cd))))) (q (q (q (q (w 0xd4c0ad80f10f15 0xab41e883d30796 0x1fdc02282671092 0xd763b58307063a) (w 0x2d6a1b0c2eb0765 0x20c4202c097093e 0x1afc3c5883d0b12 0x1141e883d30796)) (q (w 0x18ca1aec76b06ba 0x248c41e44e18b22 0x44c0024507808a 0x1a6404f4225844a) (w 0x1d2400a843d0ce2 0xc5409e409f9016 0x19d42378a6f1526 0x202c3a483fb12aa))) (q (q (w 0x20c209ec045150a 0x6a409e866d15de 0x15fc5f883e1013e 0x18c42418225035a) (w 0x20f42cf858915c2 0x182c28382e30f8a 0x172c40587490796 0x156c3b582ad01ca)) (q (w 0x1f7c30e8849008a 0xf4410080fb01fa 0xf4c1ae806500c6 0xb8458287f6813f) (w 0x187404780451246 0x27c426835d0fbe 0x1954426409f907a 0x4f6204840b0c2e)))) (q (q (q (w 0xbcc3c583610fed 0x18cc2c887c505f6 0xf4c1e582cd027a 0xb6c022876b07a2) (w 0xc0c3e2413d813e 0x18740d4c6330b22 0xb6c09e87df01f6 0x1141e88063013e)) (q (w 0x18740d48044813f 0xadc03180fb05b6 0xedc299413d87a2 0x36406e81cf0066) (w 0xaa43fb81810d36 0x19402f840b054a 0x6a60508849080e 0xedc41e8b850779))) (q (q (w 0x36406e81ad0066 0x17c20582b5052a 0x6040508045080e 0xd3c183828080bf) (w 0x17c3fb826705c2 0x3ec047813d0352 0x1141e88063056e 0x3c45e4405f813e)) (q (w 0xf4c1e883cb00be 0x27e2c4883c80c7 0x24a439080170cd9 0x202c3a483fb14ae) (w 0x21242ad858915c2 0xc8c32a40fb808a 0xf2c5e484090816 0x277a09ec3d307a2))))))) (q (q (q (q (q (q (w 0x4f4418884d093e 0x17c07d82eb0fee 0xf441e583d30f16 0x20f4022858900c6) (w 0xaa441a82d880bf 0xbc457181ff0fee 0x212403283d305ee 0x18e16d805f008a)) (q (w 0x196203840916ed 0x1f7c30e82db0a0d 0x8d40ed406380c6 0x163c250863881f7) (w 0x6a6133834e827b 0xb5446883070fee 0x66430e884d1792 0xf441e983cb0c66))) (q (q (w 0x27c022806300be 0x10143c5409f808a 0x28c052876b1062 0x8061e883d30796) (w 0x1822112c49f1061 0x143c1708437050e 0x6244aa87f70dee 0x2ffc41c80070cda)) (q (w 0x20c4249848b0936 0x1e2c090883d15c2 0x18b43178201044a 0xf441e983cb0906) (w 0x156c405874907f6 0x114032806300be 0x147a003c09f1092 0x19dc2fe862906fe)))) (q (q (q (w 0x18e5708bff0c62 0x202c3a483fb0b12 0x20c402288490ab6 0x242003c007107a) (w 0xab43b580a30162 0x1e02f8849000e 0x1ea2022c58f0c71 0xe2c2244007800e)) (q (w 0x1962c489fc80bf 0x148204fc39f0a51 0x241422b42018aa2 0xa062498886844b) (w 0x1c44642cd8bf2 0x19e003806685b3 0x1bba18ac0070641 0x1c1204321800e))) (q (q (w 0xd7600388a88483 0x245a1cfc00711fd 0x1c38243bd800e 0xf4600388d48797) (w 0x23aa1e9c00713ed 0x1c4d743fb800e 0x101e00389b0880b 0x1c9a204c0071421)) (q (w 0x1c4ba440b800e 0x141e00389aa8943 0x29ea1ebc00707ad 0x1c4e64533800e) (w 0x18a600387188b3f 0x3fa2c2c0070b09 0x1c59440ff800e 0x1a4600389128c5b))))) (q (q (q (q (w 0x27c2377c0071215 0x1c5b84705800e 0x10b6003842c8e33 0x2f62393c0071715) (w 0x1c5d54749800e 0x1e00389b28ed7 0x1ea6434894f10d5 0x26423e2c5c500cd)) (q (w 0x15842f447df8ac2 0x117c22a47f78b82 0x202e21487f688ab 0x2362418c08f0239) (w 0x139241ac6590b82 0x155441348398842 0x1e40cb483d8abe 0x65e0908125027e))) (q (q (w 0x15662ac854d104d 0xf5a420c3330545 0x154c414484581ea 0x21f22acc55910ea) (w 0x2182424c8650c2a 0x2126424860d0c1e 0x2ba2426c5c70a71 0x5fc071488d8ad6)) (q (w 0x234601780669153 0x19a454c02f1151 0xa7414f81cd0166 0x16243c948d5880a) (w 0x9f40bf88a291b3 0x23ae0bf80669147 0x2f1a269c4d30c99 0x23fe3e9859d0b36)))) (q (q (q (w 0x242e0c5817900cd 0x220a489c0f10121 0x894048491794da 0x17d412742258172) (w 0x2444828bb092eb 0xf424d5c0b9120b 0x35e06b89af82fe 0x26c60e6832f0545)) (q (w 0x26ce4d888f900cd 0x244a4e3c0f10239 0x3444d749cd8162 0x2f84381863c93e3) (w 0x27de02d803293e7 0x18d2508c49f110d 0x1fb2536c49905d6 0xcf2537c2e1139a))) (q (q (w 0x29bc12749f793ee 0x185c053880510de 0x29c5374a7b9106 0x29ee53d885894df) (w 0x2ab630b82eb049d 0x16c0a0803301b1 0x20145568882960b 0x29ec3cc885910de)) (q (w 0x2a34333869494f7 0x55c2734667813a 0xdf44eb89428d2b 0x3640e689f6955b) (w 0x1ae24fbc2a1053e 0x187c310838f07b6 0x23bc5d6895109ca 0x26943a646b98972)))))) (q (q (q (q (q (w 0x203a58fc01b003e 0xc82594c371175a 0x290259cc8631146 0xc443664a4187fe) (w 0x35e06880d696e3 0x18fa362c6c503e5 0xb8412e4b778c2e 0x27325c2c7ef16fb)) (q (w 0x118c4fb89cd814e 0xac44f880a7016a 0x213c170824e93e3 0x185c3838547138a) (w 0x2e2e0548aec93ef 0xa7c4e287e30fc2 0x27344fb8307061a 0x271653d89f10562))) (q (q (w 0x271442d89cd1709 0x126c1328bcc938b 0xd3c0cc87070c7e 0xb841868aa3133a) (w 0x217442889cd0fca 0x1ebc4f882a90c2e 0x271443888110e9e 0x15842f149c594f6)) (q (w 0x1fe42338431015a 0x1ff43fd84b90c2e 0x2b64e2880713e2 0x178e19e80a31609) (w 0xd4412d81630efd 0xaa416d82f7069e 0x27145b1877c938b 0x124c55649c585b6)))) (q (q (q (w 0x1e343c38793139b 0x3640a6835105d6 0xaa441e81df0042 0x1ec4175881e93e3) (w 0x27c43d587a50efa 0x28c4e28295035a 0xa7c183869b0382 0x1e324e2c2b1016a)) (q (w 0x27c61a88163159e 0x178a5c2c2db0529 0xac405a829f138a 0x271617582bc8bc7) (w 0x178c3c88bab90a2 0x73423180ad14f6 0xd422f1c0b50d36 0x2f360b18bad85d6))) (q (q (w 0x21c43dc879b0552 0x2d414f83070bc6 0x178e05682b114f6 0x2f66154825b06a9) (w 0x1e343c784930d71 0x27c41cd82eb1652 0xaa45bb840308ce 0xa7c1838a7b0a4e)) (q (w 0x151c3d646b98562 0xac414f83070d72 0x2bb235cc0ad0bc6 0x2c435c49f18972) (w 0x95430c87328d73 0x18e427584bb04ca 0x126445283550c6a 0x206c3ac888505d6))))) (q (q (q (q (w 0x1e6c0b182a91096 0x29ec35c87b910ce 0x21c22f1c5e3015a 0x2b42f187911756) (w 0x6b455687fe8bc7 0x1fcc2af80a3052a 0x1ae615884630ff2 0x2f840a88161062d)) (q (w 0x1fec25c8547114a 0x263c4ce82db0d72 0x1d0c3fa86170932 0x201c05687830f42) (w 0x2b653d85e30ffa 0xb4c0a8c23f039d 0x270c03341618546 0x7c227423f81e2))) (q (q (w 0x1ac35543178036 0x2c2c5338bd8889f 0x203c25c84488bc7 0x139a1b9c37106e6) (w 0x1ae63838449868a 0xd3c1a882650d55 0x2a4c03989d08e67 0x22165f084e709ca)) (q (w 0x270e16981510539 0x89a533c6190e51 0x124c35c4a7b87a6 0x29bc3cc4b29959e) (w 0x29c1e54bab85d6 0x120c3c687c717df 0x1f8435c82eb05d2 0x292a35cca550972)))) (q (q (q (w 0x7bc4424a4b8a1a 0x95449c488589ce 0x232605888c894ab 0x2b60568c0b8562) (w 0x2b3a0b9c17311d5 0x12e459448eb94de 0x2b2e25a8aca9653 0x1f8a606c40d09d5)) (q (w 0x1fc1e84c0f861a 0x2d403fc0df01ba 0x232629388c8982b 0x303e5948c0f13ed) (w 0x1e3a464c2b11191 0x150c28b4c1d96c6 0x2c406e4c1f8a1a 0x308e1588c149843))) (q (q (w 0x2e3c4118b390f91 0x27f42aa8aad0b12 0x213c0d6885f0926 0x1e3c17c8617052a) (w 0x178c3e34b398562 0x120c24384970796 0x2dc43c6882f133a 0x2ca435c82a9150e)) (q (w 0x2ce425c831706e6 0x307218bc2b1182a 0x22921b9c0fd05d6 0xc5c0b183730972) (w 0xc5e05682b1182a 0x1f821b9c2a914bd 0x1f8235cc2e1181e 0x1ae456789f7061a)))))))) (q (q (q (q (q (q (q (w 0xc5c05682b1182a 0x10c44e98950862f 0x1eb459487aa8d73 0x2b418b82b1182a) (w 0x28c60a43178146 0x1e624fbc2b113a7 0x12e442c88eb1182 0x2b418b89f710ca)) (q (w 0x124c4428ace862f 0x1fd405e84310c2e 0x1fec3fc84b90e86 0xc5e056831713ee) (w 0x29c05889af01b9 0x27143c848858562 0x1ff4428888511d7 0x292218bc0ad062e))) (q (q (w 0x99c5d0488584ce 0x29261978066935f 0x2ce620683bb1059 0x6b40ef80b11335) (w 0x29c1588303052a 0xe241ce8b389337 0x2a40a6844d09d6 0xe761bb80df01c6)) (q (w 0xba40f082350bc5 0x12ec3ea825b123e 0x1ae41bc84351336 0x212c40d87590abe) (w 0x10d6154849312a2 0xaa44cd855510f1 0x165c30d8700889b 0x18e431a8b0b0b2a)))) (q (q (q (w 0x10d422687d505d2 0x254400a884b1036 0x10d621889830926 0xdcc1a88a5506a9) (w 0x58c460898f05d6 0xe7401084350f36 0x124c4c189510126 0xac44fb88670862)) (q (w 0x1d6405687b90552 0xc5c4418871100e 0xdce1d88396815b 0x2b618b80ad10b5) (w 0x1f0218bc37d11b5 0x148a1cec7cd06fa 0x1a5c04e44358702 0x148a226c9550026))) (q (q (w 0xf9429245e3835a 0x1ae61bf89510d2f 0x272380c25b123d 0x6c40dc86710d32) (w 0x282a04ecaad1286 0x10fa34cc6171696 0x3bc09049438c5e 0x2956175899c9337)) (q (w 0x2ce6132815f06a5 0x10d2005c00b0055 0x1b4c13744358372 0x174603a80590ba2) (w 0x2dc60788bbf07ad 0x18fa04ec5570139 0x1eea462ca0b118a 0x126452a4c1d85c2))))) (q (q (q (q (w 0x1cc4209867894ab 0x104e45e85b50e06 0x10410c87150951 0x190a38ac11d0242) (w 0x13aa321c4030802 0x30960b5835300ea 0xd4c27582310ba1 0x1a5625e86948ba3)) (q (w 0x25ba613c5531559 0x24c14a496f8a7e 0x30ae126834e9853 0x29c4548b4500cd) (w 0x144431586089153 0x29c5bf4b4595c2 0x12d4224864096ff 0xf8434b44498c42))) (q (q (w 0x188425a864087c3 0x17462e8863e8d2f 0xd4c46284bd14ed 0x104427548c591ca) (w 0x224413744918922 0x239634583829123 0x2852011c0230199 0xd5a50ac32104fa)) (q (w 0xd5e1f2856b0916 0x282a53bcb0b1825 0x1c5c41c4a0b8b1e 0x1c0a41cc6791476) (w 0xaa43ae4c138ad6 0xd4c13588c4985b 0x30be2ab8aac918b 0x1eda618c69f1591)))) (q (q (q (w 0x1afc3cc4c33854e 0x30ce1558c32986b 0x17b261bc0a50f2d 0x89423583af075a) (w 0x90c45042259356 0xebe34a85d08487 0x309c2c986ed1071 0x282c2b587730aaa)) (q (w 0x112431f8c250d2a 0x185c2498acf13fa 0x1d9439c87790eba 0x99c3e1446b8ed2) (w 0x163c25a88c48ba3 0x1e9c30b89fd0c82 0x5a456385d10f46 0x15f460685ee8ba3))) (q (q (w 0x13aa34ac49313fa 0x27f42b58a3b07be 0x9541328169158e 0x124c320863f0f86) (w 0x231434a8816918b 0x5a430b863f0b46 0x17462e887c3049a 0x124c32084b5075d)) (q (w 0x1a563d187a70c2e 0x17460b48ac70ba2 0x1744462c2e9113d 0x11ae056866308d6) (w 0x160c0f1806f1071 0x1dcc2c48555184e 0xd141a184eb07be 0x185c2498acf13fa)))))) (q (q (q (q (q (w 0x1d9439c87790eba 0x174618783110ed2 0x945ef8a6303b1 0x22f62c088bc9417) (w 0x1c5c0578b950841 0xc4452d86790d3e 0x22f45058717861e 0x2d4c56584eb07be)) (q (w 0x27f41a18a8f0346 0xc3c1888307159e 0x282e249861702d2 0x18c25cac5930c61) (w 0x30e64638c0d8b06 0x124c30b8acb172a 0x30f618386be9877 0x282a61fc79905f2))) (q (q (w 0x2552505c169158e 0x164c2c1806f1862 0x2ca456584eb1876 0x185c24989fd0f62) (w 0xc4450587a30f4e 0x282e0b48ac7061e 0x30c610881e505a5 0x30ee014855f03c5)) (q (w 0x2b42358a0b0ba1 0x10045a983ae88d7 0xa521d7c641096a 0x30b43bc45d1814a) (w 0x30cc620c0ad1417 0x2e422b446b88d6 0x8e04c80229887 0x2a2a622c2f90ef9)))) (q (q (q (w 0xa143124a8b8036 0x11aa312c73d143a 0x3102235c63b067e 0x2876619833f0c76) (w 0x271416d85d10eb5 0xcfc31d80ad133a 0x1746249846b035a 0x24c18388b7018d)) (q (w 0x124c4ce82db052a 0x1f0a620c1ad02d2 0x2943cc4c4783aa 0x33462383ae9893) (w 0x231416d82950126 0x5a45638c41113e 0x11ac0d68a1d0ba2 0x11121d7c4930c2e))) (q (q (w 0x14742c18593089a 0x277c4e284490ee6 0x2b43b28769133a 0x124c235863b067e) (w 0x252c5478a8a8893 0xc3c30b8b291472 0x6c43c9444d8622 0x58434e89b3156e)) (q (w 0x1a45ef80a9015e 0x13ac45e83df0e2e 0x2a5c5478b2916a6 0xb5407289df089a) (w 0x5a456384930c2e 0x1746188830f060e 0x2adc34e8be912e1 0x1f9c22381b1089a))))) (q (q (q (q (w 0x17443ee87d9181e 0xc341528169158e 0xb6c1758311061e 0x11ac1d78449159e) (w 0x1afc3be444d8c76 0x11343cf830708d7 0xc3456782db05d6 0x9541ef8a3a889b)) (q (w 0x30945a984eb0ad6 0x19044ef863f0f86 0x2b1c249861702d2 0x231434a8169054a) (w 0x11240b48ac7089a 0x1de21d7c3af054a 0x1e42224c2a70552 0xc343f289c50d7e))) (q (q (w 0x1e42226c3af060e 0x113416d82f9057a 0xaf61d7830d0fca 0x65e07881970121) (w 0x99411289d910b9 0x1c540a68353049a 0x28540d686ed01e2 0x164c2c4856b10da)) (q (w 0x20443a7863b0afa 0x287c2d18771054e 0xf5a112c86910de 0xcfc0cb444d8b36) (w 0x120c11289de832f 0x18ca0cbcb57032e 0x2a9c5438b7506ae 0x65c3f282e1133a)))) (q (q (q (w 0x23ac4e287070c7e 0x1dc415382bd0c2e 0xcfc31d80ad075e 0xa9c38083af0f96) (w 0x18ec05683af0ee2 0x23aa0cbc2bd067e 0x5944b842258606 0x1f2c12d834e86af)) (q (w 0xaf40cb82db044a 0xebc0568771054e 0xebc3d7863b067e 0x1d8417b875e832f) (w 0xaf62c88796844b 0xebe0db858d1705 0x17a2e8c1ad1851 0xbac455405f8862))) (q (q (w 0x1a761748ba28d2b 0x1c563d882a910ed 0xc0c38bc6f51811 0x1e643e98183014e) (w 0x1df42f18b7e917b 0xdf415282a90f3a 0x22f453789c08bc7 0x2e3c2f188bd8f32)) (q (w 0xa940cb839b0d2a 0x231638a850d0c2e 0x27b434d8389126d 0x29c61048eb816a) (w 0x1e644d9c4650306 0x26cc3be4a1d9056 0x1a5450e82a90f4a 0x185c1528197118a))))))) (q (q (q (q (q (q (w 0x14fc2a187b6918b 0xa6a38ac715118a 0x1c5450548c5839e 0xe6c34a88bc8e2b) (w 0x65c45ec877171e 0x73419e49b38c2e 0x10fc2418716943b 0x60c05386030606)) (q (w 0x2e3c3be85e30f3a 0xa940cb86170d2a 0x154c1be82a90736 0xa944d982a90f62) (w 0x38c05988d08bc7 0x1c5e232835d01ba 0x28c38b81cd1135 0x65c43e882b1367))) (q (q (w 0x1eca537c5e3054a 0x29bc15487a51366 0x1c542f182a5032e 0x25f451e45e39416) (w 0x2dc07680908e2b 0x25f661985e2816f 0x1ddc3ba89af0ee5 0x143428b49af8eba)) (q (w 0x282e29e88751367 0x2a1c1a881310e65 0x12942538b708e67 0x29be01d8240947b) (w 0x3c451e8baf0242 0x940148966952f 0x2ca60528a9692cf 0x7625c1c02903c1)))) (q (q (q (w 0x29c45154ba38382 0x28f40904c0984ce 0xf744b34c0f81e2 0x147a1eec019018a) (w 0x2a5a610c36f06ea 0x2a5e3c987cd1726 0x59434c848b0c61 0x309631f835302a6)) (q (w 0x1aaa614c2f91651 0x54c595412d825a 0x4c609886aa9657 0xe9a167c2cf0239) (w 0x1045b846ab8716 0x77a620ca3d175e 0x25c4346819f034a 0x3102346cb75150e))) (q (q (w 0x1df43ce830314fa 0xd5e0a9835694fb 0x281c28f80991379 0x1c52620c37d0a9e) (w 0x218a38ac38b132e 0x1e4a4cbc85f1246 0x185c31a849f1732 0x120c1e54c47814e)) (q (w 0x311c4e2899d0f26 0x1f343d888850fce 0x25f4354869d1732 0x11944f446a98c2e) (w 0x60c05388290242 0x1e5c5b684830e2a 0x1ddc4e2899d0562 0x1aa43da88751416))))) (q (q (q (q (w 0x149c0cb89970862 0xac44b546a98c2e 0x2e643d887730352 0x25ae34a8796910b) (w 0x11841588c15014e 0x65c35488850eee 0x290a354c61712fa 0xc1c52148858686)) (q (w 0x2e843f389c3132f 0x221417082db0a4e 0x2b043b94a438c2e 0x2b041588a429583) (w 0x290e30b85ab110a 0x1c5447987171051 0x1e5c1588431014e 0x218c3bb87d10fd6))) (q (q (w 0x14f40cb8a4310ea 0xb8417482db0a4e 0x265c14f471585d6 0x185c29389af016a) (w 0x1d741338ac0932f 0x26bc1588996935f 0x265e293853d0b56 0x2d40c180a701b9)) (q (w 0x1ddc3cb82b108c2 0x1aa41758715132e 0x59459f46a9832e 0x163c18783110916) (w 0x6a44ce89470b02 0x25f45cc87b10c66 0x99c2ec47158c2e 0x1f9a4cbc5890b56)))) (q (q (q (w 0x221460149af952e 0x149c31d8589132e 0xb8417589af0c2e 0x65c34e871505b6) (w 0x2e4229ec5270a7a 0x2dd454a85930916 0x1c5630b8633133a 0x22160b0808f11e9)) (q (w 0x1faa4cbc49b1729 0x1c541708a439852 0x1f444e28797173e 0x210c40b88751416) (w 0x185c29e87b50eaa 0x1aa4293897d032e 0x2dd455a899c8a7b 0xb8452187d08d53))) (q (q (w 0x2eac5cc471585d2 0x1f9a505c8770ef2 0x1dcc3c987cd17de 0xd3c2c48483061a) (w 0x1a7430b8633133a 0x640378c089487 0x1c2c36181cb03c2 0x308457085df0916)) (q (w 0xc3c133858913be 0x2b0615888c2956b 0x2e563b98b91860e 0x2e5455aca711569) (w 0x120c5234b9584ce 0x26ba523c9df0bbe 0x12c40a68a470b12 0x65c5ca864106a6)))))) (q (q (q (q (q (w 0x2a3c31d833f0cc2 0x1a7434a8267140a 0xb6c30b897d1696 0x282c34a8a4305c2) (w 0x99c30b853d12fa 0x113e00c844e9417 0x120c3cf8bd10ef9 0x18cc4ef82e105d6)) (q (w 0x282c3ae86170e5a 0x1045d74a0b832e 0x18c45e384831487 0x31245e987d313ca) (w 0x2e643f682db05d2 0xd843cc8307061a 0x21dc5fa8c250c2e 0x185c4be88190eae))) (q (q (w 0x286c5fd4b9584ce 0x2d2c5ba8923133a 0x2e86188830f0c2e 0x26bc2ad82671569) (w 0xd841868ba105b6 0x26be30b8b4b0d3a 0x10fc06283a916b1 0x10cc54c868b144e)) (q (w 0x204c59f8b2b13b2 0x162431785cd0ea2 0x169c2d684b1148e 0xd3c0a6815302ca) (w 0x65c55e863f0c82 0x2d2c133855b151e 0x2a3c4d7861712fa 0x19844be8197172a)))) (q (q (q (w 0x14f430b863b067e 0x2f4c53e49af9416 0x1e741818307144f 0xb40654a478efa) (w 0x2a6c09c8099005b 0xd5c1a9826b0cf2 0x16b438586dd0d02 0x291c31f86410b4e)) (q (w 0xb84245879f1882 0x1ec4396892313be 0x1e9c3d1873d032e 0x25f45a5869d138a) (w 0x1a0650589af0c2e 0xb843f58a3d17a1 0x2db45c886410e66 0x1a545c787970fa2))) (q (q (w 0x25f40cb84db10ea 0x1ddc42187550c2e 0x26be39986408d3b 0x22c234ec69d0f69) (w 0x143c37b8521087a 0x265c318848b15d2 0x161c61487d09163 0x1d541868a2b0fd6)) (q (w 0x18fa505c8171086 0x126c2458a0b1826 0x2dd44ce8a870332 0x1a744e287970e2a) (w 0x185c34087b5102e 0x14f629e897d032e 0x1a060d682b10529 0x269234ec99b047d))))) (q (q (q (q (w 0x2a645a147158152 0x1c4448499b9536 0xd44262823114ee 0x25f4383863f069e) (w 0x2674245849b0c2e 0xd3c1188a129417 0x25f40cb84db1416 0xd52505c6170c7e)) (q (w 0x2ec033415f82be 0x17741ef841e9427 0x156c0f04a478bb2 0x7439e826714fb) (w 0x195c4054a998032 0x2ad617d8b709017 0x29024bbc61512ed 0x185402f4a41803e))) (q (q (w 0x28f617d8a3c80bf 0x303a3a4c6590e91 0x51c5824ae985f6 0x8fe17d823e960b) (w 0x2d1a4dec3751379 0x644b34b47803e 0x104e201841292cf 0x29da34ec2fb0d39)) (q (w 0x17e459e4a7785d2 0x20e651b8838967b 0x251a312c7a30c49 0x154c60b49478552) (w 0x15062a08a4a96e3 0x29da4b3c3fd12cd 0x10c459e425184a2 0x18963d386249497)))) (q (q (q (w 0xd441a780710261 0x29de2e5853c8263 0x1fa431181310c81 0x11e2321c6430ea6) (w 0xb3443b4b3d8866 0x1184465886f1056 0xeea166c91713ee 0x2c1419e48cb91a2)) (q (w 0x29dc3058778972b 0x184c31d82cc9743 0xb365d08a770c16 0x3124489c0b91225) (w 0x1e6431d891714ef 0x14f430582cd06c2 0xb841a743618b96 0xa9c1b087ed061a))) (q (q (w 0x14f430582cd04ce 0x14f430587b70b96 0x13e462142cd8b96 0xa40128a4086c3) (w 0xe5a520c9a50196 0x5344ca4ba188be 0x2fee5c8877897a3 0x29c38b88bd1055)) (q (w 0x185c15889c50f32 0x1de40cb8ac1065e 0x300e2c9851e917b 0x211c3ab84db0e65) (w 0x65c4be86410f6e 0x1fb431189c505c2 0x2f1a399c8bd17f6 0x1b0c39848bd894a))))))))) (q (q (q (q (q (q (q (q (w 0x21bc5d5824e8d87 0x1de448b89f708c2 0x1cce31d87330bea 0x1d7c51580690641) (w 0x1da439c8c1f152a 0x1dcc18687610eca 0x18d44d7849b0916 0x1ce40cb84db12fa)) (q (w 0x185c34a875b0ed2 0x87c05282ce9757 0xe7c28683d305b2 0x1dcc47c88f31386) (w 0xb8417487610ebe 0x1a543ad8bab05b6 0x149c30581970a96 0x182c29e875d0c2e))) (q (q (w 0x7429642cf8e66 0x2e444d7401f803e 0x136c1cfc50d003e 0x25f4547854b032e) (w 0xc1c4e14bab8c16 0x1d443c989af05f2 0x149c0cb84db1756 0x182c4be8a8f138a)) (q (w 0xe7e547839e9757 0x1d443f3830d135d 0x136c5478bab073e 0x182c4be854b032e) (w 0x23aa1cfc617138a 0x27643c748eb88c2 0x20244ec4bab8f0a 0x1c5c0d683171046)))) (q (q (q (w 0x23ac5d580a7052a 0x182c2868997003e 0x29c57448eb8962 0x23ac3c987cd17f7) (w 0xd7403385af00d2 0xcbc198863f0c82 0x65c17489c3060e 0x2e7c16d85270c16)) (q (w 0x2c44fc87da86bb 0x60c5bf81ad062e 0x1f9c3c087bb014e 0x65c1ae82e105d2) (w 0x185c305854b05d6 0x2ba43ce435d873e 0x1ec40538183171e 0x182c0cb839f8efa))) (q (q (w 0xb3c1ae89c50e66 0xb8450548eb8e66 0x1cf43d1879f061a 0x27e630582cd0f4e) (w 0x27e244cc5491131 0x1ccc16788eb06ba 0xc3417089ae859f 0x1d7c614876106bb)) (q (w 0x1ce426d860b171e 0x1dcc3ad86170ed2 0x182c0cb897d138a 0x250c4d748eb8eba) (w 0x1e1c1838b7106fa 0x6b447987171582 0x1e3c17b8431052a 0x65c26d873b0efe))))) (q (q (q (q (w 0x25f45c78617151e 0x6fc14a47178c16 0x60c17c8ae911e7 0x182c05181970e2e) (w 0x1c5c2308c148e2f 0x271430581970146 0x113c5d1829c8e2f 0x2f6454383070622)) (q (w 0x1f34174825b0e02 0xbe414a81ad15d2 0x20ec3c980a70306 0x65c26d897d0e2e) (w 0x190a38bc9c50c16 0x1fa418682e11546 0x1cec1ae87808c87 0x1a6a1aec617151e))) (q (q (w 0x2b0405880b7143a 0xcfc32180a306ba 0x25f438b860b0c76 0x23ac4e2819709b6) (w 0x1ccc42c435d8c16 0x27945e983d68c87 0x1b12399c2fb0e2f 0x57a362c25b04ca)) (q (w 0x1674588415f84ca 0x164c51548eb884a 0x27e634686089287 0xdf401485570d55) (w 0x28762538a428d57 0x28ae17d8bd3178e 0x2c4619782d915d1 0x1aac43e857b1456)))) (q (q (q (w 0x2e3c3cc8c490fa6 0x185c321853d0d2a 0x1aae31d891710ca 0x28aa1bdc37b074d) (w 0x1f4c3cc8c4913c6 0x2e8e16d82e905d6 0x1f4c3cc8c491455 0x2c466248b109457)) (q (w 0x20ac43b86ab10b1 0x27943e946ab8f6e 0x1e62515c7991456 0x21644e28a7794ee) (w 0xd5c1a846ab8d56 0x2e7c2c985830dba 0x2f2c15386170c66 0xb8418683509813))) (q (q (w 0x140c20683aa981f 0x12c42418c0f029a 0x245c2348707133a 0xa418680bd0c76) (w 0x20ac170855706fa 0xd421d5c643054e 0x19ca609c2a705c2 0x1a3c1c885b106f6)) (q (w 0x131c38e871f0de6 0xdee30b87070c7e 0x120c09080930885 0x17e4162899d01ca) (w 0x54c0b2837b0bf6 0xeac2238c13029a 0x1e645e583031812 0x1d5c40c847106fa)))))) (q (q (q (q (q (w 0xb8426d8617108e 0x1f4c41580290aae 0x21dc32182a70e02 0xb1635587ed061a) (w 0xdee32182a7181d 0xb163db82c510b1 0x18ec48b819710b1 0x295453b43ab858a)) (q (w 0xb1443783ab08e3 0xeac1bd87ec8757 0x1edc162886f02d2 0x2c3406442c58c86) (w 0xf94237888c86f7 0x1b1a1d5c199133a 0xbdc3bf45b184b6 0xc0c3ce45fb85f2))) (q (q (w 0x2bd429146ab8efa 0x22ac4718a2a8d8f 0xc1c18687ed1746 0x2c44515471d8c2e) (w 0x1aa2446c7990fa6 0x2a1c5538997152a 0x211c3ab88190c86 0x18ec48b897d0c2e)) (q (w 0x1c0444687ed05c2 0x245c4be871d138a 0x28aa38ec7b70c76 0x1edc30b8c1f0d2a) (w 0xc343f683e710fa 0x117c42c8877060e 0x11dc16348ab858a 0x16bc0e284c70d8a)))) (q (q (q (w 0x185c349852d0e0e 0xe3439182e10c22 0x1d5c42386790dfe 0xd3c55382c50736) (w 0x14343218b75150e 0xb842a1861112fa 0xe361c6897a858f 0x1c0444682c70fd9)) (q (w 0x18444be89c509b6 0x21dc1f3887d0f6e 0xb1422f844710b2 0x216443b871d1156) (w 0x18ec2388916858b 0x1fb41708974858f 0xb144378197058e 0x126c39442c590b2))) (q (q (w 0xf9e2588bb0858f 0x1e3a238c2b11281 0x27ca23bc7e305f2 0x190e54786dd1542) (w 0x1ccc02080a5175d 0x1d7c4e286938eb6 0xc343b0830711c6 0x1a4c3af46c58eda)) (q (w 0x1d8436282e905d6 0x1a4e5c8830d060e 0xb1415882cf06b9 0x1dcc42987b1059f) (w 0x65c3b6435d8d26 0x182c31d833f015a 0x1ccc3af4693858a 0x26743ad82e9094e))))) (q (q (q (q (w 0xc343b08483138a 0x1a4c1ae876d060e 0x26bc3ae435d9722 0x1ce4162860b0bc6) (w 0x1b164e286170ed2 0x1d7c0528a1d0e65 0x272c44746ff8eb6 0x1a7401d8483023a)) (q (w 0xcc41e982d900ce 0x1d7c05286ff065e 0x136c17c86c505d2 0x182c29e835d0d26) (w 0x27143ad8617058a 0xb344d78a0a8d3b 0x185c162860b0bc6 0x136c34e876105c2))) (q (q (w 0x1d9439c835d0d26 0xe7a2f1c9c50ed2 0x27142f18693059e 0x9142328b94873f) (w 0x2c434d80dd053e 0xcfc051877d0306 0x1a4c16782b10c76 0xb3e4e285e3073e)) (q (w 0x231a1cfc48b1711 0x2a1c2478593029e 0xbac3198a9506a2 0xb141548b390c2e) (w 0x20343a5882f06ba 0xb3c3d582cf10a6 0xb845fd87e08bc7 0x185c38089af0f8e)))) (q (q (q (w 0x1d2c417835d09b6 0x1db42f1878d0306 0xb3c154860b0d26 0xb3e16787ab058a) (w 0x30721aec7450db9 0x258c55545e385d2 0x1a3c4cd871f0936 0x65c26d8ad91536)) (q (w 0x182c1558617151e 0x1b1c4aa469d858a 0x1b161cf8571137a 0x1b1e5d780411569) (w 0x258c055862f15c1 0x2ba237fc5551552 0x65c0528baf14de 0x3c416d82c50c16))) (q (q (w 0xb143058197147a 0x14b41328b468e3b 0x1a7438181c515a6 0x14744aa86ed0cda) (w 0xdf424186310b06 0x12c44de86c50902 0x23d418387070c7e 0x1e24166878b08da)) (q (w 0x185c4cb873b0f0a 0xaac3c9855515de 0xb6c5df82c50c16 0x292419888f488db) (w 0x1bfc545433191ea 0xc441878345018e 0xaac56c855515de 0xfc19846c5858a))))))) (q (q (q (q (q (q (w 0x2b5428f433188da 0x1c8e1cf89bd0a46 0x182452d81a50cd9 0x78c0ed843b004a) (w 0x2bbc39183430d8a 0xaac30b89970aaa 0x2eaa362c2c50c16 0x93413285ef06c2)) (q (w 0x168c376869d15a6 0x1b14383863f0962 0x18c42c1851d0a32 0x1c8c1bb83f90906) (w 0x65c23684250662 0x265c39d87850f12 0x1e4c2aa8aef0c2e 0xcc6162860b0556))) (q (q (w 0x12c45d5845f0a05 0xc1c3ca8707173e 0x1a403c85690af6 0x10c3c584ad0a0e) (w 0x185c39d82c50c16 0x117c62140438852 0x160c3838bab0962 0x76c486834304ca)) (q (w 0xa8c4d881c10f2a 0xb142aa873b0c16 0x8840d6832f0452 0x10c01f806703f2) (w 0x116a021c3d305b6 0x13e42b0808906e6 0x276c2f68bab09fa 0x18fc25885a30dda)))) (q (q (q (w 0x160c28c86c50e0e 0x1a41fc84830c62 0x7e40fe80670f16 0x10c1138223035a) (w 0xddc1be87870852 0x3dc07c872307a6 0x15545778331011e 0x1e2429e82db032e)) (q (w 0x1e4c4cb873b0f0a 0x182c155871d0c2e 0x10e38e877d058a 0xc1c38384b10901) (w 0x277c241860b11ea 0x16743c582c50afa 0x16743c580f90b36 0x14f438e80430b36))) (q (q (w 0xa52021c2c50c16 0x29416d81bf052e 0x243445840f98086 0x3e4174877e852f) (w 0x2bec03340438086 0x474457803b0b36 0x30e207cc3d3000a 0x32c114843d004a)) (q (w 0x3e40a682d9018e 0x1f8c57684bf098a 0x2dc04880a90172 0x265c3ec8741151e) (w 0x2f43cf860b0c2e 0xeec621839881f3 0x17bc2b084f90663 0x18fc25885a313ce))))) (q (q (q (q (w 0xc428c86c50e0e 0x87401d821b0c62 0x2f4002811d0906 0x10a41bb85e305b6) (w 0x2bbc391837d0fb6 0x1d044cb879f164a 0x1f9c30b8a8f0fb2 0x182c0cb853d05c2)) (q (w 0x2b6a1b0c1ad058a 0x1b140f18511004a 0x2bbc30b8a8f0686 0xdce162860b0556) (w 0x17bc2b084ff0661 0xa5c2be84290bda 0x18fc1a984b10b46 0xc41e983730e0e))) (q (q (w 0xd840a6818702ee 0xdf43ed80f9035a 0x1e7c577872306ee 0xb6c0cb82cd017a) (w 0x1d0454785e30a7a 0x1f9c4cb87d9164a 0xb1430582ab0c2e 0xc602182e1014a)) (q (w 0x18fc56986ed0d39 0x1474362824d0e0e 0x166c3918519044e 0x22bc08b86310ad2) (w 0x14f416d81970906 0x1f643a08a8f0bc6 0x2bbc0188617132e 0x10c1708b250fce)))) (q (q (q (w 0x3e6162860b0556 0x166c2ce80f31791 0x44c4f58275044e 0x3e4002818702ee) (w 0x14f416d8197017a 0xc4162860b0bc6 0x3e602182e10f3e 0x27641d8845b0fc5)) (q (w 0x1bb4034808909f2 0x27ac4f385ef0962 0x7ec2bc87070c7e 0x166c28c82230d8a) (w 0x22bc08b86310ad2 0xb6c05e80050906 0x1f6c21480310bc6 0x2c94577872306fa))) (q (q (w 0x2a3c3ec8741132e 0x10c3f382ab0c2e 0x182c0cb853d05c2 0x166c5ea4297858a) (w 0x44c16c88eb1792 0x1c8c1bb8297022a 0x23c07980ed07a6 0xb6c0cb80f9035a)) (q (w 0x1d0454785e30a7a 0xc430b89970fb2 0x2c943f3879f15de 0xb14305804305c2) (w 0x3b617087808063 0x23d2018c0430062 0xbac0184043860e 0xe1432281aa8063)))))) (q (q (q (q (q (w 0x2a542b6856f0cde 0x74c34584591686 0x296c011893d03aa 0xc4416686171122) (w 0x3340368ac7061e 0x267424d819906aa 0x3e616280310556 0x3e408ac617151d)) (q (w 0x2a5a07cc2c50c16 0x26f44fc42978bf6 0xb14155860b0aaa 0x30414b83318622) (w 0x26f429140c1856e 0x14ac52084c6852f 0x16642b6856b0c7a 0x7540e981d7052e))) (q (q (w 0x1c7c39280c10196 0xb34448868f0d12 0x2b1c187831109b6 0x126c24586170132) (w 0x6644ce8439087a 0x65c4e2835501f2 0xc4162860b0556 0x2dd4513877c8183)) (q (w 0x2a3c06040f98bf6 0x271418380f90c2e 0xb1430581970062 0x157c00083848183) (w 0xaac061868d050e 0x2cac3458311058a 0x341c24001861e 0x449880c9050f)))) (q (q (q (w 0xaac5308b2b0d16 0x18243d8830f058a 0x18f45558431119e 0x2a542b6856b0e3e) (w 0x29845a1868f00b2 0x3e4187831109b6 0x126c24581990c2e 0x30401882ab133a)) (q (w 0x65c15b89c5060e 0x762000c2c50c16 0x19b430481a5033e 0xcc42cc83c70ada) (w 0x3e616282ab0c16 0x2794093804114fd 0x65e3be879d17a6 0x2cac1ab86db01f1))) (q (q (w 0x1d4207cc349061e 0x3e400e81e10aaa 0x2640628439032e 0x17ec16680010126) (w 0x120c0cc86170692 0xaac4ce849b0916 0xc1c060814d0062 0x2a3c16282b7138a)) (q (w 0x6162860b0c2e 0x1e8c4ce820d0331 0x2b1c5ec82610f4e 0xc416282ab06aa) (w 0x2f42060c30f0622 0x2d9c5a182f90126 0x2c2c241848b0936 0xc416282ab133a))))) (q (q (q (q (w 0x5941878311138a 0x182c08a80010182 0xbe44ca4001858a 0x15ac5a18b670126) (w 0x120c245849b0462 0x185c4ce81990c7e 0x5341a78071022a 0x41a8815302b6)) (q (w 0xc4162860b0556 0x2a54354879e8003 0xc4430581150fce 0x126c3ec8741061e) (w 0xc341628031133a 0x143cf40c18002 0x1e7a0cbc14d01f3 0x145a180990c4a))) (q (q (w 0x122c24d82310ad6 0x26740cc863f0906 0x408a80bd0c2e 0x56c0a6834f00e2) (w 0xaac060835102a6 0x601882c50c16 0xd52018c5fb08d5 0x1c6183803104ca)) (q (w 0x2492022c49b0089 0xadc0008071158e 0x30632b88f080e3 0x21e455f88f110d1) (w 0xa5c4a3819f90be 0x10f401881d503ae 0x14740e9812883af 0x1cb2094c19f04de)))) (q (q (q (w 0x79409485cb04ce 0x255416986d30cda 0x2d4c31c86190792 0x75c4d4863511fa) (w 0x67a094cbcb0bf6 0x126c02289a906fe 0x2bb40658adf0252 0x4ec04c800106aa)) (q (w 0x1c40278049026e 0xf8c3394049860e 0x18e44d48b530c32 0x21da094cbcb0c6a) (w 0x2dd4018419f8aae 0x1d5c49241d7860e 0x402482b703ae 0x766515886e83af))) (q (q (w 0x2f2c47e81ab1129 0x4ec56f81d8841b 0x126183804903ae 0x1260248add00e1) (w 0x1c630d848b1679 0x231c24d85930c71 0xd520ebcbcb152a 0x126024826f845e)) (q (w 0xc1c02482a70061 0x1a542ff8b968063 0x1b9a018c0310093 0xc3e18d892506ba) (w 0x1e6c3cb80c10f21 0x30615b82f908ee 0x1ed4188c6570c9d 0xb4c4cc87b90f5e)))))))) (q (q (q (q (q (q (w 0x2bb424982030182 0x126c18781370276 0x2c2c5e582b7060e 0x16dc1d1809e8663) (w 0x1cbc34583850392 0x2554004820d0d82 0xdbc06580c70792 0xc3c4d4804f026e)) (q (w 0x165c2ca8209040a 0x18d431c85f50bfa 0xadc5e58b0b0662 0x4131826104b6) (w 0x13e13783550062 0x18e204fc98b0c9d 0x311461a41c98b2e 0x96c0278307040b))) (q (q (w 0x126c09440318062 0x1c6c38f83710dba 0x722027c4c9134a 0xc41aa41c98936) (w 0xda018cc330092 0x46109820f0022 0x30fa01bc2f90d7d 0x1e6a024c03102b6)) (q (w 0x29945e242098d7e 0x1d34463420f8082 0x1a1c0084213901e 0x7242c882618e16) (w 0x195c3cb8bcb1616 0x29443c2878f11e2 0xd240b2815b187a 0xc1c16981e50062)))) (q (q (q (w 0x56c18380010412 0x724130426f8062 0x24941198bcb1616 0x3043c2873b0b22) (w 0xc1c000826f05f2 0x5940a9815b056e 0x306018834902d2 0x7fc00886830579)) (q (w 0x29443c2870b0d0e 0x80c0b2815b0d7e 0xb4c0e48b0b1796 0x7fe0ad80010412) (w 0x1a1c00885950f25 0x7fc17c87850e16 0x72449282290466 0x183c58f8bcb1616))) (q (q (w 0xc1c00080c1088e 0x5940a9815b056e 0x4602480310692 0x3062fd86bf0e75) (w 0x291a0ffc5fb0d7d 0x1c3c2ad8a2d0052 0x286c02286dd0efa 0x23c432b87971796)) (q (w 0x7fc52887850f1e 0x40608165056e 0x1762119c15b02d2 0x1e5c130c55b11b2) (w 0x156c1bd426f8b82 0x2bb43cb80bf0186 0x283c32784b10cae 0x21040a8877d04de))))) (q (q (q (q (w 0x8cc04781ff14a2 0xadc06089250472 0xd1c1a4816502a6 0x17ec16982d50092) (w 0x4018815b0022 0x442fd8209060e 0xc1c000803102b6 0xc616d86be8023)) (q (w 0x168c3cb82610ef9 0x133c4788a0f0cae 0x3062d1826e8093 0x1e4c4928abb0e45) (w 0xf6409b80690ab6 0x1e2c57680670f2e 0x242425881450cae 0x8c0608a0f0c9e))) (q (q (w 0x23c42081510efa 0x7e40ec80490f1e 0x1cec3bf879103fa 0xadc00080310f0a) (w 0xbac1a283430682 0xb6c16982d505d2 0x410483070022 0x4417582db060e)) (q (w 0x170404781608093 0x283c32886650183 0xd1419f8adf0962 0xb6c16a804909b6) (w 0x410483070022 0x4417582db060e 0x12630788fa8023 0x76613185910bb5)))) (q (q (q (w 0xbac04b849f0215 0x23d43c480e502b6 0x210c0ec8b41006e 0x100c1fe88f10cae) (w 0xf0402b8055009a 0x12441983c50786 0x442583ff0802 0x20dc0b484e88217)) (q (w 0x211c00883070216 0xf44b640118022 0xb640338bc7094e 0x21da085c5c50b7a) (w 0x307c43b41d98aa2 0x170443e81ff8f6e 0x136c4c5887f0c9e 0xb8400087d309c2))) (q (q (w 0x134408542098c3a 0x21fc328864f16de 0x2fd2085c4db1316 0xc0c08586330b96) (w 0x187417080010412 0x93c437410b8fda 0x1fb430e82e10216 0x42c16187988217)) (q (w 0x42e00883070fda 0xb64253803d023d 0x23c0458b970f32 0x4441420980ce) (w 0x2dca085c10b0467 0x286c02288c7142e 0x231a130c2ab1796 0xaac585825116e6)))))) (q (q (q (w 0x193c26887c484df 0x1e7a15ec6570ca2 0x1bc564430f928e 0x133c32a85a30bba) (w 0x2a42dd4331888e 0x12c42688aed00ce 0x13c407c43418ca2 0x2641c240f989ee)) (q (w 0x18bc2c480cd12a2 0x176420a806f0836 0x3e432a85a30bba 0x2c9419887e30682) (w 0xaf43f5826b061e 0x594374868b0d3e 0x2f4492831b00d2 0xc1c000810b0556))) (q (q (w 0x3e600887dd0e82 0x2b42187c30f0fd5 0x168c1878343164a 0x133c32b86550fd6) (w 0x4ec57687e311e2 0x44183812f026e 0x65c1aa41378216 0x193c2de88b3115e)) (w 0x65e15580bd0cae 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,69824693149721),(2,8117405149934025383977),(3,77378373745326614822183049),(5,43866633409781295969191187450475708425),(8,842219863925055513),(15,531481937547378695),(17,3136198716651892580357),(19,3837359656632314044433),(21,9740205143287027277828),(22,5354734415656135444941298471141380),(24,104466155282493),(27,12752216221),(33,102815948292159),(34,62128111853628),(36,544987237797503046),(39,1405107578398834231579402345607596120343822358),(44,14942214005766452543494),(47,463922444504834121),(49,18777536198221188028060186011544920070),(50,549501283724959829),(51,11678236816),(56,51683154108442),(63,972878684850667668),(74,2066220001434324377605),(78,2048751176628414411495002649853958),(79,77077802506364902121013344),(85,1764762774112797123438590556241924),(86,1144037463540572278),(87,152837887868951),(91,10671595668),(96,77077913407540915055583387),(107,119307817427097),(109,7969714101005325598856),(117,1270067325613359131),(118,837755296960454684),(124,5172571547640926406529371336851481),(125,31434395851961616512131108),(127,9445881489759491432608),(128,53332488216599),(129,436900844995321877),(133,540478688891232281),(138,8523792463),(148,1805994033815339068),(149,66497856833787026402869393),(150,1947304454500553416812905975906310),(152,130684215062279215876428040008729442320390),(154,6815166954715348629109898171588624),(155,631417425249136524234542276633),(158,62127574843421),(168,15436439719),(172,2066219999784788459537),(175,2398346976348961218577),(176,1035932380517851286),(184,1153061708313116735),(185,95668317429913),(201,1008911880453062808),(203,347128061816742887579382633573747083575321),(204,8523710524),(205,4501537034272000925731),(207,65977744695337),(208,46733270949908),(209,572010484829167641),(211,8707732492637753811089),(212,4169256928723025199145),(222,481942341511651369),(228,46734412054573),(229,1324114368627269666),(235,2048733843351985950409672221655046),(236,65978281828393),(243,36874525164759746202673178),(244,454896001111892003),(245,364800644087595141809786119943969086603280),(246,126453837250588),(247,382851052397142045),(248,3322983918296477800260832206160638402688786466),(250,103910359081019),(255,8053907501),(256,4169450604950028886052),(258,855786741590982684),(260,4564049768831835855774021633851417),(262,9683541209069995490210052472903686231814809108484),(263,66498484090654371418996893),(265,4340698125673790103975380327317520),(271,465518653890705165458709717090),(274,851263896349409304),(281,1143980281754558489),(287,56523702313132271911280788),(288,846779545088639120),(289,4848080273700389191806966281101452),(295,67076719550524),(296,1825610005946804693134737693458438),(297,4169459613798752444461),(302,53332018692155),(304,164715442659372633159172952242334944403462),(308,8523404677778193956936),(310,1582186420220897410657437207363590),(311,1349317599124708823370297502173653316302741510),(320,454916894383292489),(323,11953940561512800755721),(331,2109620689871418346621656369250308),(350,1148550411231674512),(353,5704736797),(354,8523808833),(355,18611402986109135158220261513216147500),(358,69826572361793),(359,8523358232),(363,7121298999746992775321),(364,123706736386205),(366,5192925804920682521529201118068808),(392,1148550412104376510),(394,106115691405456),(395,4464575992130372706340),(396,4169450608248966471721),(400,102815948316816),(427,118477608307068424572575750),(445,470448649066006016399459385352),(449,11953868503918762827780),(454,6612357716075587688611270137028643),(455,179227241021511),(456,179227241136199),(458,14362935495),(459,15436677319),(460,15436792007),(462,900814489178906668),(463,6107603012),(469,314470623997072403198013571121),(471,508963389520060457),(473,4169256927622238281753),(478,132504104607902),(484,14942340130748496445506),(485,8117409660680814141588),(488,101165875511440),(489,132503030833310),(491,15705260236),(494,15952460154805162981830930552244609033),(496,468429892825489444),(499,14430027871),(502,9445818464106941358256),(503,8560284664479895593158),(504,1941701),(507,56825859922511189674983568),(509,140200686117008),(514,17114325136),(515,12953575568),(516,869297544030847129),(517,7121285482900595490973),(521,18445188629502782599727253331441336326),(523,8265010643660253265948),(527,12396644407632368042000),(528,12396716465226405969936),(529,12396716473473078755344),(531,9445818464105129156753),(534,9408924972109151084720),(538,3837377684775725506565),(548,83567246254121),(550,1085497816955584685),(551,237708063293524588113074257929),(554,1040455223880638665),(568,14429962393),(569,3984965149814021595204),(574,8154447273364171366557),(580,572010485097168925),(583,6107398173),(584,508960089911697440),(592,106114751766686),(593,2150173130585465956269840052797468),(597,15034196124),(599,5054876281346741026852),(612,12913288357932669026334),(613,2555846082063747991168796903096350),(617,1153061708313092311),(618,1144037465621479582),(619,1144037465621446814),(620,1144036915530088606),(624,67077793087533),(625,3984951634066867298345),(628,6510207008),(643,8043699254927570722989),(651,468429893160771625),(663,6161744005855139651654),(665,1153054008711544992),(670,1080933737476825153),(672,463926292661215268),(675,69825498636350),(684,131954818097257),(696,499958389490360388),(697,277331515939669833294700625964),(703,508965588745101348),(706,127006546272400),(709,7971266780119782930207345771823140),(719,7121222423158889545869),(724,9445818439364708245664),(728,30528070462668913380761608),(730,13503521126143666995246),(731,13503584177088541573166),(732,13503584176538450182190),(744,103366441345045),(753,102266124640317),(754,69825498292253),(755,454914145604149308),(765,103916398542876),(768,69825297104947),(787,869298644414054428),(788,64986884103286065670234272),(790,106114550341789),(801,1416263397510136817634925828621258615163469854),(819,11145265870189095924793875049245246209569622900740),(820,14352044320389790793794),(821,1769950939722072068),(822,1787965338231554052),(824,1805979736741036036),(825,14794766178158820032578),(826,14610172612439680614406),(827,1842008533760000004),(828,15089787958356128956422),(831,3252489),(832,103364361879589),(834,3219725),(835,3350797),(836,14351918195407746891782),(837,3252549),(840,77380661380308376332140718),(841,123153825669144),(843,572022030372397118),(844,2576145827663652930864909656391686),(845,11141324950),(849,3350807),(850,3219739),(853,103906801942556),(854,126456790769831),(856,3318049),(857,3350817),(859,3252517),(860,3837377678728411848740),(861,38387305919409498479984711),(863,104466222637213),(865,3006759),(867,8117549279966917795988),(868,3285291),(870,3578961118364319547423),(874,31434137529983992158363656),(875,3219773),(876,3219781),(878,14499618272979467206722),(882,3350845),(885,25994340245071138465562628),(886,4095645589514247020580),(887,9445602261634053841053),(889,3252551),(890,66497856833785376866992273),(891,486447590608248900),(893,3285329),(894,3285319),(895,11053732438379867433504805791376406061014254223364),(896,292768064398008361),(897,277332120402588647808542720046),(898,968380035106193552),(899,69826907979838),(900,3318097),(901,15053020595190753755202),(905,8043699253277296517204),(906,680108420758151238),(907,7527127369369341239453),(908,106115221536912),(912,14610307738023104053277),(913,17282012679047258702670822722930524164),(915,58337681401428164509810845),(916,2271899778577775274351287710793772),(918,16107020328),(922,120409275465915),(923,120409476784285),(932,9408924951217557668000),(949,77380661164111953577509021),(965,1053962173263609884),(980,8486511139602995781705),(993,3578961118363514118169),(994,1148550412170936464),(1007,1148550411634417862),(1019,77380661380311127124738249),(1029,9408924974859943682249),(1039,454916894383218748),(1048,6936696433976968118412),(1050,140203907670209),(1052,1416249784221313715604778705854924835998793734),(1054,109959283810345),(1058,1053954475541373083),(1060,15436791927),(1062,1148547113099509926),(1090,1035932380517851309),(1091,454914145604223049),(1092,900822186230169658),(1093,109959283810405),(1095,584365431650461100515561529484),(1096,2271823009066154195719340926566406),(1097,7248248891),(1098,262470492037476332791580901380),(1099,17614319690375003757726382732043403268),(1100,109959283810407),(1101,12349391001),(1102,77380144799411771899379857),(1103,3578961118364319547417),(1104,584378427639960483573290868876),(1105,8892235962171398496401),(1106,53332622442525),(1107,4169459613798752452653),(1108,65289410679065606159016072),(1110,900825483422703661),(1111,8634089657920746111004),(1113,4464404832802060869657),(1114,572010485164728352),(1115,12752191511),(1116,12348547095),(1117,12752191643),(1118,8634089657921954881656),(1119,436900847075991581),(1120,436900846606229533),(1121,12752191641),(1122,1035932380249309334),(1123,2150158270771006118235229424582662),(1124,1253479),(1125,534852968530387177594783252633),(1126,101715093749800),(1127,47834460618772),(1128,905319193217540233),(1129,869295894897672342),(1130,1148544910921769104),(1131,72543814187520866886484128),(1132,85769491161116),(1133,544992186539212836),(1134,53332018692116),(1135,6174507067),(1136,67076987781165),(1137,69825766850605),(1138,14647093138680357363716),(1139,140200081875094),(1140,106115422945430),(1141,72846082657519208192385181),(1142,140200283406486),(1143,572024229395619902),(1144,1153061707440644286),(1145,103366442451092),(1146,104466155413658),(1147,72845197015620544632070284),(1148,103366643671197),(1149,531476438915391558),(1151,1085497816954896428),(1152,468414498119122961),(1153,531476438915391510),(1154,9371954913971771981972),(1155,292768064397778953),(1157,106114550341785),(1158,544994935452770340),(1159,127008023060633),(1160,1148550411634417830),(1161,118210050629780),(1162,1153061707843117231),(1164,1071984270166909129),(1165,702628069907439644),(1166,725115278295793720),(1167,292768064398032941),(1168,1085496718383702214),(1169,67077793423420),(1170,311984466277949301900057903110),(1171,106115490078874),(1172,486445941139144740),(1173,118209849376921),(1174,554002134774620196),(1175,3984965149814021390372),(1176,4464440851152175808532),(1177,128655344099495),(1178,71334187369106840803901597),(1179,6161744002556537618502),(1180,240189082819596848264240037894),(1181,66498041368780108373065868),(1182,2693476858882863341588),(1183,29319144602513640148639764),(1184,118210252177561),(1185,172881555277464817996884257378441713811462),(1186,454911396825079828),(1187,4464621008333759127584),(1188,3837377677627759034388),(1189,3578961115063435575316),(1190,4169450604949156732964),(1191,486445391383535689),(1192,50583374045252),(1193,2398355985748245848089),(1194,14610298737421724516418),(1195,14429913254),(1196,1143983578947199001),(1197,508960090381426720),(1198,29319587400940849985724441),(1199,4464404832802060967968),(1200,828750302635262088),(1201,50583374045204),(1202,3578961117264539418653),(1203,237708971094752496350132379657),(1204,12752191527),(1205,8855139784000180756545),(1206,990895282853224588),(1207,4464643551073793777734),(1208,14462598659850004201478),(1209,436899746758762521),(1211,463926292795432998),(1212,6161680925769783910408),(1214,572022029566877753),(1215,67626139820052),(1216,6161829570946303131689),(1217,53332018872340),(1218,31133492715770148257054724),(1219,869295894159401108),(1220,7248289851),(1221,1157494381520748640),(1222,67076719345693),(1223,6510043165),(1224,1148550411701772486),(1225,140754603065531),(1226,8117414171977224265876),(1227,67076987985997),(1228,16040427691),(1229,144295509881125812312970973252717312638992),(1230,8523579452),(1231,4169450606599229481008),(1232,15772418269),(1233,16107020333),(1234,531472590490353686),(1235,67626139820100),(1236,50583239688252),(1237,1144037465084444820),(1238,7969961814928219381896),(1240,127006143799446),(1241,468430992873725993),(1242,7969822190145161576469),(1243,3837377677628765667349),(1244,7248568412),(1245,121510666272797),(1246,30529029805962833669701636),(1247,77380661164111403284799648),(1248,14832058428),(1249,1035932380517851320),(1251,6936818032816577216652),(1252,105560700461120),(1254,3837377684225969954852),(1255,1153061708111863998),(1256,1582186419313723367543556622385158),(1257,118761685713049),(1258,77077913394053208803385520),(1259,31435797966661147397750805),(1260,2576128491667288936085706539925510),(1261,9445818464106203160752),(1262,628946083771160701615421718688),(1263,8523710556),(1264,572019281996062758),(1265,1058450378654703789),(1266,1058450378587480221),(1268,7969822190145295818900),(1269,837765198806908986),(1270,999917878962077849),(1271,68010231683502665004155056),(1272,4686017983609291055126),(1273,21103969179244888091607775611196112962),(1274,53332622417945),(1275,14497276057),(1277,14429962424),(1278,67077457846357),(1279,8818075149170713051174),(1280,1416251145683230370221536005524320078893662214),(1281,3837287589690481082385),(1282,131949516365865),(1283,3984965149813551693844),(1284,50583239622676),(1286,9408924951217289167008),(1287,140203706269883),(1288,454910297112125469),(1289,118209178165392),(1290,8892393595856011690141),(1291,18777171050467883509459415511735713798),(1292,77077913344507014825640081),(1293,7584178236),(1295,123153423343712),(1296,436884899929210900),(1297,106115624018070),(1298,1080961229026328735),(1300,4169450606598088400937),(1303,486445941139406916),(1304,4169419070954866581540),(1305,1053962173263904832),(1306,31434137529985091871383557),(1307,6510313551),(1308,3578920574420452016145),(1309,2576128492272046993798200480104454),(1311,218259903807559),(1313,8117490733171761979540),(1314,11678310503),(1317,10323015092612445390802234088533407480576980598788),(1318,572010484828979259),(1319,436895898602283033),(1320,1008892082800304153),(1321,104465953988767),(1323,486445941139210300),(1324,2271892346101135253292025345753104),(1326,2150175607069896720337866078683142),(1327,3578961117264539361297),(1328,30788003463175),(1329,12751003671),(1331,2495013712764873726007328750714924),(1332,9924825742699498405954),(1333,589329584920242826548722606116),(1334,67076719386653),(1336,4685981960310971211824),(1337,141300197539990),(1338,53332421550100),(1340,477901681466873179674428276799),(1341,72846488341756047393013900),(1342,36574175259731161057116168),(1343,128657491853352),(1344,102262165577786),(1345,119688157624837165476757564),(1346,572022031445876783),(1348,572022030372134943),(1349,3173191286739758669840),(1350,2474746156930573076588095393259541),(1352,1947304459941199242945950717706246),(1353,572024230804463647),(1354,7181475900),(1356,544997681681334279),(1357,3505174138769000046612),(1358,2398355983548215926801),(1359,38387748470109038172119060),(1361,2398346977999235440681),(1362,6510305340),(1363,2398346977999235309593),(1364,5704802324),(1366,3837377681477190885412),(1367,1153061708514549982),(1368,4686022498755535527998),(1369,46734747738132),(1370,981896881503576221),(1371,118780098020886115820675078),(1372,1360506088001651258648640794274103314287214596),(1374,4464621008333893345312),(1375,1157494380983779424),(1376,1556633),(1377,831929559901807477600748306448),(1378,436899747496984607),(1379,30788473266183),(1381,572010485097603104),(1382,31434764786839241808445465),(1383,69825498619964),(1384,6862697762657965391920),(1387,5841574154027548064305274052345872),(1391,53332622876704),(1392,486445941138989091),(1393,864785694038827049),(1394,3578961117264539418649),(1395,7010591475218560770130),(1397,77380144799411771899715744),(1398,544987237797502998),(1399,3837377677625947004933),(1400,77380144799411771899748512),(1401,31434137548001139648241672),(1403,128657491853396),(1404,436900846606229529),(1406,14462814860124271362078),(1407,129758144053359),(1408,1947311891209171793384306454347780),(1409,140200686059670),(1410,7379557918178389729428),(1411,17114341542),(1412,102266125000762),(1413,7181140013),(1415,140203907358895),(1417,140200081875097),(1418,3578920567823382265876),(1419,9408924951217557668016),(1420,1153061708514517151),(1421,3837174995301750300680),(1422,1148550412104376535),(1423,117655663714311),(1424,508966138500227081),(1425,4501537032622733484067),(1426,12483108922),(1427,807172572763133262769930436646),(1428,1013413282802147485),(1430,102262165545018),(1431,9445881489759759892640),(1432,1085496718383702182),(1433,1085496718316462281),(1434,596743925312056704696082268300),(1435,1148550411634614487),(1437,4353900032388126613551),(1439,32040223973968166032490512),(1441,144294679113628446740218321935185498767376),(1442,292185285069271356831969910819),(1444,436893148413927445),(1445,67077793292365),(1446,3914970574576625223016298763223127),(1447,62129655578703),(1448,2150173129678439523142843855552528),(1449,6174711875),(1450,53835762298056117725980685443004571668),(1451,123155302318108),(1452,53835843447498852730618935167643099161),(1453,59379802611732),(1454,1144016570403504189),(1455,7584194644),(1456,106115556016156),(1457,69825498415133),(1458,3837283095438648746009),(1460,1008910226822627356),(1461,47834460299284),(1462,1080967821934297116),(1463,1153061707440677054),(1464,4464598510128509558820),(1466,292766963879583761),(1467,69826908110910),(1468,4353940568633399615526),(1469,628911625031406149845175746576),(1470,53332018733115),(1471,828757450199113881),(1472,69826572492892),(1473,31434764786843090300485657),(1474,101166076821565),(1475,9445602263834016809136),(1477,680110070495371349),(1478,864785694039113777),(1479,69825766891565),(1481,10000039964),(1484,69826572492860),(1485,122105640140007374858846224),(1486,17114267807),(1488,1035951623917723847),(1490,12752191637),(1491,53331683188765),(1492,549498533871845405),(1494,292768064397901853),(1496,14899929286),(1497,12684574812),(1498,7121298997547969544253),(1499,106115422945446),(1500,454910297112125460),(1501,508967238280421393),(1502,1144042962843959422),(1503,1058449279075852442),(1504,1144036915731415198),(1505,855787295844196525),(1506,8117409660681015500948),(1507,128657491853432),(1508,1053962173263855674),(1509,6107603004),(1510,436884902144049181),(1511,55531847393340),(1513,986392784616775837),(1515,549494686050910253),(1517,13540261456164526620678),(1518,2066220001434055917585),(1519,3578920574420452032529),(1520,572024230804963375),(1521,53332018757652),(1522,3984965149813551734804),(1523,4464598510128509558804),(1524,688323981466889292400577159185),(1525,7121289991997915218074),(1526,1148524020469555370),(1527,990894733969825945),(1528,508963939276062756),(1529,1080987062314213425),(1530,16107110509),(1531,4095645584566042001416),(1532,860244),(1534,81920864780373),(1535,508962288934658053),(1536,846777896022548633),(1537,468429893161033796),(1538,16107044969),(1539,59380138156092),(1541,1884313),(1542,67077390770268),(1544,1153027620231151792),(1546,972895729361297556),(1547,3984965149813551734820),(1548,4464598511229094699049),(1549,130307833036845),(1551,56631627194409),(1552,59380608049219),(1553,118761685459092),(1555,4464566979983315640356),(1557,797172872333721656),(1558,684613668176338968),(1559,3726656680789190975524),(1560,470474041341535090751305973772),(1561,4362543129),(1563,131951395471388),(1565,36572699520205264292970521),(1569,14899937495),(1572,10000203804)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2296181 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c3c20f8b830f3d 0x286c02285dd0dba 0x1f741558b2d1796 0x136c0cb87eb0fb2) (w 0x22842ce8bc8832f 0x2dbc01d827d0b7a 0xc3e32b82bd0c9e 0x1e041878ad10fd5)) (q (w 0xb6c1758b250bc6 0x8e411a822f032e 0x4dc07c804b0452 0x3e6183810b0022) (w 0x2494054806f0195 0x14ac0e082350546 0x1fa43f3860d0a1a 0x195433285a30b82))) (q (q (w 0x2be4258813b0ca2 0x5a42498b2509d6 0x1d043ee80f90fca 0x441838001067e) (w 0x942037c10b0556 0x172c00288910f46 0x75c3c940f980d2 0x1a407c81870f0a)) (q (w 0x23ec41940f99796 0x29fa0cbc3ff026f 0x9bc1bb879d11d6 0x12405f8371119e) (w 0x1df45e587ad15da 0x3e41aa814d000a 0x18d4241849b032e 0x16f44248b1f0586)))) (q (q (q (w 0x193c5b784b10b82 0x195c15e88f10ca2 0x187417082ab017a 0x9940eb8abe81f3) (w 0x8e626d88170f6a 0x19ec54583a50059 0x1a241b8800306de 0x9844a385d30baa)) (q (w 0xaac000823904d6 0x251c3d34003888e 0x18cc56380031086 0x187417082ab11e2) (w 0x251c3d6400381f2 0x21d2016c60f10c6 0x205c3da826503ae 0x160459f42399086))) (q (q (w 0x126c11c826b1246 0x2c7c5e586350c66 0x18741708003005a 0xb84155835501f2) (w 0x120c00287b48007 0x11459f402d8c6a 0xb44918bcb1436 0x3e430e82e1017a)) (q (w 0xe0018165029a 0x1ebc13281d710d1 0xb63a78811106e 0xd540a680050f5d) (w 0x18d42418493005a 0x187417082ab017a 0x1bc184830b0006 0xe0858011060e))))) (q (q (q (q (w 0x1ee413281d710f1 0xb8440d884b0eb2 0x143dc402d8fde 0x120c0168355029a) (w 0x1fbc30e82e10c6a 0xc2c00082ab017a 0x42c00187ef0612 0x2272001c0110002)) (q (w 0x1f4a008c2d9094e 0x93412d85ef0b3a 0x1be1e985ee805b 0x3e63ce88e10f61) (w 0x65a085c8330425 0x6dc0ed42138802 0x10cc22042398aa2 0x30c05f837a84d7))) (q (q (w 0xc3e20e84ea84df 0x9460e48bcb04a1 0xc6e0228bcb142d 0x16f41eb84a715e1) (w 0x54c18d43318c9a 0x141218dc351069e 0xcc21a0caeb08d2 0xcc616c889d094a)) (q (w 0x1f4a1a1c3330d7d 0x96c2f78bc70b36 0x227a016c24d005a 0x1a140f543458006) (w 0x165412d8357118e 0xc1a641eb82a6 0x944448434784b6 0xd441a7815302ca)))) (q (q (q (w 0xccc01b43498006 0x18d41638632806f 0x2f2c2fe850d0a26 0xaf620282bc858f) (w 0x1d1c414825904c1 0x54c1a7882b103a 0xaf212cc00306a2 0xc6a130c4691432)) (q (w 0xc1a8431b8006 0x11745d0845686bb 0x56e0ad835c86c3 0x19c20285c90c9d) (w 0xe1604b8b6a86e7 0x22721d1c5890c71 0x4616c8011117a 0x227424188df115d))) (q (q (w 0x284c0ad835d029a 0x2c742e284cf155e 0xd8432b88f10666 0x21ba0adc4cf166e) (w 0x56c16cc003113e 0xd3c59d81d686c3 0x14fc1ae815302ca 0xec6001860d0a1a)) (q (w 0x1c341c884230749 0x5944aa86690de6 0x26a424d8351152a 0xc1be85531796) (w 0x9a43ef43c7868a 0xec443583c7104a 0x204441b874f10d2 0x172c0ad8361068a)))))) (q (q (q (q (q (w 0x6a43db415b888e 0x56c134c87f0006 0x204c41d831a86c3 0xec21fcc8750ea2) (w 0x143400f88171086 0x285a20ac60d0a7e 0x16240228b4f1842 0x7c1a78bcb082a)) (q (w 0x143429f835d02a6 0xc6a00fc0030c1a 0x21ec41f8753102a 0x210c1e38828882b) (w 0xdf412c441b902e 0x16242fe8c210a3e 0x11542ac841b1246 0xd841fc801f082a))) (q (q (w 0x9660ad8447099e 0x204441b874f0635 0x56c12c834510da 0x7840e380aa82b7) (w 0x150c46783811636 0x240c001834d0186 0x211c32b87b7005a 0xaf421780691032)) (q (w 0x21f425884cd1092 0x30e0ad886510ee 0x7043db85430a55 0x192c5e382090546) (w 0x133406185a30b7a 0x16c02e88650862 0x14340ad8849057a 0x1e62061c87710fa)))) (q (q (q (w 0x30c5578011070a 0xaf402e88650cae 0xa24093401182b6 0x82401e84a7053e) (w 0x404f85bd178e 0x219421884db0b96 0x61c049805b00ba 0xf615e80970f32)) (q (w 0xb41a680bf1205 0x133401e864b0f6e 0x219432b80030962 0x56c42482bd085e) (w 0x25c3cc83310022 0xaf402e86570022 0x7ac07281e68023 0x1e646248347023e))) (q (q (w 0x120c245849f0936 0x1ec3db86370fa6 0x17c42be808507a6 0x211c3ab80030bd2) (w 0x16c03488771032 0x1fb430e82bd085e 0x442e0864f0666 0xa44bc403d8cae)) (q (w 0xe54415802d0a72 0xf429d85610f6e 0x442e0864d099a 0x195c0ad82bd085e) (w 0x14aa008c26905b2 0x12c42d1844b14c6 0x1f8a016c6510c9e 0x1fdc199857d1126))))) (q (q (q (q (w 0xf1c21783111046 0x172c32b82bd0b82 0xec4430834510ba 0x203c00888330e9a) (w 0xc6c431403d82b6 0x20cc407885f007a 0x1ec201ec15b0e9a 0x944163802d0a96)) (q (w 0x1944258804906e2 0xd740a985cb0862 0xd3c0ad8b1f0426 0xc008803d0c1e) (w 0x10bc15e402d8cae 0xd2459d853b0be2 0xb1c1a080050c96 0x2aa44b182510906))) (q (q (w 0x54c0a685cb017a 0x56c58f821306ba 0x44307834f049a 0x27e19986570006) (w 0xd0438f84830251 0x30e5e584b10992 0x2bb405f809f0059 0x54c10986570186)) (q (w 0x40ad8345029a 0xf4307835d017a 0x1f7c130402d8022 0x258c241802d10e6) (w 0x2bb402480bf0712 0x405e86570186 0xd740a9814d068a 0x4401e860f0426)))) (q (q (q (w 0xb61a2886902b6 0x25141d88a3f12a9 0x12405f83711566 0x2f2c54a80c315da) (w 0x5340a98213163e 0x10c400080bd06ba 0x56c32b860f068a 0x27e0168011007a)) (q (w 0x75c1a782550f5d 0x1d3c1ae815302ca 0xb404f8811106e 0x122016c3450006) (w 0x1bcc38d838f0992 0x251455489550dba 0x2bb204fc4311566 0x2a5404f80bf009e))) (q (q (w 0xd740a982131796 0x183c1a28001003e 0x56c01e802d07f2 0x75a008cc330022) (w 0xd3c5ba815304aa 0x212c3ac800306a2 0x1ee400080111036 0x2564008800110f2)) (q (w 0x1e62008c0010022 0x1fb417582db0686 0xc200fc01105c2 0x482016c0110666) (w 0x4d2018c12500f2 0x61c002403d86fa 0x171419d88af13d6 0x133c58e88f1155e))))))) (q (q (q (q (q (q (w 0x1f9a027c65701fa 0x2a743ee80c70dfe 0xc1a982550046 0x27fa04fc01105c2) (w 0xe3c35c864d130a 0x7540e980290962 0x32c57689a50982 0x19ac05586f912e2)) (q (w 0x1fa2061c60f0046 0x10a440585ef13fe 0x15f431781a51112 0x30c5708511168a) (w 0x1f8c218860f0fce 0x9543f58657009e 0x9343cf8abd153a 0x1d0400180bd06a6))) (q (q (w 0xb8459287dd0fb2 0x30e00f8011005a 0x2c6c21f88970fcd 0x26406285ff0c36) (w 0x1f643a08b5b0c62 0x2fc57641258fba 0x2abc3f184b112c6 0x2a043f58657009e)) (q (w 0x120c4578569024a 0x30c0a6834b000a 0x2c943cf80fd017a 0x44170802d003e) (w 0x27c54d8a8a809f 0x5a454e87dd1296 0xc3e1825515f2 0x2a2a04fc01105c2)))) (q (q (q (w 0x160c36e40bf8202 0x19b43448ae1096e 0x1c44387870d06fe 0xa44db8135087e) (w 0x5a455e8af903aa 0x30e12a84930006 0x10c44a8870d0079 0x32c08080bf0d12)) (q (w 0x95404f87e70186 0x124c3e18abd0046 0x13c54e87e502d2 0x1f643ee8b250f3e) (w 0x7c00182e10e82 0x2212016c011005a 0xccc32b864f0b82 0x163c5ac8444807b))) (q (q (w 0x1b642ef862f0b12 0x99c008835707ba 0x122c5a8404f82a6 0x2d6c18c85df0936) (w 0x24c402787930b12 0x1e2439d878506f6 0x156c133826f153a 0x1df40018797157a)) (q (w 0x7c00882eb0666 0x25c411b85d8809f 0x2c6c3c98ab70b12 0x54c02780c503c2) (w 0x1e5c55e855b04ce 0x1cec3c284db007a 0x1dfc3be8a9d0f12 0x4417582db05d2))))) (q (q (q (q (w 0x283a01ec003003e 0x2be43cb84b10182 0xf45288791157a 0x1dfc19988f50efa) (w 0xb6c00182eb05d2 0x7e016801f0022 0x7c01ec2eb01d9 0x19a00fc011005a)) (q (w 0x812016c8a10076 0xb843f6404f8666 0xa9c15582eb009e 0x8cc00fc011003e) (w 0x2adc3878134809f 0x18c457084e30bfe 0x7c40d875916b6 0x2af42aa84930002))) (q (q (w 0x32a04fc00302d2 0x266c52e80c3017e 0x95404f85830b26 0x2bbc3e18a9d15f2) (w 0x124c43c87b90aaa 0x1f54594887102d2 0x4416d800305d2 0x7c40d884b0eb2)) (q (w 0x1e6a001c04f0002 0x44000800305d6 0xb843f74003803e 0x400f80110006) (w 0x6000801f12b2 0xe4aa861b1505 0x16da008c0010f55 0xa7200fc40317b6)))) (q (q (q (w 0x242c056404f855e 0x6041b6409f831a 0x1e4410184170942 0x3061558c2c817f) (w 0x3043d082ad0ec5 0x18e430e8b088183 0x187407c40c38c6a 0xb8c3eb40ed8f3e)) (q (w 0x4aa07cc5e30f7a 0x17042b341258606 0x1e82094c5370a72 0x4ae3ff87bd036e) (w 0x224a09ac5951251 0x1ffc3de87d70b2a 0x123c4a1863282a7 0x56e30b82eb02be))) (q (q (w 0x13a409d80751249 0x2b1c4c789f509d6 0x12644ce8ae5045e 0x5960b482ab05d6) (w 0x16820d2c25f0471 0x2fc20e3c3cd07aa 0x7e45f541d38a9a 0x2f0a0eac2fb0c5a)) (q (w 0x173c1d541e7863e 0x1c1c31f834f0332 0xb8430b82c50c16 0x2943c641eb861a) (w 0x8263458710840b 0x18e2109c6191819 0x1e0a119c59105da 0x2bfc295423985f2)))))) (q (q (q (q (q (w 0x264a128c1c102a2 0x30643ff42598b82 0x9863d088051002 0xc52134c18b06d9) (w 0x9be1b683650316 0xa2619480b11445 0x11c2151c4990465 0xfcc1c342bd8652)) (q (w 0x6bc0da889485b3 0x6d64dc8520835f 0xc464cb837d0e45 0x94275807503c5) (w 0x55456f431982ce 0xc6e24988391476 0x1bb431f822f01f5 0x1c8c28e83190636))) (q (q (w 0x265c10985890622 0x3043ff855515de 0x182c30b80ad0ec6 0x1d0c3fa87f1100e) (w 0x3ee3fc849309b6 0x29d438880c51585 0x78c0e188950cda 0x132a0e1c31903b6)) (q (w 0x13ac0628a7512c6 0xbbc106422f89ca 0x19b436b81ab050a 0x8bc21087110e1e) (w 0x70c115822d03be 0x6ae249831900a6 0x1a2438481551585 0x8ba0e1c6cf0da6)))) (q (q (q (w 0x2b12106c4eb02aa 0x1c3453a8689018a 0x78c106842114b2 0xc640d581c304e2) (w 0x155439185190a3a 0x1d8c06087ff0926 0x3f43a187f50fe2 0x3ec31d82030ff2)) (q (w 0x8362028ac08387 0x3ec0e1822f9146 0x25220e1c8030fe6 0xe043b182858132) (w 0x15543fc81b9045e 0x8bc2c981c2845f 0x3ec40187ff0b06 0x27207dc9c90fe6))) (q (q (w 0x27624980fd017a 0x207c577862b0621 0x157c3ff809d0ec6 0x1d0c3fa87f101f6) (w 0xdc3eb409d8ff2 0x16543ff40378c3a 0x27f204ec09d0f7a 0x124c4ef8807006e)) (q (w 0x112a01bc09d0ff2 0x147a04ec0ab14ba 0x4d207dc5890a9e 0x8d42274135836e) (w 0xd3c0ed81e3025e 0xbec0ea81228387 0x23142cf8830845f 0xc040c489ef04e6))))) (q (q (q (q (w 0x73c539431b855e 0xec1b6811d011e 0xc9c20383250942 0xc040c482af0636) (w 0xc6e2cf8126839f 0x73e1808189039e 0x4d2198c3331581 0x302c3ba43418aaa)) (q (w 0xd1e4008001068b 0x21520b2c1651799 0x2c44764347868e 0xd2e05189608693) (w 0xd36157831d13f5 0xabc4fd86ad12ad 0x7b44c34357868e 0xd761a382af0f2a))) (q (q (w 0xd8643e834110e5 0x21ac3ca81ed039d 0x1f3c42a824f070a 0xd5c1a3886106c2) (w 0x2720f6c7b3068a 0xe0428c83190356 0x12845a682130b12 0x2ab421f819b0eea)) (q (w 0x302c05b849313fa 0x21ac2aa89970862 0x73c43987b310aa 0xb943e78795014a) (w 0x20543a981ed05c6 0xd1c157833f107e 0x21f41ab884910c2 0x27614781ad0c3a)))) (q (q (q (w 0x2741ae82c310a9 0x21f41568344813b 0x270a04ec09d0f66 0xd1c18e82f1055e) (w 0xd9204ec09d0fd2 0xb944ce41ab84ee 0x1c0c31f41cf893e 0xa3e4b380cc83db)) (q (w 0x6d21a2c2e309c1 0x19e21a3c595036e 0x1c0c24b84eb02ce 0x1cc425a84bd0826) (w 0x164451443578b6a 0x186c243863086bb 0x7e4089822286c3 0xb5a1b8c62d03aa))) (q (q (w 0xc521bdc2f5063a 0xeae1b3836d04fe 0x61431683150355 0xc520d5c2f50756) (w 0xec61b6836704f2 0x26b2088c11103a9 0xc1c51143c788c6 0x12e422585470152)) (q (w 0xf7630d8954879b 0xd121f9c9810535 0x266416943458c3a 0x70c1aa43f98c9e) (w 0x105636185b88827 0x1c1a20dc001059d 0x1b40ef441d8962 0x1b84177406d83b6)))))))) (q (q (q (q (q (q (q (w 0x113e245826a8847 0xe5a22ac5270ac9 0x149c2b143978a4e 0xe66293839888b3) (w 0x27222dc5c10139 0x14e404e44698a6a 0x11b62b0809c88d7 0x27223bc5c70139)) (q (w 0x170c04e44ad8b92 0xe4e1c9809c896f 0x272260c5310139 0x244404e41cd839a) (w 0x1326535809c898f 0x272265c9d50139 0x2c6404e44e18b0a 0x13a6598809c89c7))) (q (q (w 0x27227ecb330139 0x246404e44ff9322 0x14c6348809c8a27 0x272216c42d0139) (w 0x243c04e4535922a 0x54629381508a6f 0x27229cc8350139 0x213404e454f8fbe)) (q (w 0x15863fb809c8ab3 0x1ea22b1c9cf0139 0x235404e45658a4e 0x15b64d8809c8acf) (w 0x270a0b0c52702c1 0x248404e456f8a4e 0xdce1b9809c8af3 0x982094c1290139)))) (q (q (q (w 0x149c12842618a4e 0x27612c809c84a3 0x18c212cc60b0589 0x124c2c482810bfe) (w 0x149e4bf86368503 0x139a2bdc25f0bb1 0x1baa2c2c4bd1526 0x2d7c42b401b8036)) (q (w 0x2bbc22788948b1f 0x77c10381e08b33 0x9bc0bc84a08b43 0x214033426f8762) (w 0x16de1b3823b027e 0xd9c1b6827f080d 0x242a2e0c2b30b77 0x170e2e08365064a))) (q (q (w 0xd422e3c31505a9 0x19322e4c30b029e 0x2e2c34d45cf88b6 0xd3a2e9c1db0382) (w 0x2c020f7c35303de 0x14945708b210702 0x1d3c4088b7103c6 0x97c2ad85df036e)) (q (w 0x6dc2c6852506fe 0x5e41de43538ab6 0x193a2edc5c30bab 0x287c09a45dd88b6) (w 0x21bc3e585e38f5e 0x23a43f2462590d2 0xac43e5862505c6 0x18ae0c584e08c4b))))) (q (q (q (q (w 0x1f92312c0b10c49 0x17d430e80ad0692 0x18ca322c6250562 0x1ff432287cb05d2) (w 0x165443446258c4a 0x104a312c7cb0c4a 0x20dc14a81ad143e 0x104e43780fd0f5e)) (q (w 0x2c3c27183bd0a61 0xd940c583fa8a63 0x127c47246458e92 0x18e409e8721002e) (w 0x18cc2fe851f0a42 0xc8c35f413d8a9a 0x1dc415683528cd7 0x21bc43687cb0c4a))) (q (q (w 0x107a1a9c7af10d2 0x8261ed83830412 0xa721a9c35310a1 0x19641fc466f948a) (w 0xd0416d88f28d07 0xabc3e588690f5e 0xc94522468d90de 0x1a3e15789fb12ae)) (q (w 0x18943b8838516ad 0x2172312c68d10a2 0x21c2312c6250d1e 0xbb424f868f933a) (w 0xbc418e8b570d06 0x1a3442883530f96 0x267429c88708d23 0x21441a98b57093e)))) (q (q (q (w 0x1f9417186250d1a 0x21a21a9c7cb0d22 0x1ff43e582e90bc6 0x4821a9c86f06a6) (w 0x2112018c0310482 0xdc40ea859d0b36 0xe9a29cc3530602 0x119c1be89050712)) (q (w 0x374010802f104a 0x2c4270835b01b2 0x28c42888c91582 0x21a417e8b170b86) (w 0x21bc3fe8353143e 0x170e2038ac0874f 0xbf41d388d70316 0x27721d3c7fd06a6))) (q (q (w 0x5e4059832711ce 0xbf41d384a104f6 0xab415487710ffa 0xa943d7835310de) (w 0x17ac0e289fe82f3 0xf8c2be85830b32 0x183428684450a4e 0x134c1f6844c8bc7)) (q (w 0x21742f1845b0996 0x1d3c4348a1f12c6 0x9ec3d788371022 0x2674438865906a6) (w 0xfb643780010ffa 0xbf4087814d0a65 0x2674438865906a6 0x160c5348038821f)))))) (q (q (q (q (q (w 0x43c4978159089e 0x20444a4837f0702 0x1ebc1a98203106e 0xfb429d80010ffa) (w 0x21a424f8179012e 0x89c2be852687db 0xbf413d810f006a 0x25c1a980010ffa)) (q (w 0x43e1f681ad093e 0x18e45e58a670c69 0x20944d4837d06f2 0xd4c10188371022) (w 0x196432243798b96 0x131a1f6c27b056a 0xac0ef81c1038a 0x19f41f687fd02be))) (q (q (w 0x1b7444a8a1f0a3a 0xf8c30c82f70e52 0x2f2c31a809b0fca 0x28244d482c30c72) (w 0x80c41b88110e9e 0x172c0bc87af06a6 0x127c1bc839b10de 0x1a3c428810f0ee2)) (q (w 0xe9a087c851093e 0x1ff415a835304f6 0x7b2226c10f05d6 0x27cc321813b00a6) (w 0x1dc404b8385089e 0x21a44cb8213089a 0x214424f85cb1022 0x14e437860b0c2e)))) (q (q (q (w 0x7b60e286f9164d 0x84c1be85990dba 0x1104301844f088a 0x11141f18869089b) (w 0x1d3c3b88097070a 0x152c24f88371022 0xe9a1f1c86f0f5e 0x18c41f183a7856a)) (q (w 0x127c30b860b00a6 0x1ff413d886f10a2 0x14e1a9810f05d6 0x21c419186591821) (w 0x1f943fe827b00a6 0x43c16d82e505d6 0xabc3fe405386a6 0x19643b58001021f))) (q (q (w 0x1ff420b827b0f22 0xd4c10180530002 0x271a1f1c8510ee2 0x1c5a263c3530082) (w 0x132e1a9803b062a 0x47409380f50951 0x14e45ab84c70996 0x1ff420b827b0f22)) (q (w 0x131e1a9820300a6 0xd8c19283270059 0x26844ef857d055e 0x1e443d780050906) (w 0x14c3fe841704f6 0x426383530406 0xa72265c8510ee2 0x268410fc21f1266))))) (q (q (q (q (w 0x18b419283530236 0x87c1a9411b855e 0x135c22989aa843f 0x44c1eb83d10902) (w 0x105c10f80410232 0x18b4192818502ea 0x80c43482af0f22 0x944125411986a6)) (q (w 0x4642cd81fb0b7e 0x9ec434850d0236 0x18341a98203082e 0x132c31683250a96) (w 0x131c3fe80530f22 0x21c442887710002 0x46643787af07c6 0x21443b88001098d))) (q (q (w 0x21c432c8b2e8237 0x1ff420b827b0996 0x80c02987710002 0x14d20fdc85106a6) (w 0x87e00087fd0cb2 0x18fa125c0230621 0x14642da86090572 0x10ec4ce89df0426)) (q (w 0x2adc391872b087a 0x18744cb8555151a 0xabc46942518c16 0x5e406380a9039a) (w 0xc4412888688623 0x8a410f88710046 0x1d3c0fd814d0c5a 0x5e43d788371022)))) (q (q (q (w 0x43fe87910b96 0x46402988510ee2 0x466437811b0fca 0x34c1eb83eb0111) (w 0x2f4c0bf827d0076 0xc840b089e30ade 0x28417d83330796 0x95409640d386a6)) (q (w 0x2b208dc34f06a2 0x236a056c60d01a6 0x22540d8819b086e 0x126c4348a95086a) (w 0xb8431a82c71796 0x1ff405687e50c3a 0x80c41b88110e9e 0x152c30685cb06a6))) (q (q (w 0x9ec1d340ad8f5e 0xd4c05680d3867e 0x464029879110a2 0x34c1a940ad90de) (w 0x5cc11f40d38232 0x4b635f8337066a 0x29c1a9820316d2 0x1ff405e869310e2)) (q (w 0x464029879101a6 0x494241837882c3 0xac42b3817f1146 0x29c0b087e505c2) (w 0x34c3fe869310e2 0x1e4408c80bd015a 0x14e428835300a6 0xd4c18180a70825))))))) (q (q (q (q (q (q (w 0x43b882b102f2 0x2b41618790815b 0x14c4288bf305c2 0x18b4241831a815b) (w 0xb943c88b570c62 0x21a40e685891246 0x21b430e8329009e 0x2b43fe82fd00a6)) (q (w 0x16942ba40ad86a6 0x122c3048ab9057e 0x2b84318851f1496 0x14345ff89230aca) (w 0x20dc408874f0b12 0x1ebc5a5860d0ab6 0x1874029886d10a2 0x2b643780ad10d2))) (q (q (w 0x120c15786ef0009 0x1e44434858913be 0xd4c437865f039e 0xb343fe82b70f5e) (w 0x14c43680ad10e2 0x242069c0bd10a2 0xd9c0a381198286 0x1e4405f8181014e)) (q (w 0x197c17e82b50586 0xb343fe80d30ee2 0x21441a980ad10e2 0xd92056c05310da) (w 0x5d431684a1063e 0x21a205fc2f30762 0x1e4424f89df0b12 0xd4c16687fd017e)))) (q (q (q (w 0x18ec32f80ad0fca 0x2fe428805310da 0x21b442882cd021d 0x102a05fc0bf00a6) (w 0xbcc33540d3842a 0x1f9405f887106a6 0x19b41ee410f815a 0x2b845ff82130c62)) (q (w 0x21bc434855b0b12 0x127c39a850707b2 0xbcc191810f0f22 0xd4c41b88110e9e) (w 0x14c43688510f5e 0x2b43f280bf10e2 0x20443a78062817f 0x162442887af106e))) (q (q (w 0x156c434805310da 0x14e02987af10da 0x120c24f8bef0f21 0x2b43f2835300a6) (w 0x2fc3fe80010ee2 0x9ba029c86f10a2 0x125c275406385e6 0x1d452e40ad881e)) (q (w 0x215a05fc4eb09ce 0x157c5b2410f971a 0x5862498a36828f 0x14a0b9c18900a5) (w 0x13e402941798cb6 0x7ee32e80528313 0x14a10ac4ed00a5 0x60c0294187830e))))) (q (q (q (q (w 0x87e32b80528307 0x14a11fc4a700a5 0x13c40294251884a 0xafe267805284df) (w 0x14a163c4cd00a5 0x13dc029431189a2 0xc7e27780528637 0x14a190c4f300a5)) (q (w 0x10ac02943538852 0xe9e217805286f3 0x14a1e5c4f500a5 0x119402943d989f6) (w 0xf8e22f805287bb 0x14a1f5c46100a5 0x1294029418f831e 0x5f60be80528817))) (q (q (w 0x14a0bdc17b00a5 0x644029417782ee 0x6360c680528323 0x14a207c50b00a5) (w 0x141402944138a02 0x10962818052882f 0x12aa029c50900a5 0x136c26a442989b6)) (q (w 0x64e26d81928857 0x12a2217c4db0cc9 0x136c0ca445389b6 0x117e26d8466832b) (w 0x197a230c4db0cc5 0x9644be446589b6 0x120612c853c88cf 0x294a04fc05d013d)))) (q (q (q (w 0xb7c2e441418282 0x129615985da85bf 0x54a253c3230d05 0x162409e415381f2) (w 0xf740c7840e827b 0xef425b85f08953 0x101c1b244ab80ce 0x5f40c883bd098f)) (q (w 0xdf41d244cb8a66 0x13361ff83fd0aa6 0x133e3fa80010ed1 0x2aba268c2bf0215) (w 0x21c20944d5857e 0xe9c1fd44d7882e 0x183c268884a89b7 0x15c02a804d0c16))) (q (q (w 0x13461e283c30782 0x13b61ff83fd028d 0xff42c4854d0bad 0x58441743fd8806) (w 0x45608a884a82c3 0x133459f44ef843e 0xf0402b8055009a 0x211c41783c50786)) (q (w 0x5e44f684ce89e3 0x212c41783e309a2 0x183c08583930c16 0x15c02a83c10786) (w 0x211c30683c5009a 0x212c2a7842e899f 0x183c08583930c16 0x15c02a83c10786)))))) (q (q (q (q (q (w 0x211c30683c5009a 0x162441d44d1899e 0x18c426886591086 0x182c42584cf0926) (w 0x2074423882f0bea 0x14bc34d44cf89e2 0xffc05a85370a8a 0x20ca268c8470806)) (q (w 0x10041ff84d10092 0x20bc0008769108e 0x210c278881d0fea 0x1346267816109de) (w 0x58426881790229 0x133441744cf899e 0xf8c1dc44cd908e 0x10040cb83b98726))) (q (q (w 0x5841a9846d105e 0x42c1c984fe832f 0x134305860f1096 0xf0c1e0805700aa) (w 0x65c2368847078a 0x13641d84cd103a 0x18f202ac3fd108d 0x158442586170c16)) (q (w 0x1341c383f107d2 0x133440e80551086 0x133c42384010806 0x644029404d9076) (w 0xf8c621405586f2 0x1da41f589ec80af 0x20741cb87a709da 0x15e423804d00ae)))) (q (q (q (w 0x183402b82bf0229 0xffc09b8847009a 0x211c306882f0802 0x2e12026c161009a) (w 0x1e5a02bc639035a 0x42e0498097130e 0x4563af80010f79 0xd9c1b683270941)) (q (w 0xeea0b0c6ef026f 0x12942e0419786f2 0xf060308a2486f3 0x101a1e1c1c1009d) (w 0x2acc4ec43c58322 0x24921f4caa90862 0x1344c243f1809a 0xffe026867487fb))) (q (q (w 0x1a22200c04d12a9 0x13402c4403809a 0x1296026897080b3 0x1c2a266c04d0cf1) (w 0x13436e44cf809a 0x13b6026867289a3 0xf22277c04d0cd1 0x1345a143c9809a)) (q (w 0x13ce026858a89e3 0x2ae2251c04d0945 0x13446344f5809a 0x13e60268a9089ef) (w 0x9b2055c04d0155 0x1344e8426d809a 0x13fe02689bc89f7 0x4c2280c04d1515))))) (q (q (q (q (w 0x13414b4131809a 0x75e02681d6852f 0x1c8a281c04d1129 0x1340d74505809a) (w 0x56e026815a835f 0x70a283c04d14b1 0x1341ab41c3809a 0x4f6026813c86af)) (q (w 0x92a226c04d0899 0x13408d424b809a 0xe02680028237 0x18e2026c06b09f1) (w 0x5c2035c2e90b2a 0x9341e9834f0622 0x1a2c2004171843e 0x5f425544f98706))) (q (q (w 0xe1a255c1fb0322 0x12ac1dc840f07de 0xd4c23683e30726 0xbfc0b98532870f) (w 0xbc203894087df 0xacc0c780e10a13 0xfac4fb450b816a 0xef40598a228a4f)) (q (w 0xac405a83d08a5f 0x14e625b85ec8a6b 0x14f611f840b1569 0x2bda018c0f50061) (w 0xbdc5e980a51486 0xbac54a815a8ac3 0x8fc2b0415b8552 0x1e3417d8bd315ee)))) (q (q (q (w 0xc1c3a5880d02b6 0x15863fc830d0fc2 0xbec05280310d8d 0x159615f86508063) (w 0x162e2ce859b15ed 0x166645a8913109d 0x30422d2c2a90f55 0x16d617b84a10646)) (q (w 0x29ea146c28d053d 0x99c459458b8b16 0xbac56087ab0eda 0x16d43fc80f10f1a) (w 0xfc2c5885710b2 0x7f457b81f900ce 0xb5423f814505a6 0x23c146403f85ee))) (q (q (w 0xbdc16a8647007e 0x18c42fe8200807f 0x192c01f42018b12 0xbdc5e1403f9326) (w 0x12840c88368851b 0x1e3429e80308b17 0x20343d5870702b6 0x2164429860b0e96)) (q (w 0x162c3fc885b0b6b 0x12c417b828d00ce 0xa360a2847f0856 0x12c442d842b0b69) (w 0x1fe20a2c47f028a 0xfc1468145063a 0xa36052811c828b 0x10ae0be819100cd))))))))) (q (q (q (q (q (q (q (q (w 0x11fe0a282f7124d 0x1fe442d82590e0d 0x12c40a2847f0086 0xccc328403f807e) (w 0x120c2cc403f807e 0x1e340b48031014a 0x214c167815b0ac2 0xcfc162874b101a)) (q (w 0x10e17b830713c6 0xaac0ad82eb12a5 0xc43c64145858a 0x66424182eb02b7) (w 0x28ea0ccc58f13be 0x10c18c87c304aa 0x5a42738a15035a 0x15f42c987ab0a7a))) (q (q (w 0xc424186310426 0xaac30b874b101a 0x5143d54043858a 0x2fe4021878d028b) (w 0x203442982cf0332 0xfe01f885b0e96 0xec41b281410941 0x10e18e82f7055e)) (q (w 0x1fe2031c2b500c5 0x58201fc03f0086 0x18ca0ccc303055e 0x1e3212cc7f905c2) (w 0x88a1d8c2e50332 0xb9431942438486 0x29c49d447f8c3a 0xfc44987e08a7b)))) (q (q (q (w 0x96401f87e10762 0x96601f87e10c3a 0x64425083fb06c9 0xb9424743b182fa) (w 0x162e54a88528ac3 0x13da2ccc30b0d99 0x121c2cc858b8b16 0x1d2c406835314be)) (q (w 0x187431a82a91546 0xac45bf45b585c2 0x216c3e285ee8b7f 0xc34126818702ee) (w 0x13dc1a88355090e 0x145538b75029a 0x2a8c3a5880d0eda 0x120c3f082e10552))) (q (q (w 0x214c2c188c90b83 0xf942c785b50afa 0x964170861d0c6a 0xfc3f088590f56) (w 0x57c2b0858a8b6b 0x16d43c682df85be 0xaa4551863507ca 0x9643a5880d0f56)) (q (w 0xfc3f082e10c3a 0x203416f456190b2 0xf941548aa30e96 0xb8442c861d0c6a) (w 0xb7e12c803f0fc2 0x1402055c0ab0a01 0x103406583a90716 0x2a9c5ba8029029a))))) (q (q (q (q (w 0x23243b680050b82 0xb7c3c688530b06 0x2a8c31a848307ca 0x9642be82a90b1e) (w 0xfc3f082e10c3a 0x21642b088210a92 0x7ac42d40298f56 0x7ae3d582a9101a)) (q (w 0x94457b84050ac5 0xb1c188806f074e 0x7ac22d864d14da 0x187442c82590afa) (w 0x163c014803f0fc2 0x25b2128c78d04b2 0xb416fc3d508a6 0x1f421383a7010e))) (q (q (w 0xf4c1b9806f0672 0x7ac22d84e30bba 0x15f401f87e10b1e 0xc0c014885904b2) (w 0x642014c7f904a2 0x9ec1b28407131e 0xabc3c681370b1e 0x1f8401482fd0332)) (q (w 0x1f1a014c259007e 0xfe42b8029068a 0x2c8400683a10411 0x97c0f185250bbe) (w 0x1f62a6858d036e 0x1eac16d854d0269 0x215c42980290f8e 0x264c5c7885a810f)))) (q (q (q (w 0x1fe408785d90b46 0x153401487c70b1a 0xfc3f0885710a6 0xa0c11d829c821f) (w 0xabc5c38367010a 0xa4043810f063a 0xfe42c803f0fc2 0x21625888bf057d)) (q (w 0x1eaa043c2e31125 0x6ac3f0410f855a 0x6ae17682e30f1a 0x1eaa0f5c2f1094d) (w 0xb8c42987c70682 0xa43e381eb0fc2 0x6aa104c859007e 0xa43e3803f055e))) (q (q (w 0x1f1c104885b11c6 0xd0201fc8530052 0x8263d581ab85d2 0xfc3fc80290f8e) (w 0x173a014c85310b2 0xe9c203403f858e 0x2e1c0a083bc8477 0x50615782f10a66)) (q (w 0x1ba128c18700cd 0x9662de8aaf0622 0xa0e32783a70809 0x19dc246849d099d) (w 0x180c2888013087e 0x147c5f285250dee 0x6d21b9c55306fa 0x27c1e8405780ae)))))) (q (q (q (q (q (w 0x6d21d0c0d9036b 0x7a0dac3c7016a 0x4e411b85710b9a 0x14a44a78901074a) (w 0xdf402f89a512ee 0x16a200fc38b0a1a 0x1624503413983f6 0x6e451a438b8a9a)) (q (w 0x7f45e98bbc874b 0x4720fec9350442 0x34c1b883630516 0xbcc168821905e6) (w 0xa32069c31d01e2 0xc540fe82d1042e 0x75417980d3034e 0x1cdc5de40d381e2))) (q (q (w 0x752069c0d307ea 0x69e0698bc501e2 0x3d4117803b0b8d 0x69c088820f177a) (w 0x2ad2069c2f301a6 0x34e06983cf07aa 0x147c21a837f0a05 0x84c57086310bfa)) (q (w 0x171c07b80668223 0x31c02680c881ef 0x32615b8004809b 0x69e0fd818f06d5) (w 0x7560f085a104e1 0x1ce273807309c9 0x20e20fec8cd0eb9 0x277c03985890b26)))) (q (q (q (w 0x189c3eb420f8426 0x85c1788238842f 0xde01b8782842f 0xb3a10cc3530bd1) (w 0xd4c207422f817a 0x4840a183bc8473 0xad4053836706da 0xbec050812c8517)) (q (w 0x6340bd8066825b 0xa360fd887e82f7 0x38217dcacf0f35 0x134457e4371831a) (w 0x28c08c829e8753 0x1fa059c2b10166 0x466058807f8562 0xf9644185551399))) (q (q (w 0x19c010818d01b1 0xa840e081cd03be 0xac41f280b1084f 0xaa44a48093062e) (w 0x220c1be81ad0aaa 0x29c04f8194891b 0x1fa06fc0df01c2 0xe820cac0b10146)) (q (w 0x127630782b10162 0x234406a81cd0541 0x219c15880a3093a 0x17b224ec82d08c6) (w 0x704440829b0492 0x78c0ef824d04ce 0x23441da83b701aa 0x28c1d040d58042))))) (q (q (q (q (w 0x15f406a80b10562 0x219c307849d121a 0x1234416819508c6 0xaa405982b1035a) (w 0x35644187b90aaa 0xc1c14a80cf0535 0xac452f890705b6 0x2f3449c88c08493)) (q (w 0x1f545bf879b131e 0x1d6412d825504ca 0x10d4015429b8552 0x2974201850f0cf6) (w 0xaa42e943a18976 0xb6c0678294876b 0xe8411a834f0542 0x78c0e08249076a))) (q (q (w 0x1d6405e86b903b6 0x219c154829b1036 0x155441683dd08c6 0xbac4b240cf8562) (w 0x6dc3ea8b7f0f36 0x118c433829b019e 0xaa4158882d07ba 0x9265e6879a819f)) (q (w 0x6dc18387d516fe 0xac422f83e508e2 0x220c067839b0552 0x1e6c2df87d48743) (w 0xa5416d849f026a 0x2ee41dac43f0126 0xe841f588670862 0x155415880cf06fa)))) (q (q (q (w 0xed446740cf9106 0xe862aa82b10862 0x29c222849f0f35 0xe844338c150126) (w 0xdc21dac2b106fa 0xa64122806711a2 0x3841c4871486e3 0x19c468818d032e)) (q (w 0xac41b8889a81c3 0xac41da882d1186 0x1ee406a80cf1106 0xfcc06f43718166) (w 0x2e9c3cd40df8562 0x1f541dd8b7f081a 0x76c0f081b70042 0x25a41bb82a90aaa))) (q (q (w 0x37c05489a50712 0xe8414d83b5105a 0xcfc23888670c1e 0x37e15485550562) (w 0x7bc16d8c010f35 0xaa4218829b069e 0x3054053824883c3 0x37c18381e110ce)) (q (w 0xac406a80cf06e2 0x1ee444182a90166 0xfac60a40cf90f2 0x33c42d40d58562) (w 0x37e2ca8ba8819f 0x17620f0c52f034d 0x1a420341ef83a2 0xa6e12687268493))))))) (q (q (q (q (q (q (w 0x13ea1b8c56d00cd 0x2b2c5f080730b0a 0x17ba1d0c4b50c42 0xe9c22d830b1856) (w 0x1f442be84a5043e 0x159c491863300d2 0x183c00f861d1546 0x2a543e487bb09a2)) (q (w 0x127c24d80d50bf6 0xe745e589a9103e 0x1efc39f82910f9a 0x1f042af82a90562) (w 0xb6c20d87d50fa6 0xa463ce81150f7a 0xa5404989450f99 0xede10f85dc876b))) (q (q (w 0x109c09487d10532 0x1f341ce831717e2 0x416782930faa 0x157c15480b30562) (w 0x6b43e987c10f3a 0x149c3e48395076a 0x30ba094c7c10562 0xa4e0d687cd0926)) (q (w 0xa54049839d17c5 0x1e7414881290526 0x45415887bd0f82 0x1dfc17581a08253) (w 0x1ef414a8093014a 0x6860df81150562 0xf72148cac10229 0xc14454829384ba)))) (q (q (q (w 0xce446883330f76 0x106c3ea8b130522 0xac43de81a105b6 0x4563e38129022a) (w 0x2eca094c07504d9 0x68630e8b61093e 0x4543e382f10f76 0x5f60be83bc84db)) (q (w 0xd9209fc13f00cd 0x2e9414a42918b6e 0x73c3bf426d84da 0x1eec3e38295014a) (w 0x9b419487d5063a 0xc743dd81a1022a 0x6863e3811504da 0x1a425f84c50d31))) (q (q (w 0xc1c20386410c7e 0x6fc0d0426d8c2e 0xd9c0be83648343 0x23441e3417d83f6) (w 0xab456643059216 0xabc0d0439d8abe 0x7ec1454115822a 0x4a42eb41a18306)) (q (w 0x4c0ef41298bb2 0x300c28240098012 0x10021dac6030517 0x31a1e3c6190c36) (w 0x133a082c107020a 0x41e10986310b26 0x3321f2c3530bdd 0x361c18015001a))))) (q (q (q (q (w 0xc3a005c00b14f9 0x87c26a430f82d6 0x16242a68a568707 0x100e24c897287e7) (w 0x109e1ee818f01c5 0xafc2b2805507f5 0x5dc128405587c6 0x1216242843e84a3)) (q (w 0x81e10582071219 0x5ae0ab816b0949 0xee2105c595010d 0x141a1dcc35308da) (w 0x25c135848d8632 0x44224ec4030926 0x442253c49306c2 0x20e2088c6310c36))) (q (q (w 0x79a25dc07317c2 0x101414e41e785e6 0xe434384ce880b 0x9662cd825889ab) (w 0x9620cec19d0375 0x45212cc5bd0506 0xed421f428384f6 0x138e2ab837d15de)) (q (w 0x2c9a272c09909fd 0x1a8428a81c50dfa 0x83a00dc0af0036 0x124c08384b517c2) (w 0x1cc25240af8c16 0x1314320420f97c2 0x8ac0f944c58c16 0x6d4017840683e7)))) (q (q (q (w 0x2d41598a231606 0x14060bd80528457 0x213a28ac5910bb1 0x1dca2a4c76f0002) (w 0x185c5eb45578002 0x12a61a984a88ac3 0xad41b181e71215 0xe4c42f456385e6)) (q (w 0xda22b2c555107a 0x14c213dc27b05e6 0x106c5fc42f38cb2 0x12f401384cc8a63) (w 0x1e4c17f81a0804f 0xfda0d0c483093e 0xfde08e84a100f6 0x25ba280c3530a01))) (q (q (w 0xbb409a456d8c1a 0x11be23784a28ae3 0x128e1bf89a7132d 0x194a2c5c46d0a25) (w 0x12aa2d0c21f057e 0xfc2255c35308da 0x16345144235846a 0x16a612f88a687e3)) (q (w 0x2e6a2dac2cf0ec5 0x4e408a405980b2 0x16de0c782b50273 0x45207fc2b501fd) (w 0x187c558415b82b6 0x7e60fc81148b7f 0x110a02ac17900a9 0x127c61b4443876a)))))) (q (q (q (q (q (w 0x110c28e8b5b10ae 0x1d540d6810b052a 0x21d457782fd102e 0x215c0008803055e) (w 0x9c2085c7b50a96 0x14ac03681db0dda 0x134428186d1038a 0x15ba138c60d0a96)) (q (w 0x1954232452b863a 0xd8c522824702e6 0x218a2e0c2af009e 0x220452284bf12ae) (w 0x12c42e08329064a 0x14ac3f582c108f2 0x66405b84a10c6a 0x182404980970f2e))) (q (q (w 0x186c245843304d6 0x24342c1859304e2 0x21d42868aef0216 0x205c3aa811505fa) (w 0x152c0008803055e 0x1ed415688570c1a 0x2dc60f8874816f 0xd0443a40b78f6a)) (q (w 0xa6c0ed410b8f6a 0x2edc0db81c1039a 0x1fac43a8a05063a 0x42c17682e30f2e) (w 0x200c15787b5055a 0xfdc1b1410b8002 0x2943168b9d011e 0xca45818b07039a)))) (q (q (q (w 0x16214dc2fd055e 0x1b40ed863f0462 0x218c0e08307098a 0x23c62182a1053e) (w 0x474093818904de 0x1d544c3859f035a 0xabc50282fd055a 0x182c08a81990f6a)) (q (w 0x29440181730c2e 0x66414d888108ca 0x200c05b810b022a 0x10aa118c8570002) (w 0x2edc24e8629039a 0x84c3f5851d063a 0x205c44081cf13be 0x440187b5055a))) (q (q (w 0xdfc1c28863093e 0x1540548b1484df 0x218c414826f1606 0x127c1c2844309c6) (w 0x2bbc1188797012e 0xbf415688170eaa 0x42c08a8a0510ea 0x440182af016e)) (q (w 0x2bca02ac7b510ae 0x14dc43140b7804a 0x28143da410b8c1e 0x29c4bf896a8463) (w 0x9540f1426f8126 0x19fc275816b0056 0x141c28e838109a2 0x26a452f8bcb0006))))) (q (q (q (q (w 0x84c251881f0c72 0x4b43f540038926 0xc17582e10f2e 0x8c443a81ab022a) (w 0x1d5424082a91102 0x8c63bb87b5102e 0xa6e24989d717c5 0xa6c16d85d117c5)) (q (w 0x15a150c4931352 0x183408542c197fa 0xa241e688808217 0x10ec085822b10c6) (w 0x2814150837d1052 0x1ddc15a88750f6a 0x218c2fc822a8217 0x124c08589630882))) (q (q (w 0x2814150837d1052 0x21d43bb82b50f6a 0x1fa085c2311006 0x167c29e80b10312) (w 0x1fac1618797014e 0x45417e8409026e 0x14f2118c18f056a 0x1fac241837b00f6)) (q (w 0xb0427082db0f2e 0x307c4718571010e 0xa2444082311346 0x1ed415a8875140a) (w 0x832118c7770216 0x1e5c5b680a70dea 0x83608a8483093e 0xe640e084af077d)))) (q (q (q (w 0x1742b3840508b2 0x147441483dd01c2 0x183c4a8837706fa 0x9bc16080d510c6) (w 0xaa41588b13041a 0x1ed443a81ab140a 0x8c440184811102 0x215c02a810b0eee)) (q (w 0x23a4178829080ab 0x21fa070c31d176e 0xbf408a410b80aa 0x8c61818114841b) (w 0x452137c3010229 0xbdc08a427984f2 0xbde2ce81148513 0x45217ec59b0229))) (q (q (w 0x89c08a4301911e 0x8861108114844f 0x452020c0410229 0x228408a42238446) (w 0x6fe10181be8607 0x45210ec21d0229 0x9d408a427384e6 0x9f613e811484eb)) (q (w 0x45210dc21b0229 0x279408a403b8076 0xefe4f1811486f7 0x4521e6c3d30229) (w 0x26fc08a43d388fa 0x1016204811487ef 0x452204c4a10229 0x80c571443b8e26)))))))) (q (q (q (q (q (q (w 0x11662cf81148887 0x45223cc6290229 0x23d408a447d966a 0x12864518114893b) (w 0x452262cbbf0229 0x80c095402d805a 0x54e10181528257 0x45207cc20301f1)) (q (w 0x80c0764125824a 0x30e10180c281db 0x4520e3c203038d 0x80c1fc41e783ce) (w 0xfb61f6811487f3 0x4520b0c1610229 0x80c1e04137826e 0x7ae10181ea8783))) (q (q (w 0x4520b8c1710229 0x18c08a40438086 0x6660cc811480c7 0x452101c2430229) (w 0x1bc08a412d825a 0xc6018811480df 0x452069c0d30229 0x96408a42438762)) (q (w 0xec62b1811484b3 0x45213dc27b0229 0x155c3ff40ff81fe 0xa161c08284822b) (w 0x141208ac11510a5 0xc02295c55506fa 0xdec08b80ef079a 0xbc41b14117898a)))) (q (q (q (w 0x185c30e87ef063a 0x126417f879a8603 0xb7a1bdc2db0c6a 0xec2be8303079e) (w 0x97424982e30c62 0x1fbc4c7879b10b6 0xd8c1928407063a 0x7ec18082df86f6)) (q (w 0x4410437b941a 0x2b3c43c45578ece 0x166e17883788ac7 0xeaa2cec2ed01bd) (w 0x49a1d5c3150322 0x11322cfc17304de 0xee42a5887906fe 0x219c41685f906ee))) (q (q (w 0x2dac49e8441088a 0x206c3ac8097093e 0x11063dc8883055a 0x7ec22083ef0f35) (w 0x110642d8001100e 0x1d64226c4a710b5 0x1ee444185551036 0x170643c85950882)) (q (w 0x66416f835b13f5 0x201c3cd8283055e 0x219c42d8001149e 0x121c27384b308ea) (w 0x11d62e084410c36 0x155427181b10919 0xbba246c493055a 0x18e431880970c3a))))) (q (q (q (q (w 0x140c246857316aa 0x4011849309d6 0x133c34586e510b6 0x206c3ac84750802) (w 0x11042e087b9055a 0x21e2011c5cb1106 0x216c22084930426 0x17fc21f885a8803)) (q (w 0x13ac1ef83db0c62 0x10040118441092e 0x1006000885a8047 0x201c220c1fb07dd) (w 0x9ee18e827a88eb 0xb7223ac40108e9 0x1d6424f838509c6 0x7ec43c814d1036))) (q (q (w 0x8c3dc8401100e 0xb7623a879b10b6 0x2d740db8595125d 0x155415781410272) (w 0x24ba0a0c1fb1106 0x11d60db859505da 0xb7424184410281 0x10044038879029a)) (q (w 0x2dea0a0c0230f72 0x84c083867703d2 0x216c2498aef132e 0x1d6406987ef0c3a) (w 0x11320f4c8071036 0x206c3ac81e90b2a 0x8b425241e98aaa 0x14740ef8ab703c6)))) (q (q (q (w 0x113c1cf80c5151a 0x165406987ef10b6 0x1d640f4861b06c2 0x1e6c15685551036) (w 0x59c0b4880702ba 0x220c0a0802302aa 0xabc14182de82ab 0x5542fa85f70a2e)) (q (w 0x201c441814d0aaa 0x1ee4011814102d2 0x18ac202402390f2 0x55605089948283) (w 0x10418a83d3178d 0x3c4262811d0076 0x1fb40c081550142 0x8b402c40a18ef2))) (q (q (w 0x16620c839d1876 0x1df20aac2e90269 0x78e3cc8167855a 0x7a63be8c1f0f25) (w 0x8320b3c1670eb5 0xca4157817d03d2 0x1e041a2820c83d3 0x2c1c58180e10522)) (q (w 0x7a43cb81790652 0x162425341e9855e 0x15bc3c0422d8f2e 0xb76603808705b6) (w 0x7ac14881f50f01 0xb742c887970cb2 0xabc5818b070652 0x8b20f5c79b03d2)))))) (q (q (q (q (q (w 0x2d8414887930cb2 0x2c0c3be854b03d6 0x1e1439d8329160e 0xabc3cc879b03d2) (w 0x2364160879283d3 0x3a430382ca83d7 0x16144c1830705de 0x4e41b1849311ba)) (q (w 0x113c1418617067e 0x3a403c83d081d3 0x88411381e50116 0x9c203cc0930506) (w 0x6b4142877d055a 0x13b437186a700f2 0x1cec049844f0792 0x14342e5833f0f0a))) (q (q (w 0x1d6c30681e90a7e 0x7ec1f240798f32 0x185c31f86970b46 0xd8c0a68aca8117) (w 0x9c4045830702fa 0xab457783170f0e 0x1e414a877d035a 0x16542c185930506)) (q (w 0x1e1439d853f0a1a 0x15f40f4833f0c1a 0x1e64464875b0b96 0x23643cb40798f26) (w 0x8a4278407980f2 0x1454f80b70856 0x6bc46e86350906 0x185c306854b055a)))) (q (q (q (w 0x2c8c281408b9796 0x264245843907fa 0x1cec3ad808b0c6a 0x7a430b860d0f0a) (w 0xb6c3be88c90f32 0x165c19f821705e2 0x1e603c820d0b0e 0x13d415c85af0c7d)) (q (w 0xe0421b848b0c12 0x147c3198631132e 0x1e4c29f850d129e 0x7a430b860d0e76) (w 0x1e5a045c79900f2 0x7044fe817d13c2 0x7a430b8bb70f26 0xc7419f821700f2))) (q (q (w 0x133a03cc08b0f02 0x1e2045c2ef0dca 0xaa43be4079855e 0x4464875a8133) (w 0x1e0203cc0790f06 0xcc43cd40e98662 0xac41a541e5845e 0x1b420383c283d3)) (q (w 0xc7456041f580d2 0x8b60c784048443 0xe2aa80010005 0xafc183891d082d) (w 0x8be10f85a107d6 0xe0c11789db0f15 0x46c576878f09a6 0xd3c12a82650262))))) (q (q (q (w 0x87c0b883b7060e 0x1d6c3c2873b0006 0x106c3cd845b0002 0x1e4c2aa815500f2) (w 0x1d6a08dc7990f2e 0x46c01e800103ca 0x138c3c3403d8f06 0xfb4179811b8eb6)) (q (w 0x124c03c87850e76 0xad43ad4131841a 0x1cec1be84e30542 0x1e6424985550f0a) (w 0x2d3429b878e82e3 0x83403c8493056a 0x12320f2c6170506 0x53433b84eb1596))) (q (q (w 0x1cec3ad800515de 0x128c21485550f0a 0x79424982130f32 0x2bc37282ef056e) (w 0x185c305899d0b0a 0x1e1439d81310f36 0x1e1c249833f0f2e 0xd1c3cc803d02e2)) (q (w 0x2be3cc85550926 0xdf43cd842d0f0d 0x1e43188a2f0c2e 0x1e0419183b68263) (w 0x1e430b861d0f36 0xedc26d85ee83cb 0x8be14181fb08b6 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,5704785945),(1,164715276830438761167042969683387058823174),(2,8117405149934025383977),(3,77378373745326614822183049),(4,3837174991453258162181),(5,359358286334117062773442377127857651646480),(6,802210535703367721661233365017),(8,4362403865),(13,19608222563467931553593702541328310276),(15,2555875795345253617333169390428166),(17,139654150995993),(19,67959357408044335892045904457857572870),(20,2097236),(21,9740205143287027277828),(22,4787228079226556281432397791338540),(24,120958829699116),(27,7084094713189988900892),(29,86321394720812),(30,58034195230103089034108956),(31,9445881516150118727776),(32,112710479093804),(33,140750441898028),(34,62128111853628),(36,544987237797503046),(38,15952034162296812335571735329168850950),(39,12953567398),(41,9445732883617782431840),(42,16107118704),(43,6789068411250573877340),(44,11053855106089089313367112962828099748412992462854),(47,463922444504834121),(49,1153027620029538348),(50,549501283724959829),(51,11678236816),(53,55531511750701),(54,3837174991453258285073),(55,77380144857966262831267884),(56,51683154108442),(57,53332622934033),(60,85768819875868),(62,299615645388140834436577337385),(63,118757524684948),(66,9408843898512449478685),(67,7248240685),(69,2150158270166174264547489607942172),(74,2066220001434324377605),(76,702628066685820956),(78,1153061708514156646),(79,1144002826306986102),(80,58337607479308688558489624),(85,163421989087109483268703125508),(86,53331481927712),(87,386271145906667054171605508124),(89,1302681),(91,31434137548001139648307217),(95,17614238565688953697295518918458474502),(96,105563317805113),(97,102260755890221),(100,8117288051943586357289),(103,139648245416001),(105,9371815286987409047596),(106,118207768854624),(107,119307817427097),(109,7969714101005325598856),(111,4501460464280766095389),(112,140750441898168),(116,1148503677154574364),(117,1270067325613359131),(118,102258608283688),(123,869298094726299792),(124,105565599014957),(125,508962289807335492),(127,9445881489757880655916),(128,53332488216599),(129,436900844995321877),(130,3431369148075518140438),(131,15053092658833045274690),(133,1966192),(135,66526091091993),(136,267426484283608800525474406406),(138,12886147172),(139,596758434229875669150467334188),(140,14496768148),(141,33233864326885367197465937051723726854),(146,8117288054694178070572),(148,18777576772944821306855459870476582918),(149,105557411602469),(150,1148520719854018604),(152,40046908313876141364002986626770444316),(154,468429890610634793),(155,9445602263833815285804),(156,8892199939421894344748),(158,36574175462406340106223645),(159,95668317380752),(160,869297542688194604),(162,314467298454782136905724272646),(163,4464472393944773500953),(168,11476983911),(169,105565599039533),(170,468429890946179113),(172,2066219999784788459537),(173,990894727996211228),(175,2398346976348961218577),(176,9445602263833815261228),(178,4464548950739452665881),(179,702645112874147868),(181,14462684238689358585862),(184,477892006997800955436203319324),(185,106113677893728),(187,88521357631584),(188,141304358510688),(189,95668317397088),(190,8892199942722308997216),(193,88521223381088),(195,88521223315552),(196,141302077005920),(198,88520954880096),(199,106113677860960),(200,106113677795424),(201,864779649611399265),(202,1769625),(203,65289410742128094764662880),(204,140750441652268),(205,4501537034272000925731),(206,10773096721072167100420),(207,65977744695337),(208,72844901764099584675258453),(209,572010484829167641),(210,4169419055010068897830),(211,72844901930778955745534048),(212,4169256928723025199145),(213,544991084611477545),(215,262470491963644308956066914310),(218,76774722550805338141032566),(222,481942341511651369),(223,1351725),(225,141573416693565013760044052269160877752344),(227,15906594861),(228,46734412054573),(229,1324114368627269666),(230,11745419366),(231,69824693100573),(233,544997684097351716),(234,413801969477331233936671420349051073331208),(235,250089580044554085397669478406),(236,65978281828393),(240,8892199942722040307808),(241,85765732401177),(242,72844901777623027941023772),(243,106115422871596),(244,10738671752),(245,55616343595387878088810524),(246,7950996749916597936591788721905699),(247,34156213174255427399245861),(248,3322983918296477800260832206160638402688786466),(249,10994736876432382058530),(250,7120911617602210791441),(252,102816082649132),(253,141303418986592),(254,101709120864280),(255,8053907501),(256,508962289404420132),(257,591806674035692040015498543148),(258,9999908892),(259,4464575992128761897005),(260,544991085886709805),(261,6778478637),(262,12953559084),(263,7951019038278024659525579240095750),(265,7181475932),(266,122610379333728),(267,103908144267292),(268,77380144857966264442232928),(269,97317853175852),(270,130303202009132),(271,141304358903904),(272,12953542809),(273,8707709976289286914092),(274,851263896349409304),(275,8707709976288884260908),(277,968384433756512374),(278,869297542688145452),(279,77077913394031759668805676),(280,12684861484),(281,62128581353501),(282,38083487868844327284375558),(284,77380144776890473952575584),(285,1085482422114967648),(287,121509793472608),(288,846779545088639120),(289,633902376256405123705946767404),(292,12953575441),(293,166075077070097015917303215792725130682374),(295,67076719550524),(296,95668317429856),(297,4169459613798752444461),(300,9445881516151192420396),(302,53332018692155),(304,864750508995772461),(308,77378373745326615895941265),(309,50583642480660),(310,3914977984987528120407295068225542),(311,106115556941868),(313,106114751782956),(314,132503030849580),(316,106114751537196),(317,9445818439364909465644),(318,132503030603820),(320,508962289740324937),(321,132504104607788),(323,11953940561512800755721),(324,12685107244),(325,2109620692289528204238050457337860),(326,1157531215160279136),(327,15952379012780698890287551004031524884),(328,77378373754336014710923415),(329,8006792235633391140923),(331,257522056869060610790889930756),(333,3837377684225969913892),(336,6788870249018208985156),(337,62128916897821),(350,140202162528409),(351,140202699579488),(352,6788888265066254401621),(353,5704736797),(354,8523808833),(355,140202699612256),(358,69826572361793),(359,8523358232),(363,7121298999746992775321),(364,1613965),(379,132507057627180),(381,9371648604318340710428),(382,132507057872940),(384,9371815285339416952955),(385,584378427639960483573290598444),(386,64987179264699844210704537),(391,508960090381361169),(392,140202699120736),(394,106115691405456),(395,4464575992130372706340),(396,257520848016937885620599201809),(397,141302210764896),(399,122610379268192),(400,122610378874976),(416,544991084275933225),(417,140200350539933),(418,7583785005),(419,468429892758118441),(420,140200283406489),(422,14429987003),(425,132505178546272),(427,172882053839387668386466367952200862474246),(430,508963937866588201),(432,7248552027),(440,842260001804386406),(441,299614134230816770507564883974),(444,1153054008711544985),(445,77682376110179347443482750),(450,47834460299289),(451,77380144754364228941168736),(453,4464621028126646370324),(454,6612357716075587688611270137028643),(455,179227241021511),(456,179227241136199),(457,118210990497894),(458,14362935495),(459,13423403111),(460,14362927207),(462,4464440851153048338457),(463,6107603012),(464,21103887997606946652363135228766781446),(465,62129185718332),(466,31435797804507369543245829),(467,132505178087520),(468,311992929976338370547667189790),(469,633898145016049985503486214240),(471,508963389520060457),(472,7121298999197236928556),(473,4169256927622238281753),(474,2109620688360445503514210801336324),(476,8892299027961961300064),(478,132504104607902),(479,1058450378654703660),(480,131953274904621),(481,12953567271),(482,106115691192416),(483,217711557312578),(484,1824016129241743426),(485,122610110832736),(486,132503030710316),(488,101165875511440),(491,15705260236),(492,141302076940384),(494,119310501748832),(496,468429892825489444),(497,119311441666144),(499,14430027871),(500,2576128491667288976607106325151750),(501,119311441272928),(502,9408924951217557413932),(503,1153054008711290976),(504,4169432590550311477289),(505,544997684097351740),(507,77380661164111403284693036),(508,9445881488110492540973),(509,140200686117008),(511,1783450743219552262),(513,53331682893849),(514,869297543158374444),(515,12953575568),(516,106114751643692),(517,121510732996704),(519,9445723876418527690848),(521,9445732885817342951520),(522,10884146518071693852718),(523,9445732885817342558304),(525,8523522113),(526,122604070289470),(527,12396644407632368042000),(528,12396716465226405969936),(529,14757683522882790326300),(530,8191345279406278180960),(531,60755643707594021924831328),(532,14832336993),(533,106114550341728),(535,141303351869537),(538,3837377684775725506565),(541,8043699253277161586732),(545,864753254150807593),(548,83567246254121),(551,6107602964),(553,121510666272865),(554,15638003815),(556,7121163874713862250540),(557,140203907735654),(559,119311374549089),(560,141304291393633),(562,141304291786849),(563,69824693149753),(564,130857454321766),(565,130855172620390),(566,132506789159014),(567,262472306053471624333556727836),(568,14429962393),(569,3984965149814021595204),(570,3837377681474506268701),(571,140203773485158),(572,64986884103286065670127660),(574,596743925312056704695478091820),(575,7248240669),(576,131949918855233),(578,436899197338927172),(580,572010485097168925),(583,6107398173),(584,508960089911697440),(590,104466155257900),(592,8892235953375036973100),(593,55531511914573),(596,77380144776882227078439008),(597,8892235973166782791776),(598,140203772993638),(599,5054876281346741026852),(603,132507191599206),(605,11602029752403040810052932383283328903455107694598),(608,131404995551334),(610,1058449279075696684),(611,9445602263833815416976),(612,589329580234760824627241754660),(613,9445818439364976771168),(614,1841997538375368710),(615,1837526928123854914),(616,1769972933713297474),(618,262470491963644308404633182212),(619,9445732885817342435424),(620,1144036915530088606),(624,106113140916326),(625,250091696365773243590698541062),(626,250093812170479058620862603270),(628,1085496718383169638),(630,1806001730732261442),(631,1751958535203815490),(632,17614096571487242301643441821181968400),(633,973055026870090689722576289828),(635,262470491963644309505084358662),(636,262470492258837264976979705860),(637,158470228893074475671022075910),(638,1085496717242605670),(639,3726688208735562678276),(640,633898146086073738915277381728),(641,32039854976030798694629380),(642,2109620688360187249097178867613700),(643,277330608654923735874344075280),(644,7933005281335430029449),(645,7969961824276282810464),(649,1071984269093052518),(650,508967238012108845),(651,468429893160771625),(659,14429659232),(661,2454421651622265668822280276328452),(663,1085473625820504217),(664,8523685953),(665,1153054008711544992),(666,118208305766544),(668,72846488539933673256247398),(670,8117436690524915572876),(672,463926292661215268),(675,69825498636350),(676,117657945423937),(679,1148550409621127270),(683,109961363914817),(684,1148547110884655206),(688,572012684187762733),(689,1143969287443750972),(690,7342349134622519640105),(691,1148519070318067814),(694,544996034964398150),(695,855787295844270183),(696,468429889603969053),(700,1085496718383431782),(701,4169459615997977010217),(703,508965588745101348),(706,4686022498754461663263),(709,1085498366510047334),(711,16107020372),(716,3578961117264740810783),(717,1153054008711536793),(718,549494685581025309),(719,66498041229163571249414188),(722,66526091157561),(724,4169459613798752428073),(728,30528070462668913380761608),(730,105563317854232),(731,1085473623336812588),(732,13503584176538450182190),(733,9445818439364976771232),(735,572022031446270014),(737,12953264272),(739,869298094726135952),(744,103366441345045),(746,1085473624947957913),(754,69825498292253),(755,454914145604149308),(765,103916398542876),(768,69825297104947),(790,106114550341789),(819,11145265870189095924793875049245246209569622900740),(822,1787965338231554052),(823,104465954095207),(824,1805979736741036036),(831,3252489),(832,103364361879589),(834,3219725),(843,572022030372397118),(844,2576145827663652930864909656391686),(849,3350807),(850,3219739),(853,103906801942556),(856,3318049),(857,3350817),(859,3252517),(861,38387305919409498479984711),(868,3285291),(874,31434137529983992158363656),(875,3219773),(882,3350845),(886,4095645589514247020580),(891,486447590608248900),(893,3285329),(896,292768064398008361),(898,968380035106193552),(899,69826907979838),(906,680108420758151238),(908,106115221536912),(915,58337681401428164509810845),(918,16107020328),(932,9408924951217557668000),(1052,1416249784221313715604778705854924835998793734),(1054,109959283810345),(1091,454914145604223049),(1093,109959283810405),(1100,109959283810407),(1101,12349391001),(1106,53332622442525),(1110,900825483422703661),(1114,572010485164728352),(1115,12752191511),(1116,12348547095),(1117,12752191643),(1124,1253479),(1125,534852968530387177594783252633),(1126,101715093749800),(1128,905319193217540233),(1132,85769491161116),(1135,6174507067),(1137,69825766850605),(1140,106115422945430),(1142,140200283406486),(1143,572024229395619902),(1147,72845197015620544632070284),(1148,103366643671197),(1149,531476438915391558),(1151,1085497816954896428),(1153,531476438915391510),(1157,106114550341785),(1158,544994935452770340),(1165,702628069907439644),(1166,725115278295793720),(1167,292768064398032941),(1169,67077793423420),(1173,118209849376921),(1174,554002134774620196),(1175,3984965149814021390372),(1179,6161744002556537618502),(1183,29319144602513640148639764),(1188,3837377677627759034388),(1190,4169450604949156732964),(1192,50583374045252),(1195,14429913254),(1197,508960090381426720),(1198,29319587400940849985724441),(1199,4464404832802060967968),(1201,50583374045204),(1219,869295894159401108),(1220,7248289851),(1221,1157494381520748640),(1222,67076719345693),(1223,6510043165),(1227,67076987985997),(1230,8523579452),(1231,4169450606599229481008),(1233,16107020333),(1234,531472590490353686),(1236,50583239688252),(1241,468430992873725993),(1242,7969822190145161576469),(1243,3837377677628765667349),(1245,121510666272797),(1248,14832058428),(1254,3837377684225969954852),(1257,118761685713049),(1260,2576128491667288936085706539925510),(1263,8523710556),(1264,572019281996062758),(1268,7969822190145295818900),(1272,4686017983609291055126),(1273,21103969179244888091607775611196112962),(1277,14429962424),(1278,67077457846357),(1280,1416251145683230370221536005524320078893662214),(1281,3837287589690481082385),(1282,131949516365865),(1286,9408924951217289167008),(1287,140203706269883),(1288,454910297112125469),(1293,7584178236),(1296,436884899929210900),(1297,106115624018070),(1303,486445941139406916),(1304,4169419070954866581540),(1305,1053962173263904832),(1308,3578920574420452016145),(1309,2576128492272046993798200480104454),(1314,11678310503),(1318,572010484828979259),(1327,3578961117264539361297),(1328,30788003463175),(1336,4685981960310971211824),(1337,141300197539990),(1340,477901681466873179674428276799),(1346,572022031445876783),(1348,572022030372134943),(1350,2474746156930573076588095393259541),(1353,572024230804463647),(1354,7181475900),(1356,544997681681334279),(1359,38387748470109038172119060),(1361,2398346977999235440681),(1362,6510305340),(1374,4464621008333893345312),(1376,1556633),(1377,831929559901807477600748306448),(1379,30788473266183),(1381,572010485097603104),(1383,69825498619964),(1387,5841574154027548064305274052345872),(1392,486445941138989091),(1395,7010591475218560770130),(1398,544987237797502998),(1399,3837377677625947004933),(1408,1947311891209171793384306454347780),(1410,7379557918178389729428),(1413,7181140013),(1417,140200081875097),(1424,508966138500227081),(1444,436893148413927445),(1445,67077793292365),(1446,3914970574576625223016298763223127),(1449,6174711875),(1453,59379802611732),(1456,106115556016156),(1457,69825498415133),(1461,47834460299284),(1464,4464598510128509558820),(1466,292766963879583761),(1467,69826908110910),(1468,4353940568633399615526),(1470,53332018733115),(1472,69826572492892),(1479,69825766891565),(1481,10000039964),(1484,69826572492860),(1490,12752191637),(1494,292768064397901853),(1496,14899929286),(1498,7121298997547969544253),(1499,106115422945446),(1501,508967238280421393),(1504,1144036915731415198),(1507,128657491853432),(1508,1053962173263855674),(1509,6107603004),(1510,436884902144049181),(1511,55531847393340),(1513,986392784616775837),(1515,549494686050910253),(1518,2066220001434055917585),(1519,3578920574420452032529),(1522,3984965149813551734804),(1523,4464598510128509558804),(1524,688323981466889292400577159185),(1526,1148524020469555370),(1528,508963939276062756),(1530,16107110509),(1531,4095645584566042001416),(1532,860244),(1538,16107044969),(1539,59380138156092),(1547,3984965149813551734820),(1548,4464598511229094699049),(1549,130307833036845),(1551,56631627194409),(1552,59380608049219),(1553,118761685459092),(1555,4464566979983315640356),(1560,470474041341535090751305973772),(1572,10000203804)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2296181 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8ee2d1823b0bdd 0x7940fd83070c7e 0x15f4117879b0c16 0x15541a382830262) (w 0x1e43cb803d015e 0x12ac08d41318f32 0x4c40be8369056a 0x1cec1a3820d0506)) (q (w 0x1e642aa80790f0a 0x1e5c01e80af03f6 0x534125875a8237 0x7940be8369056a) (w 0x15543c2873b041a 0x2dc2098c79903f6 0x8be0db81e58b2a 0x12098c7990262))) (q (q (w 0x12ac254836905e2 0x1e43cc81310f0e 0xb6c299413183f6 0x9dc09a842b04e3) (w 0x1e642aa81310506 0x4d2098c48303f6 0x7ec3cc855504e2 0x9c4106853284e3)) (q (w 0x185c125427183f6 0x1d6c1fd87870f36 0x5340c781910956 0x2bc08d813104e2) (w 0x1e5c03c87850e76 0x1e4c3cc8555007a 0xd8c16d82fa807b 0x9fc0c58a0d034e)))) (q (q (q (w 0x1e4a057c07909c2 0x1e6c16d820d11c6 0x138413f818b141a 0xc143c7411b80f2) (w 0x7ec0b8878711de 0xc1c08d83790f26 0x28343cd8617015e 0x17402d827f0316)) (q (w 0xab43c1875b09c2 0x1e6401e82a50552 0xd5a01ec79700f2 0xf43be40af8ad6) (w 0x46e1888408807b 0x4c630c858113f9 0x15344a685d117c9 0xa540d68bf082e3))) (q (q (w 0x1df20c8c093087a 0x13fa125c793036e 0x9c629285210702 0x122c3c9854d0496) (w 0x1cec30b8b4b0c62 0x92e3cc803d0b22 0x1534142c4930581 0xfe43c981790597)) (q (w 0x1e042c882f10646 0xb763cc803d068a 0x5bc02585b91775 0xf2409786af0e5e) (w 0x247c1aa8c0709da 0x98c5e580451436 0xb72022c59105d2 0x1e6c0228783056a))))) (q (q (q (q (w 0x1e43c2875b0496 0x15344964045807a 0xf414a81ad0f26 0x2d6c04982af0f32) (w 0x1e0c2c8849313fa 0xd140228001042e 0x5e41fc404b807a 0x246c3cc412f8646)) (q (w 0x4bc3cd416f807a 0x1e0c10b804b0496 0xd143c080450002 0x46c1fb4045807a) (w 0xc8c0bc842b0ca2 0x124c15781ea8097 0x5bc5f681f90096 0x12e0228b61007a))) (q (q (w 0x46e30e88d913f9 0x236401e412f807a 0x5e40c780fe83d7 0x14157824281ff) (w 0x3fc0bc8b610efa 0x18c42418045025e 0x12c3c0861d03d6 0xc2c266404b8f32)) (q (w 0x1df403481a91546 0x286c26782b10ace 0x18741708b4b1796 0xf403c87850e76) (w 0x12c3c180010eb6 0x1e0c000875b01d2 0x107a025c79b0096 0x29c41be85d700ea)))) (q (q (q (w 0x1bec27686f70b4e 0x18c4177848b0dc2 0x2d2c2c48b9900ca 0xadc0b787930c2e) (w 0x172c02584810f0a 0x280203ac045007a 0x1454f814d051e 0x2d2c3c2873b0eb6)) (q (w 0x1df4097860b150a 0x122c24180750f02 0x162431882af0322 0x2d843c9854d0c2e) (w 0x172c02584810f06 0x3a601e8799008a 0x142c1b1826d0f1d 0x63c27083dd04f2))) (q (q (w 0xabc0b8878701d2 0x1e0409787930b12 0x182c3c18b6100ea 0x1cec022804b0902) (w 0xf42e580790f0a 0x9e41b140458f32 0xd141368b610097 0x1e1439d818f09c2)) (q (w 0x182c02282a500f2 0xf42e584810f06 0x149c3c740758f32 0x1df4156875b00ea) (w 0x3fa03ac0450f32 0x1e602282a505ba 0x1e404cc0990f05 0x1d43cd80450f32)))))) (q (q (q (q (q (w 0x46c022879902ce 0x78c022403d807a 0xf4110878080eb 0x11404c80750eb6) (w 0x297c27b403d8f32 0xe9c0374045954a 0xf601e878c80eb 0x5f203cc60b1509)) (q (w 0x237a04cc1fb0756 0xcfc46640e985ca 0x162424f811081ff 0x2b8420a81ca8223) (w 0x6dc0d286ed037a 0x2c8420f411b8b1a 0x9342ef812f83ba 0xd8c38788810382))) (q (q (w 0x134404c831d176e 0xb6c1be87ef02e6 0x124c24d848b007a 0x15c409a8525010e) (w 0x6dc2ca81bd068e 0x29c22c41679036 0x18c424180050a7a 0x11943f781730c3a)) (q (w 0x34e106819901a6 0x34c01e849f0581 0x15540b385cb0b12 0xd6c56040d3855e) (w 0x8c3bd837906f6 0x83406988810506 0x21e4157855502ce 0x34e2ae899e8047)))) (q (q (q (w 0x216c00080cf0ef5 0x1ee4011885a819f 0x5cc01e40239106 0x33c011880682cf) (w 0x10fc0dc83b48047 0x34a067c4930536 0x14a069c25f0b22 0x3720b7c40f1782)) (q (w 0x60c01e4007800e 0x60e28481b482e7 0x1e7a01fc03f0045 0x8c10f809d0416) (w 0x153429f87b50a62 0xcfc0ca80c0813b 0x696161879e8333 0x119c2608023141e))) (q (q (w 0x118c22887ab072e 0xcfc06082a51256 0x1c5447641a98332 0x119c01181a50712) (w 0x6a43d6860f0f56 0x3a43cf41a5854a 0xcfc06082a50692 0x6a624a84670046)) (q (w 0x1e943d884311421 0xcfc06081a907ba 0x8a0d4c7ad0332 0x6a43d541b591da) (w 0x2d4042845c8353 0x1eac2338023092a 0x3040d281a907d6 0xa82042c199067e))))) (q (q (q (q (w 0x222c3d281a586fa 0xa941f584630f56 0x1ec419f80c10332 0x159c10581248353) (w 0x154c2f3801f0906 0xb84011860f014e 0x49414987a4824b 0x1ec4152873d05c2)) (q (w 0x119c06b81a90f5a 0x304042803d0332 0xd243cf4085867e 0xa942338023010a) (w 0x2163d5833f0182 0x237a06bc2bd0305 0xf4092c79f093e 0xb6c3d082ff05e2))) (q (q (w 0x127c03587b08307 0xf417c80ec8333 0x3b60c182db0332 0x3b435582890249) (w 0xabc3d040ed85b6 0x3b607687aa824b 0x9720c1c0110eb9 0x60c092419985c6)) (q (w 0x4600887a0824b 0x1e820c1c2c51009 0x200a01bc805006e 0x12ba0d4c25b0886) (w 0x106c42941e38382 0x4fa105c7ff03d7 0x4fe14e829f039a 0x172c0fd81831315)))) (q (q (q (w 0x8c0e085588487 0x92e13382cd03b6 0x8c162855503d5 0xf3429c806683d7) (w 0x158c1838bb484c7 0x2fe404f827f0a8e 0x152c06b84e110be 0x157c41380230c16)) (q (w 0x1dcc15a855b10ea 0x27e0f585550ffe 0x144c2d183e70c79 0x68c42f85650c2e) (w 0x209c305854b0a76 0x35e5fc85550abe 0x26d204fc023013e 0x14c0b789630292))) (q (q (w 0x7ec1ee81a1056a 0xf20a4c85f06a6 0x5243b9838507de 0x217c41384ab03f6) (w 0x27c0fd8bf9070e 0x7ac41388750ffe 0x156c2aa854b0abe 0xb5c2508406813f)) (q (w 0x20aa0a4c26f0506 0x76443f416f833e 0xabc0fd84ca833f 0x9b64fd886483b3) (w 0x4e416d80df0079 0x7ec157853307de 0x7ac402816f0956 0x1544602854310b2))))))) (q (q (q (q (q (q (w 0x27c3f6862310ee 0xc9409f40df8046 0x2b3a137c62d030a 0xd8c141828f85c6) (w 0x1784016429b855e 0x2944c38513037e 0xabc137853309fa 0x151c432429d85fe)) (q (w 0xc9c1928359053a 0x9bc299829b060e 0xabc4c7803d05fe 0x8c29d87ed01be) (w 0x21640f5880502de 0x21dc2a88c050a86 0x23e41de40df813e 0xc7415782f10e4e))) (q (q (w 0x258c136426f900a 0x734137803d012e 0x76418e8bb70926 0x20141788859055e) (w 0x150c2a88c0501be 0x37e04f81eb10ee 0x185c136c59513f9 0x28417a82b50132)) (q (w 0x216401182b705ea 0x201443b8551180a 0x27c06f877903d6 0x15441bc8c048133) (w 0x1de40f5880510ee 0x8a050c09f01be 0x2841218149051e 0x21640f5880502de)))) (q (q (q (w 0x1de443b8551180a 0x27c04c87ed01be 0x27c0f5880505fe 0x12ac2b081388133) (w 0x166c3f682e5159e 0x21640b78023093e 0x21dc2a88c050a86 0x1de415a8099007a)) (q (w 0x7ac04f880501be 0x8c1728ace8143 0x90c04c803d10b2 0x21dc2a88c050142) (w 0x8843f64099813e 0x201406f87790132 0x67a04cc1eb013e 0xbac176880507da))) (q (q (w 0x159a04fc09905b6 0x15f431c40a18562 0x52624f863881bf 0x9f40a4859510ed) (w 0x7ac06f85ec83d7 0x26424f845b0a76 0x67c04f83ad0142 0x153c0ca88590132)) (q (w 0x38a04fc099033e 0x352050c02f031a 0xf20cac865049e 0x117c0c4859f1422) (w 0x20ac42c84470862 0x21944e680d4833f 0xbc03b882b033e 0x2c40f4809900fe))))) (q (q (q (q (w 0xd8c1b681ad0652 0x83413c818b052a 0x21dc15887b709c2 0x962017c8591192) (w 0x16245fa83031316 0xf204cc0230afa 0x120c24f8127824e 0x1dc04080990c6e)) (q (w 0xe6c22f818d03d2 0x2c403f856700ba 0xb840ca84471192 0xac41a487ed0c3a) (w 0xbc40281830046 0x20aa04cc87710b2 0x1fb417080990526 0xac4058834900fe))) (q (q (w 0x60c011880510b2 0x97442c4099805e 0x2861ee80a08317 0x2fd44c5845b00e9) (w 0x62c31b857d0b12 0xf43f6849f0c3a 0x26416d82310512 0x60c01180b30ace)) (q (w 0x21dc1588859005e 0x5ba017c0a31192 0x2f5a03ac543013e 0x266249861d05c6) (w 0x6843f382e30c69 0x7ec429859b0b6e 0x1ec204fc6170416 0x73c3f3418b855a)))) (q (q (q (w 0x214c17f82f1007a 0x2b3c429418d8416 0x636105818d03b2 0xb41e783d508a5) (w 0x1f9c17189fd0afa 0x1d241b18301063a 0x17416d81d9055e 0x170c13f818500b6)) (q (w 0x11640b0853d08ca 0x2d8401e8181014e 0xacc0cc898f04ba 0x1022016c8530c76) (w 0xbfc16b88530332 0xca4589898f007a 0xb6159802d0046 0x8a02dc19910a5))) (q (q (w 0x87c011405d857e 0x8fc08b83d682c3 0x45e14480310816 0x20343a5814510a5) (w 0xf4014821f0046 0x8c1678055022e 0x45e02a8029043e 0x18c4175848302b5)) (q (w 0x185c08b857d0c66 0x154014821f0046 0x1eac48e8004822f 0x18d424182cf017a) (w 0xc3431182e10b4a 0xf7c29241458fc2 0x137c237415b87b6 0x118408b8144832b)))))) (q (q (q (q (q (w 0x18ec01486610b96 0x214a08bc33f058a 0x1eaa08bc117171e 0x2a945e784f716ea) (w 0x1d2c1858309152a 0x45c011821f101a 0xd4417088530052 0x87c0b482ab05c2)) (q (w 0x51601481170046 0x5143f082310685 0x8c10f8165007a 0x51601482ab022e) (w 0x45c0b2c3330045 0xc611f803082d3 0xf417583b30f55 0xc421d419980aa))) (q (q (w 0x5a4169819917a6 0xa419f842f0512 0x187417089228063 0x51402a80310fc2) (w 0x112018c85910a6 0x164c2c18aa30b32 0x4b43f0898905c2 0x20343a58029043e)) (q (w 0xc43b681170046 0x21643d582a910a6 0x2a545e784d4808b 0x2884086800f091e) (w 0x2f34183849d01ca 0x58c154880d02be 0x1f82007c49905d6 0xbac24c800f11be)))) (q (q (q (w 0x11401e8029043e 0x1eac42981170046 0xd243f0400f90b2 0x8c2c782b11312) (w 0x3c018876d022e 0xc6486811a801f 0x2164007820910a5 0x11617c803c801f)) (q (w 0xabc0278291053d 0x1bb4189863e821b 0x8a08bc6230c16 0x94401e412d858e) (w 0x1fcc44c801e828b 0x1fec3a188050ffe 0x66600787f882d3 0x2120cfc41b001d))) (q (q (w 0x20f40b740858552 0x6860428a9882df 0x1c02070c2af01c1 0x10cc24241eb8552) (w 0x87e1ee85008413 0xfc2110c5510b51 0x155404e42518aa2 0x9661b784f8813b)) (q (w 0x15ea12ec49b0945 0xaa45d6426f8ab6 0x7e30a801e851f 0x2a026ca610099) (w 0x1614107400b8ab6 0xa4632c8022841f 0x8a149c64b0045 0x16f4011429b88b6))))) (q (q (q (q (w 0xaae2e28022853b 0x8a15ec6490045 0xc8c01142bf8652 0xb362568022858f) (w 0x8a167c33b0045 0xcac01142d78672 0xb7e196802285bb 0x8a179c3370045)) (q (w 0x11dc01142f5866a 0x5e60bc802285f3 0x8a17dc3110045 0x193c01143018ca6) (w 0xc263288022860b 0x8a186c64d0045 0x18ec26c40238caa 0xc8e31d833c8623))) (q (q (w 0xf2193c63b08c9 0x3cc01e40f181e2 0x44e089803c81e7 0xf2077c0ef0079) (w 0x10401e40f581ea 0x29e053803c8083 0xf2052c0a50079 0x60401e42ff85fe)) (q (w 0x5fe0bf803c8303 0xf20c2c1850079 0x5d401e403b8076 0xca6205803c82eb) (w 0xf211fc23f0079 0x5dc01e4187830e 0x8c6118803c82ef 0xf2090c1210079)))) (q (q (q (w 0x48c01e411f823e 0xf608e803c8247 0x64a08ec0fd0851 0xbf403740fd81fa) (w 0xcae0b282d48327 0xe52196c03b0111 0xbe4186846b00ba 0xcc607884c485f3)) (q (w 0x862199c1650609 0x61c131421988da 0xec093426382ee 0x56c5804335814a) (w 0x1634518825115c2 0x155415680b715de 0x122c27f40b7836e 0x145c2ca89df04ba))) (q (q (w 0x20143a1855515de 0x48e01d812282b7 0x149428f801309fd 0x1d0c1c5825d073e) (w 0xdf440285890aa6 0xafc18243378ffe 0x87c0538b048673 0x3b40ec433b8296)) (q (w 0xbfc0ec433d855a 0xa9c15688050687 0x4419e87b68693 0xd0c06043498692) (w 0xfd44dd83490ef2 0x7640e3820c8693 0xd243bc80c1038f 0xcf619e80c08697)))))))) (q (q (q (q (q (q (q (w 0x1edc15381c71009 0x71e1a4834b067a 0x9fc43b8c1f09c1 0x18da153c1a70506) (w 0xb6c15382bf0c2e 0xa942be848306f2 0xcec1de42a78486 0xbfc0be836d04ee)) (q (w 0xa9c0e3417d831e 0xfd44dd42778f6e 0xcee464803e854f 0x28414c8c1f05f1) (w 0xb5c10a806701ba 0x5cc0538305061a 0x2f1c153857710ee 0x60c059802f0676))) (q (q (w 0xfd412187b704ee 0xd1a050c1c7054a 0xb040cc40dd8aaa 0x120c3d087ff0aaa) (w 0x28404282a50afa 0x71e0b0830c8143 0x9de16f82dd00cd 0x1ec43d6801f0f49)) (q (w 0x1de400088048533 0xb761758638854f 0xb9417cc61d0c6d 0x277c18481650fae) (w 0xf5c23d832905ba 0x17841fa857d0906 0x8340ec42dd8aee 0x306a16ec2dd0677)))) (q (q (q (w 0xb7616e83f50aee 0x69a19ec3f507ad 0x26ec1a141a7856a 0xfd460d833a868f) (w 0xd241ea83468693 0xb740e3434787ea 0xd1c0c1434988f6 0xbe21a4c3490697)) (q (w 0x23fc1a3880505d2 0x1fb42be84830692 0x2f1c2bb834b0666 0xbe61fa82430692) (w 0xa21a4c05d0619 0xd2e2be848308e6 0x5841a5837d0051 0xd3e23d830c8697))) (q (q (w 0x5841fa82dd07ae 0x4cc17180e686af 0x186c03886a70c6e 0x12c422585030ce2) (w 0x1d1c40481b3038e 0x5841a488230862 0x22b200ac37f002a 0x15f400a892f068e)) (q (w 0x120c410895112c6 0xb741a488230c1e 0x15a417c834b02c2 0xd5c1ea89bb05fa) (w 0x5617c888b07ea 0xbf40f583470ffd 0xc143d883d7060e 0x58417c83f5007e))))) (q (q (q (q (w 0x17c25881c6807f 0x5841a4885f007e 0xb7400a8853104e 0xfe16b8304802b) (w 0xd1c13082e90c71 0x542be848308da 0x3e202fc33d05fa 0x15f424186390666)) (q (w 0xc02038c2fd02c2 0x9fc1de827705f6 0xcf402f85f100e2 0xd3c00a835302c2) (w 0x277a00ac2dd02c2 0x5600a857d0906 0xa4a02fc37d12a1 0x14c2f7847b0622))) (q (q (w 0x3c40904071802a 0x3e61ed825881cf 0xafa099c1f905a5 0x9e409b8363064e) (w 0x5e41b541b3841a 0xa441824261857e 0x29c14a42938536 0x3440bf83d085bb)) (q (w 0xbe62c284ba81a3 0xb52188c03b00cd 0x49a16ac5fb01de 0x29c08a433d8906) (w 0x4ce17a8132868f 0x2b0216ac2f305a9 0xb843f382f382ca 0xbd619f81150416)))) (q (q (q (w 0x187401d89c1024d 0x1fc3f3806701a2 0x2b04058816505ae 0xbd410583470166) (w 0x1fe19f81150562 0x594068c0e90fcd 0xcfc08a820b1582 0x1fe007807f093e)) (q (w 0x8c4144849f01a1 0xcaa03fc00f00fe 0xb5c09f40d181e2 0x7a40e688d085eb) (w 0x462195c2b11136 0x6fc14a434b87ba 0x18743f38045069f 0xd2c17482b1049e))) (q (q (w 0x214c19f834700fe 0x55c5be8234849f 0x70c0f58a5f03b6 0x2f43a8800f12be) (w 0x1fc174808504b6 0x1ec4127816f10ee 0x126c58581ae82af 0x3c30e86350916)) (q (w 0x6b414a80450fce 0xac4409875102ae 0xcfc1a3807f05d2 0xcfc08a819f0f62) (w 0x53c0e483a8808b 0xd5430d861902c6 0x2a442f8aed0c6a 0xac40b281b508e2)))))) (q (q (q (q (q (w 0xb9c409825b0552 0xcfc105811500fe 0x1ec4022800f093e 0xb9c007849f0186) (w 0x3e43b807f008a 0x268c07080870fcd 0x11600787ff03b2 0xd941b382730855)) (q (w 0x3c1e287fe80ff 0x1ffc022807f026e 0x10242634045801e 0x1fe09b8175030a) (w 0x1ffc07087e7131e 0x43208ac045001e 0xef44d1410d857e 0x4de4c7808702ea))) (q (q (w 0x53e007810d0ffd 0x55e00780e10ffd 0xd9c0ab81370fcd 0x11400787ff06ca) (w 0x16ec4d14137822a 0x101c2f28087030a 0x454022800f0ffe 0x1f9a022c137029e)) (q (w 0x4dc0228087863a 0x832022c00f0ffe 0x3c3ff82ff0bca 0xbfc16d898c822b) (w 0x11417887e70c3a 0x18ca09bc00f0ffe 0xbec1de814f9346 0x53a0abc00f0ffe)))) (q (q (q (w 0x9840ab83010536 0xafc02781cd0856 0x19ba0a7c00f0ffe 0xafc0278301048e) (w 0x214a0abc00f0ffe 0x12c402e885f15da 0xb6c43b814f02ae 0xbc43f3861d041a)) (q (w 0xa7c0548137008a 0x4de00787ff057e 0xbfc09b81cf10a5 0x1ffc02282f10fce) (w 0x9dc1b14045801e 0x171c0778066826f 0xec078803c81df 0xbc40f380ef029f))) (q (q (w 0x28120abc00f0ffe 0x2fa06bc0d70522 0x31412b81310922 0x217c0ef81db12c6) (w 0x21d402789fb0382 0x204c3a88291057e 0x124c022800f0ffe 0x291437680ae817f)) (q (w 0xc1c192870716ee 0x172c42f89fb12ae 0x182c19381a313be 0x214c24980d7017e) (w 0x1ffc40987510f62 0x6b443b8045001e 0x2e92057c8770316 0x2fe00787ff057e))))) (q (q (q (q (w 0xd7c08e80050f61 0x2fc14a82f105fe 0x11405e800f0ffe 0x217a05fc0af10ee) (w 0xb944b187e7069a 0xa54049800f0ffe 0x124c0228327031a 0x2bc05f811510a6)) (q (w 0x2fc08a82951726 0x277c0bc40af815e 0x3c3ff8045015e 0x15142d58514817f) (w 0xbfc5c9834e818b 0x1c6206bc00f0ffe 0xbfc1b1827904e6 0x59c00787ff023b))) (q (q (w 0x35c00787ff015e 0x2240f18a7282c7 0xf6404782ad140a 0x49c01e81ad0f62) (w 0x7ec43b8b93052a 0x3c3ff82ff02ce 0x58c1ac84070076 0x2bc06b800f0ffe)) (q (w 0x62c0634089808a 0x11e4474814d0152 0x1f9c18e838510be 0x2fc2c8820d0586) (w 0x224429849f012e 0x11405781fb10ea 0x11643b800f0ffe 0x1360268a93018d)))) (q (q (q (w 0x185c24384b505f1 0x1ffc15780448113 0xafc3ff4045801e 0xad40f040af801e) (w 0x2fe057800f0ffe 0xad41b2805b0419 0x1ffc148859b0fce 0x1143b980bf001e)) (q (w 0x16c14140af815e 0x166c3f380bf015e 0x1dcc00787ff0522 0x14bc3ff405b808a) (w 0x2be0228773001e 0x126423888b510bd 0xad41b1814d0302 0x1ffc05781a700b6))) (q (q (w 0x4540228773001e 0x3c3ff80af034e 0x2be02d80450ee6 0x21c171818d00b5) (w 0x2fe00787ff015e 0x55c016c02d0fcd 0x1dcc0c080a7017e 0x263c00787ff008a)) (q (w 0x2bc00787ff010e 0x1c6038840e810f 0x1dcc043809f00b5 0xcf44ef405b808a) (w 0x102403389a300f6 0xbfc05382b5160a 0x1143b9800f0ffe 0x109a043c23d00b6))))))) (q (q (q (q (q (q (w 0x1e0c783dd000e 0x21c16383450fcd 0x16c582840910ea 0x1143b980a7056a) (w 0xd9c003800f0ffe 0x1ffc15a82ff031e 0x1143b980a7001e 0x1ec06284e0800f)) (q (w 0x38c0c481270436 0xad417f8295031e 0x1ee0bc824d014e 0xa540d683c303b9) (w 0x21e00787ff056a 0x1c1ac807b0042 0x28140538875049a 0x3c3ff82ff0f62))) (q (q (w 0x21dc02d80450ee6 0x49c0c489e8800f 0x63c2038077007a 0x1c1b1836d014e) (w 0x1143b9818f056a 0x1de00787ff05fe 0x38c0c4808f0241 0x1c1b6807701b2)) (q (w 0x63c15a82ff014e 0x3c3ff80450ee6 0x1f9c1198404800f 0x21d4429849f0586) (w 0x1143b9818f00b6 0x1e003800f0ffe 0x1bc421f8287010d 0x277c27785ff058e)))) (q (q (q (w 0x214c249813113fa 0xd8420887e7014e 0x97c1ae83450546 0x21d440989a301a6) (w 0x1ffc3d88a05000e 0x16c0228773001e 0xb1c025407790ee 0x79c193890b01ee)) (q (w 0xb4025c2b500c6 0x1dcc03b805b000e 0xb600787ff008a 0xb410682a305fd) (w 0x1ffc02d8875000e 0xef41344007801e 0xb62d18338801f 0xc0a022c2c70609))) (q (q (w 0x18cc1e6803b0afa 0xa7415582fb00ce 0x47a02dc3050612 0x19c01d808301b6) (w 0x18e0a5817305ae 0x87a03bc165077d 0x154409a407b85f6 0xd52041c2e910fe)) (q (w 0x840f440878386 0x1edc0b9882b0b62 0x23e003802f100a 0x2f1c14e8c1f0431) (w 0x103c194823f002a 0x90c0b983dd06a6 0x20143db808f0106 0x22a047c007005e))))) (q (q (q (q (w 0x84c1bf861b0c3a 0x1fca045ca2f0c62 0x29c19b809f8696 0xec01940af8332) (w 0x254424181e9024e 0x1fcc1be80d50ff6 0xd2c11880a702e6 0x2fe00380a70332)) (q (w 0x109401a82bd1861 0x85c2068127081e 0xf741a2815304a2 0x8043f98483014e) (w 0x5cc40181a9066e 0x862069c0070b2a 0x54519829d1832 0xd4c2078329047e))) (q (q (w 0x5840f287f307ba 0x1c2ca817301a6 0x1e8405f812b0332 0xc4409340bf811e) (w 0x35e2c4894c81a7 0x36e09982d500cd 0x262401d80d70fb6 0x16241008483024e)) (q (w 0x29c11886810462 0xe2412540d7800e 0x4cc3f18bc90092 0xbec02e812d00ce) (w 0x10420684250962 0x49c4c485df0076 0x155448682010906 0x106118858904ce)))) (q (q (q (w 0x102024c23101b5 0xf7405382310d02 0x2fc0b9805501ae 0xcca020c08f000e) (w 0x305a06bc29b02c2 0x26243ed40db8aaa 0x36e48680d701b6 0x11541d3827d0be5)) (q (w 0x35e0b080d70092 0xb240048741052d 0x39412a81f30396 0x1af43658121010e) (w 0x13441e484830c5e 0x17f41ba8511087e 0xe7c29189b70c0a 0x2f41be83171292))) (q (q (w 0x8c4053855502e6 0x34a004c5930b06 0x16c31a82d70906 0x1f6c059861d05c2) (w 0x36c2be80d70012 0x29c0b08173000e 0x29c11886810462 0x234419680668013)) (q (w 0xbec1e6806f0556 0xd4c2078053002a 0x1040b0800907ba 0x2605f808f02e6) (w 0x144427786b50375 0xe2c009c6f70026 0x154396894d01f6 0xdf41cf85530f46)))))) (q (q (q (q (q (w 0x4c28f4041800e 0xdf42a98be70a4a 0x1bc1e580628027 0xa6414d8305061a) (w 0x26a405980d50906 0x29c06b879f05c2 0x1040b080130afa 0x154c1be825d073e)) (q (w 0x23c05f80070f4a 0x4e004873d0f46 0x1a0448680b30655 0x1060b980a70462) (w 0x541eb829d00dd 0x103c17d812d047e 0x16e0b0835300a6 0xf7402d872d0081))) (q (q (w 0x5cc00380090026 0x21a004c199011e 0x4e17481b704b6 0xd3a020c37d07e5) (w 0x4c07680a70562 0x2fc0478009013a 0x662004c007017a 0x18e2009c009054e)) (q (w 0x15fc281405b8116 0x122c570825d15de 0x18e2aa858900b6 0x8c400283350091) (w 0x18340e88b78810f 0x15542d182cd0bb2 0xc1418d8022811f 0x61c03382d7011e)))) (q (q (q (w 0x120c031808702ee 0x1fc43a1855500b6 0x200c0cc85890ec6 0x23e00480070026) (w 0x64c03782f71465 0x34e09680bf8556 0x1bc17d82cf0601 0x25441be87f306a6)) (q (w 0xf5c14e83490ff6 0x120c194823f002a 0xaac01f40d782c2 0x21c0bb818700ce) (w 0x23c0cc816101ae 0x23e0098009000e 0xca411f807707ad 0x16244c487610462))) (q (q (w 0x23409340778002 0xec0c380770246 0x8c44c487610092 0x71a03bc0010b12) (w 0x155c1a9819305f6 0xd242a4895106fa 0xca411f83d7053a 0x1dc3bb81610906)) (q (w 0x9940eb40778002 0xb841a883550616 0x19c11481330ec2 0x21c0a68177030e) (w 0x1d9439c80770462 0x4c04781990002 0xc203bc0070012 0x15540db85150b2a))))) (q (q (q (q (w 0x1322018c1a91006 0xd4c23685f1049a 0x306414d822f0fe6 0x16542aa81b70332) (w 0x4c03b803102c2 0x40cc4031800e 0x4c0d58030810f 0x1d72009c00700ee)) (q (w 0x2400980318022 0x201401784488013 0xec10a81268027 0x200c14d8033038e) (w 0x1fcc057801f03d2 0x4643fd819907ba 0x1d0c0b980a701aa 0x2142aa80c10462))) (q (q (w 0x1de00480070026 0x2012046c55102a9 0x20403840838106 0x85418f806701c6) (w 0xa74182830d007e 0x5cc194823f178e 0x305c415403f8486 0x1c2ca81b702de)) (q (w 0x2be1ee8238811f 0xfc057808f0331 0x2cc06a80830486 0xa940038173014e) (w 0x2422480770012 0xb6c1a7403f900a 0x1dc15280070682 0xfc00480c1014e)))) (q (q (q (w 0x1e8404287b6807f 0x442004c009007e 0x18403d403f8aaa 0xa6c1cc88ca80c3) (w 0xd4c030806f0556 0xf7401f8803002a 0xddc1be84750fe6 0x1d0c29387fb12a2)) (q (w 0x1c40285550fe2 0x1de0048199093e 0xfac20b84d70a69 0x34c0bd407b80ba) (w 0xd4c05780610826 0x1fcc01f83dd1006 0x1fec4a8837d08ea 0x1fc43a1807700f6))) (q (q (w 0x127c00388050aaa 0x200a03bc0090332 0x66403b8161007e 0x2440287f10e86) (w 0x16245ad4077800e 0x31c054845680f7 0x1fcc1a98053029a 0x1fec3f8874309c6)) (q (w 0xf8c03d880312c6 0x1fc43a184e30fe6 0x5844b187fb00ba 0x127c04b807b1006) (w 0x2403b87630332 0x16241604077800e 0xaac337829a8107 0xc841e6806f00e2))))))))) (q (q (q (q (q (q (q (q (w 0xc32038c2fb063e 0xaac037408f8536 0x34e1a98061043e 0x23c069801f0fe5) (w 0x20c401874300e2 0x15540cc849f0ff6 0x7c0474071900a 0x1c41ee82150fe6)) (q (w 0x200c06087430142 0x66424f87fb0106 0x7e4028555054a 0x5ea038c05f0ff5) (w 0x1fcc1a980af017e 0x1c617d812d00e2 0xd4c0bd816905e9 0x1c4209841709ae))) (q (q (w 0x20143fd860f000e 0x221c3f940719006 0x30400f807107ba 0x127c3fd80830862) (w 0x2403b82a50332 0x11d400388050aaa 0x127c40280070aaa 0x274a00fc0090332)) (q (w 0x2014060801f07d6 0x20a00fc077054a 0x200c0cc8071893e 0x1dc152801f02c2) (w 0x2400388050aaa 0x127c17583a2803f 0xbc24f847480ef 0x1d40034083800e)))) (q (q (q (w 0x15bc14d40758106 0xa2415881650666 0x6ac31a861d0fb6 0x20e175849f0bce) (w 0x23e14d80df0431 0xe241dd82d911ed 0x5ec29488d100ce 0xf3403785a30556)) (q (w 0x143431c857d0b2a 0xd4c030808f0c1a 0x1dc02a808307ba 0xbac24f80750aaa) (w 0x1c0cc801f0012 0x1c03b810a80c3 0x7c004806102c2 0x71414d40618332))) (q (q (w 0x57c01581df0666 0xf1c28187610cfe 0x147430d861d0c32 0x18d431c809b06fe) (w 0x1d942a4896312a2 0x127c2f380010e72 0xc22015c2eb0aaa 0x14c0a6828f060e)) (q (w 0xd4c0b0805d07c6 0xbac24f85e70aae 0x2403b87770ef2 0x6640008061000e) (w 0x584042802b003e 0x18403b87770ef2 0x2400381990002 0x11b4234401f803e))))) (q (q (q (q (w 0x1e8c020813c8057 0x2324047404185d6 0x1043da85e70f4a 0x14e24f82eb000e) (w 0x14c0b080410f69 0x1e840048199000e 0x7c018801f0f6e 0x29c46682948013)) (q (w 0xe2c272851e803f 0x1c2018c54d0b12 0xbb40a440418a9a 0x18611882dc80a7) (w 0x1fa037c02f0ef1 0xbfc08640718566 0x1de004817900eb 0x5e4041c20d0219))) (q (q (w 0x18742ce408f8012 0x23c070809b8fda 0x240bc800710b2 0xbc4169407780ee) (w 0x14241808a8143 0x2be2aa85891246 0x2fe0b38b6106d1 0x1ea069c5550ae1)) (q (w 0x88203dc49f012e 0x2b9a016c179005a 0x183c28b8603055e 0xa4a06bc55510c6) (w 0x12c402e80d71832 0x2415f802d0b2a 0x17603b808f000e 0xa6a016c02d00a9)))) (q (q (q (w 0x174180802d1832 0x1dc0048179057e 0xb6003808f0b2a 0xb402ec0ed0219) (w 0x3012004c00902f2 0x2af2016c0070a9a 0x13dc0b584e70276 0x134433f800b046e)) (q (w 0xd8418785d9078e 0x6845a9821313fa 0xa042c4806f04ba 0x99c2a88493011a) (w 0x124052814e8017 0xbcc3eb40498462 0x2401b87630586 0x124c03540778332))) (q (q (w 0x24003806f00d7 0xcaa046c0770332 0xdf417987db1192 0x2df415880b30542) (w 0xbac024408f8aaa 0x23c39c87610006 0x2c0d58b7d16a6 0x24003808d0926)) (q (w 0x1e7a001c0770332 0x1263ae82f316fa 0x1dc0cc80090006 0x23603580088007) (w 0x2140098199000e 0x2143db800300ee 0x141a001c0770006 0x5fc175848f0bce)))))) (q (q (q (q (q (w 0x8a009c21300d2 0x4c03382d70556 0x13ac5a9825d0166 0x53424984e70962) (w 0x1d8411280d08027 0x42c5be801301fa 0x1c0cc806b0016 0xe03b80030012)) (q (w 0x214037808d0331 0xe00380770006 0x66400180490f41 0x56428340038012) (w 0x257403d825d089e 0x5742758213012e 0x3040cc800b8932 0x243f88037100a))) (q (q (w 0x4e0038003017a 0x13ac10980f9145d 0x21c009402386c2 0xe00180110006) (w 0x165417684990c71 0xb7c00782768027 0x3b41488378801f 0x1c60f80030f6a)) (q (w 0x1ae053834e8093 0x6fc00f407785fe 0x4c0768003067e 0xebc042c009000e) (w 0x2432024c0070092 0x17541b340878b2a 0x7a007c00f06ca 0x9da00fc33f05fe)))) (q (q (q (w 0x2361b2836d030a 0x1d2047c29100e9 0x1eaa009c2910026 0x14fc09280b3850a) (w 0x12400987b50b1a 0x240ff80070006 0x9ba009c007183e 0x1262aa85950236)) (q (w 0x172068c00f0eb9 0x2334165405d8522 0xb2c3d540d7867e 0x1743da8085024a) (w 0x2400387b70b2a 0x2643f6405d8006 0x2164148829b008a 0x1c00980030012))) (q (q (w 0x1264061408590fe 0xa6c022807505da 0x2400980030522 0x1aa022c08500aa) (w 0x1ae00182ff056a 0xbfc1578c49069d 0x24151800300eb 0xa143b64085808a)) (q (w 0xa942a8858d00d6 0x4c0228049055a 0x17404280070012 0x4e00480450546) (w 0x232022cb6100e1 0x1265b082910506 0x2ca02ecc2100b5 0x1ae01687b50b12))))) (q (q (q (q (w 0xcfc00381fd0092 0x24009806f0006 0x2161be80ce80e3 0x236001808f0215) (w 0x23e01d821b026d 0x23c09384830c61 0x1840c081ad125a 0x23e10682b5014e)) (q (w 0x1bc2aa805b0ed9 0x1db202dc7650b12 0x1624047805b0926 0xcfc0388555011a) (w 0x4c0378003000e 0xa44068405b8012 0x1c619f81fd041a 0x1d743d5858901ad))) (q (q (w 0x1c00180710f6a 0x1c6004801300de 0xe8a007c291001d 0x12c3f0408f85ca) (w 0x42c2c48285011e 0x126410682b5001e 0x20a007c06f0aaa 0xfc3b6404b8522)) (q (w 0x1d9439c804b0eee 0x1bc02d8071001e 0xc00980070012 0x1ac0928048801f) (w 0x4943db8013000e 0x24001800f017a 0x1ed402087aa807f 0xfc05e81250096)))) (q (q (q (w 0xc00980070f6e 0x12c43f403f801e 0x2162020c0030026 0x2843f6861d00ca) (w 0x12615f804f02a2 0x73438c81850365 0x12415f82af009e 0xc0098009000e)) (q (w 0x2192020c0410b96 0xa7c42c80b9070a 0xc02082bf055e 0x124c02e4041801e) (w 0x15fc1ce82588093 0x125c0d683a503a6 0x13c02b82950382 0x16241b082bf055e))) (q (q (w 0x1240528555055a 0x83419f808d0b12 0x1c2aa80030026 0x3c0048041007e) (w 0x12e025810a80af 0x1a9401c80eb0211 0x164c210870f0d0a 0x28e406381010046)) (q (w 0x12640748095127e 0xab4201815d114a 0x256c01140398aaa 0x254025858900f6) (w 0x155402b849902ba 0x3c01f8041055a 0x1c00480030026 0x262d785748007))))))) (q (q (q (q (q (q (w 0xc16280751009 0x4e17688e2801f 0x3e00780070006 0x6b40db81250529) (w 0x185c13680068047 0x1060cc803f8006 0x1eaa025c0a70ed9 0xb8c1a040579366)) (q (w 0x9fc1b1831d0fc2 0xad40c0805709c2 0x1c5fc876d0f56 0x3c01f804105fe) (w 0xe440a3800c80af 0x1bc425c819509ba 0x134427789f30df2 0x121c24b81bd0a4a))) (q (q (w 0x20343d589df055a 0x185c2ca860b17f2 0x1c00780870006 0x15c05e80a50046) (w 0x1c01f804105fe 0x1a006c0030bca 0x152011c003171e 0x462006c00f001a)) (q (w 0x34c01fc3dd014e 0x60c003819f0f42 0x1e82020c00d0006 0x66202bc555013a) (w 0x4ac02087f3182e 0x60c2da80570046 0x1c2ca800d0006 0x1c2cd809a8083)))) (q (q (q (w 0x3415a81fb02fa 0x15e020877910b2 0x7ec15a801302f9 0x1c001800d0082) (w 0x341a1804080b7 0x15c02d875d01a6 0x56c0084041800e 0x10400180070002)) (q (w 0x4c00683430332 0x60858003000e 0x2da006c5ad04a5 0x340034011803a) (w 0xc00785cb005a 0x6b400f400d8002 0x1e82009cc1706e6 0x81c062401f8046))) (q (q (w 0x3c00380011246 0xa2011c0030c2e 0x10630b89fd064e 0x185c0008923000d) (w 0xbb403b40578006 0x15e00f82b500ae 0x16fc320806907d1 0x7a02dc307062a)) (q (w 0x2040cb405d855e 0x2ec0e6836300ce 0xe4c5db831d11d2 0x59c07687a507c6) (w 0x248c171879f00a6 0xc41bb80230c2e 0x1cf44ef849b0916 0x15c3d5875d00ba))))) (q (q (q (q (w 0x16340078041003e 0xc00085cb000e 0x1a4054837080d7 0x1c3c1c7841f134a) (w 0x177c53884d10df2 0x16c1b1824d0782 0x10f402e806b0f5a 0xc43cf8023001a)) (q (w 0x59c245849b05c6 0x1d7402989df1246 0x1e8c39e80ed0f56 0x182c003858d0082) (w 0x400785cb005a 0x15c00f80030c2e 0x126c018875c8047 0x1e8c1be80130916))) (q (q (w 0x8c4ef87ab0e7a 0xb4003858d003e 0xc000800f0b96 0x7e61187fa8027) (w 0xf2424580f10fc1 0xd410881f70d96 0x29c0b98121024e 0xbb416d848304be)) (q (w 0x2b84610834105c6 0x3740db83e1037a 0xb40208013001a 0x172c003858d001e) (w 0x4ba011c0030002 0x13cc35e870f0396 0xebc12f876d0916 0x6dc1f08ae11842)))) (q (q (q (w 0x4c006835d01ba 0x1634007802d0082 0xc00085cb000e 0x440ed400d8046) (w 0x97c0db82ad00fa 0x172c01680131842 0x1c000858d001e 0x1db460b800c8023)) (q (w 0x163402080230022 0xc00785cb005a 0x1c00981b70002 0x1e82006c02f0003) (w 0x692007c003033e 0xc1c38340118aa6 0x12e44f880a91446 0x443d2822b0f5a))) (q (q (w 0xc305800701fe 0x13a009c00f0f6e 0x16cc0e084f70492 0x12f435d856d0a5a) (w 0x160c2c9808905f2 0x1c286853f13fa 0x124c00186170c16 0x1072011c73d0f46)) (q (w 0xb64fd8bb1060e 0xbe425c87ad0726 0x8c4fe85830b26 0x4c09280110f4a) (w 0x124c00787a30e7a 0x185c3db860b000e 0xabc474400f8006 0x24340f789e08027)))))) (q (q (q (q (q (w 0x1c2aa80030b56 0xc4c2d98b768047 0xe341dc402f8c16 0x134428183770df2) (w 0x9ac22287f309fe 0x160c2c98aef09c6 0x258c4ef810b0ff6 0x182c003855500f6)) (q (w 0x25c0cf87430fe2 0x1e840cc849f0006 0xd600185b5033e 0x113c28184d103d9) (w 0xdf404f404192c6 0x10c45b5843f0126 0x127c00385270ff6 0x664001819f006a))) (q (q (w 0x14e19d87b4806b 0x1202bc33b00a9 0x1a02dc31d06b6 0x127c02ec0031702) (w 0x15e01a800100ae 0x2a4009406b8f56 0x163c4ef876d020a 0x1c49182e50fc2)) (q (w 0x7ec42b80030c2e 0x50402b80350052 0x248c17287e10046 0x215c000800700d6) (w 0xa430b81fb0b1e 0x4e0018057006a 0x1db4116847f0fc1 0x7ec2c78013055a)))) (q (q (q (w 0x15c01a80010052 0x5c0ce401380d6 0x15fc37b85a70aea 0x1b8435b84ed0a1e) (w 0x308400080030dbe 0x92414f4017800e 0x13409480a90d32 0x67c0008a61153e)) (q (w 0x162461086170026 0x1c2a6860b150a 0xabc0c8875d0006 0x126c00b82ef0462) (w 0x15342c489df0916 0x1c49180010026 0x5e001819f0c2e 0x1e9409083dd13d1))) (q (q (w 0x5c46680a702e2 0xc0cf89df0906 0x400981670462 0x101a00bc0070b12) (w 0x4c0b38001066a 0x162400189df0906 0xa94118811d000e 0x4c0b38001002e)) (q (w 0x67c3d0800100a6 0x185c02640178006 0x7c427640358c16 0x400180070d92) (w 0x1382026c0010846 0x2d8405381270076 0x4c0b3800100a7 0x16244ef84830046))))) (q (q (q (q (w 0x32400380170006 0x2b84241848b009a 0x162449189df1842 0x265c0098167033e) (w 0x185c00380170aaa 0x8ec5bb40578006 0xa0c0fd80bf060e 0x182c0028055002a)) (q (w 0x5c00981670002 0x15200ac0570006 0x54035c2b50272 0x4009816700ae) (w 0x40fd827a802b 0x154038c01302ce 0x2aa00ac01500ae 0x2a7c01a80cd004a))) (q (q (w 0x5342458031087a 0x162405781b10116 0x4031892300f2 0x9743118aef0026) (w 0x182c06087d70e86 0x1c00b85550b6a 0xc0cf80150fe2 0xd4c23682628063)) (q (w 0x10cc54f84f0806b 0x7140cd8a8d00da 0x188c00385550c16 0x6c5ee40578006) (w 0x180426184bf07fe 0x2f2c21986090572 0x147402b85030cda 0x160c01a850d0a0a)))) (q (q (q (w 0x1f5c31180010afa 0x514114803100aa 0x53429587f30026 0x15543058aef04ba) (w 0x1fc43a185b50182 0xc0cf8007002e 0x12dc0154035802a 0x941ff402b839a)) (q (w 0x10f43368a9f019a 0x2b84015850d0a3e 0x14ac3f9803513be 0x2bbc0a681450452) (w 0x1fc43a1801304ba 0x16d430580c10fae 0x15400380170aaa 0x54001819f0062))) (q (q (w 0x23ec03689d8806b 0x15e43fd81c10712 0x182c23684fd09d2 0x32a031c7430fe2) (w 0xffc00d80250daa 0xae430084c3097e 0x26dc281866d0c12 0x45c031804100ae)) (q (w 0x14143f985190a3a 0x84c4ce84e307ae 0x120c11f83290c62 0xc402a8035000a) (w 0x4c3eb862304ba 0x2bbc0cf87430fe2 0x5c2aa860b0182 0xc00a85b5000e)))))))) (q (q (q (q (q (w 0x2b84245804c8037 0x1554491858913be 0x1c001825d0c2e 0x44c19782d0804b) (w 0x9d40fc85fb0446 0x6c15b802500aa 0xc0cf80170fe2 0x40098145002a)) (q (w 0xf5c07a82408063 0x61c01882f705fa 0x9402a80010bf6 0x5c3f8801b056e) (w 0x54001819f0026 0x17ec05280e6804b 0xca419883d68063 0x42fd8031047e))) (q (q (w 0x6e01280130036 0x6e428d851d0515 0xfc01981e8804b 0x411881270076) (w 0x4c00d8173014e 0x1fec02f87f28067 0x160c4cb80d500c6 0x4c053858900aa)) (q (w 0x185c01281170036 0x67c00a87f10e86 0x1c00b85550006 0x10d43338040806b) (w 0x28cc01a850d0a82 0xcc241823f0652 0x1fc42aa8013004a 0x265c00d80bd0e86)))) (q (q (q (w 0x160c30b860b002e 0xc0cf87d7000e 0x14742824025802a 0x28ca019c5550372) (w 0xc411f83290662 0x4c000823102e6 0xc0cf80250036 0xac40304025802a)) (q (w 0x1d0c1388001035a 0x277c2458617132e 0x9400380030aaa 0x6c00a8017033e) (w 0xc8a00bc0030026 0x2440a181cd01e2 0x2c4560889b1192 0x6c00b82a5014e))) (q (q (w 0x560098003002a 0x5e0cc8b6101cd 0x163a00dc0150f55 0x120c01489df03f6) (w 0x6640b38003000a 0x9600d8013002a 0x120c00bc205002d 0x94038858f13be)) (q (w 0x6640b380030002 0x14a012c013002a 0x163c4ef80230906 0x400185b700d6) (w 0x4c00a819902ce 0x42a009c0250036 0x2014000833b1732 0xb940018007033e))))) (q (q (q (q (w 0xa3200ac0130fda 0x400380431702 0x67c0098805093e 0x22ea00ac0150006) (w 0x49c090803b080e 0x59c1578b611892 0x67c40280010906 0x5600a80130006)) (q (w 0x419d8bf50c61 0xc30b819f100a 0x3ba00ac0150026 0x216200dcb6103ce) (w 0x5b2009c013002a 0x1ac425a8acb00e6 0x67c37086e309da 0x5600984930006))) (q (q (w 0x2d2425a8a030a0d 0x8e00980030206 0x6b40b68c271585 0x13bc11386b30e1a) (w 0x1a5c034803b020e 0x6041b18307080e 0x19405e819f0002 0x124c2c2800716a6)) (q (w 0x4c001860b0c2e 0x8ac3ed40258566 0xc741d840318fc6 0xb940088031006b) (w 0xa0c1598b4d004a 0x160c2be8001064e 0x18d416d89df0b26 0x1c00986170926)))) (q (w 0x46001800d0c16 0xb6c008837900a9 0x1c00680650c6a 0x4c24980030c2e) (w 0x1b 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,45),(1,126),(2,8117405149934025383977),(3,100),(4,38387896264766051968630826),(5,250093207523016231182217224217),(6,12953264213),(7,61579161411624),(9,96),(10,784886024577439684347375616024),(11,8117409653529088720924),(13,869297542083739676),(15,7969858215093553774656),(17,1248986028122794960451607752676973169757888533),(19,67959357408044335892045904457857572870),(20,2097236),(21,132504641462374),(22,968382783884877942),(23,572023680042229807),(25,2454441463498929568269321015435270),(26,869297544232116268),(27,105559626350620),(28,20106845316215669050781219474737668116),(29,79724055724060),(30,6936696432327499284508),(34,1153027617746944028),(36,267426484283631318523477065756),(37,81919253643288),(39,12953567398),(41,66498041242677116360032284),(44,11053855106089089313367112962828099748412992462854),(45,77681601346932098322079785),(46,925788),(50,549501283724959829),(51,11678236816),(55,8053424152),(63,9445602263833814335516),(66,257522057127355562970262609926),(68,21103888034749379292681151760153722886),(74,2066220001434324377605),(86,53331481927712),(96,105563317805113),(103,257522057127355560221483540486),(121,14698111004),(131,15053092658833045274690),(135,66526091091993),(139,314473343821718442855994040356),(159,855785095075856486),(160,869297542688194604),(183,13422633001),(186,106113677910044),(192,106113677860892),(194,106113677795356),(204,1572948),(207,1040449),(230,11745419366),(234,413801969477331233936671420349051073331208),(250,7120911617602210791441),(257,591806674035692040015498543148),(260,53332421550148),(263,970583378696047932070993559558),(265,7181475932),(270,130303202009132),(275,8707709976288884260908),(321,132504104607788),(339,105563317796949),(380,1416263397510136817633414597568765735285047302),(396,257520848016937885620599201809),(403,141303351337057),(422,14429987003),(464,21103887997606946652363135228766781446),(513,53331682893849),(514,869297543158374444),(515,12953575568),(528,12396716465226405969936),(574,596743925312056704695478091820),(580,572010485097168925),(616,1769972933713297474),(625,250091696365773243590698541062),(630,1806001730732261442),(635,262470491963644309505084358662),(637,158470228893074475671022075910),(638,1085496717242605670),(641,32039854976030798694629380),(675,69825498636350),(706,4686022498754461663263),(709,1085498366510047334),(730,105563317854232),(843,572022030372397118),(849,3350807),(857,3350817),(861,38387305919409498479984711),(875,3219773),(882,3350845),(898,968380035106193552),(899,69826907979838),(908,106115221536912),(1052,1416249784221313715604778705854924835998793734),(1115,12752191511),(1116,12348547095),(1147,72845197015620544632070284),(1151,1085497816954896428),(1153,531476438915391510),(1179,6161744002556537618502),(1195,14429913254),(1201,50583374045204),(1223,6510043165),(1263,8523710556),(1277,14429962424),(1309,2576128492272046993798200480104454),(1314,11678310503),(1318,572010484828979259),(1340,477901681466873179674428276799),(1348,572022030372134943),(1354,7181475900),(1379,30788473266183),(1387,5841574154027548064305274052345872),(1446,3914970574576625223016298763223127),(1449,6174711875),(1456,106115556016156),(1457,69825498415133),(1467,69826908110910),(1519,3578920574420452032529),(1524,688323981466889292400577159185),(1531,4095645584566042001416),(1532,860244),(1572,10000203804)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2296181 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x4c0038065001d 0x7a007c0030c2e 0x12e405187fb08c6 0x164c04282f90fe6) (w 0x1942aa89df0b06 0x1fc43a188050c16 0x185c0cf8007001a 0x3c00984930006)) (q (w 0x4625a820e801b 0x162c27e803b0405 0x914522831d080e 0xa0c5b0895713f6) (w 0x151c45c8902803f 0x7c43286130972 0xabc00080130006 0x138c2be882b003f))) (q (q (w 0x67c00380010092 0x1d5c40c800f0926 0xc193800d0ef2 0x61401e40258026) (w 0x87401580f30e32 0x2d8414a801f11fe 0x3c2a1816f0002 0x9462482af000e)) (q (w 0x7e0098003064e 0x2d8400f82af00fd 0xd343f6401f8002 0x124c4b1886505ca) (w 0x1de4009801f012e 0xc30b8635001a 0x20e200fc0130926 0x4177811703ea)))) (q (q (q (w 0x161400a8635033e 0x160c04280cf0a3a 0x1942aa89df0b26 0x3c5a987390c2e) (w 0x4c24980070c16 0x108456b40158006 0x13c49b81cc804b 0x9403484070e0a)) (q (w 0x1aec3b78015054a 0x1464359870f0972 0x33c08384d105f2 0x67c39c83a1010a) (w 0x277c2c9858300ca 0x124c2c28b530aaa 0x182c003800f0c2e 0xbba00ac0130006))) (q (q (w 0x41c51d86e5022e 0xcc04482f90632 0x1940cf8001010a 0x164c2c186170c6a) (w 0x182c5a9855513be 0x4c24980070006 0x1342012c00f055a 0x75428e86d10412)) (q (w 0x74023805103be 0x5415680250032 0x185c31a8065033e 0x15544ef85930b06) (w 0x1c001800f16a6 0x1dba00ac0130926 0x21417c84b9069a 0x160c03287390ec2))))) (q (q (q (q (w 0xb945a989df0b26 0x1c2aa8635002a 0x185c249860b001e 0x2a00cc0130006) (w 0x2d4c00a8019055a 0x4c2498007003e 0x2a00ac00d001e 0xdc3f885b50182)) (q (w 0x1c0068015054e 0x3c001819f0026 0x36000806e8017 0x1b8436b801109d9) (w 0x277c10982ef0b26 0x182c00080070c6a 0x3e00186170026 0x41c5fb8389004d))) (q (q (w 0x3642418021005a 0x1a5c5bb804b00a6 0x208423e81ad0e0e 0xec42788f7016a) (w 0xc1c1928407149a 0x1554193828306c6 0x185c3f0800d0c16 0x1140c082b30282)) (q (w 0x1c3a5876d0f56 0x2d8400580130006 0x2b451d40118002 0x2ddc38384fb0b5e) (w 0x23dc410802f1512 0xc1c20380690076 0x34193828306c6 0x2c009874b0fc2)))) (q (q (q (w 0x443088b61067e 0x101402282b30006 0x2c3b680010302 0x5c0c2801a801b) (w 0x2dda008c00b0002 0x2a542d780090576 0xc30b860b0b06 0x2f7a004c0070a1a)) (q (w 0x8a400484f7116e 0x6145448067027e 0x1402d87e102ea 0x120c24384970022) (w 0x4c156874b017a 0xa4001860b001a 0x89a002c00b055e 0x45c38281ad0076))) (q (q (w 0x45b080030452 0x13dc3518be88013 0x161410982ad020e 0x4c30b86310b26) (w 0x4600380030c16 0x4425a8a790d2d 0x2d342be884f0012 0xa0c0028631001e)) (q (w 0xcfc01482af064e 0x1d2c30b800116c2 0x2c3d582ad17f2 0xc305800d0026) (w 0x260058858800b 0x664005880d000a 0x16401140058016 0x12242c285030362)))))) (q (q (q (w 0xe404a84eb158e 0x185c005800102ba 0x2d8c2aa849900ba 0x4c00180050c16) (w 0x277c10983df000e 0x4c00284990806 0x2c3d580070006 0x1e005876d021e)) (q (w 0x16002898f0025 0xa0c00280350fc1 0x40018029064e 0x1c00581990026) (w 0xe0cf80028003 0x2c001880d0001 0x12 0x0))) (w 0x0 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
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
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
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
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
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
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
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
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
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
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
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
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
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
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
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
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h44 h58 h62 h64 h73 h84 h90 h91 h122 h123 h188
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u73 (R u65 Z21 65) 73)
  have u67 := (R u73 (R u65 Z25 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u7 := Z300
  have u71 := Z301
  have u9 := (R u73 Z387 73)
  have u26 := (R u90 Z1288 90)
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2296181 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4074,(R u1 Z6 1),(R u1 Z6 1)⟩,(R (R Z1075 u69 69) u81 81),(R u37 (R u7 Z1973 7) 37),(R u57 Z2925 57)⟩,⟨⟨(R u71 Z366 71),Z4164,(R u71 Z366 71),(R u71 Z366 71)⟩,(R Z1229 u84 84),(R (R Z2325 u105 105) u125 125),Z3359⟩,⟨Z661,Z1540,Z2482,Z3661⟩,⟨Z796,Z1732,(R u62 Z2755 62),Z3964⟩⟩,⟨⟨⟨Z141,(R Z4105 u106 106),Z141,Z141⟩,Z1124,Z2034,(R u57 Z3117 57)⟩,⟨(R u73 Z467 73),(R (R u91 (R Z1391 u89 89) 91) u123 123),(R u62 Z2349 62),Z3427⟩,⟨Z701,Z1582,(R (R Z2563 u58 58) u178 178),Z3756⟩,⟨(R u1 Z821 1),Z1831,(R (R Z2804 u114 114) u126 126),(R Z3984 u84 84)⟩⟩,⟨⟨⟨Z293,Z4123,Z293,Z293⟩,(R u71 Z1169 71),(R (R (R Z2140 u44 44) u58 58) u170 170),(R (R Z3234 u64 64) u191 191)⟩,⟨Z548,Z1453,Z2395,Z3505⟩,⟨(R u71 Z739 71),Z1607,Z2650,Z3907⟩,⟨Z917,(R u37 Z1873 37),Z2837,Z4005⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4142,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1196,Z2256,(R (R Z3312 u124 124) u126 126)⟩,⟨Z597,(R u62 Z1504 62),Z2444,Z3602⟩,⟨Z773,Z1652,Z2679,Z3944⟩,⟨(R Z995 u148 148),(R u37 Z1910 37),Z2887,(R Z4056 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4079,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1089,(R u101 (R u71 Z1999 71) 101),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨Z386,(R u122 (R u90 Z1327 90) 122),Z2333,Z3382⟩,⟨(R Z674 u142 142),Z1555,Z2486,Z3668⟩,⟨Z800,Z1765,(R u62 Z2764 62),Z3969⟩⟩,⟨⟨⟨Z161,Z4110,Z161,Z161⟩,Z1129,Z2054,(R u62 Z3166 62)⟩,⟨Z493,Z1412,(R (R Z2376 u106 106) u126 126),Z3449⟩,⟨Z705,(R u91 Z1586 91),(R Z2615 u179 179),Z3816⟩,⟨(R u1 Z830 1),(R (R Z1843 u44 44) u164 164),Z2810,(R Z3989 u84 84)⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z4127 u124 124),(R u7 Z304 7),(R u7 Z304 7)⟩,(R u71 Z1175 71),(R (R Z2191 u44 44) u171 171),Z3247⟩,⟨(R (R Z570 u44 44) u140 140),(R Z1472 u157 157),Z2406,Z3522⟩,⟨(R u71 Z749 71),Z1614,Z2655,Z3918⟩,⟨(R Z942 u27 27),(R u37 (R Z1888 u5 5) 37),Z2850,Z4009⟩⟩,⟨⟨⟨Z334,(R Z4147 u114 114),Z334,Z334⟩,Z1201,(R (R Z2273 u106 106) u124 124),Z3318⟩,⟨(R (R Z621 u5 5) u9 9),(R u62 Z1515 62),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3609⟩,⟨Z777,Z1656,Z2700,Z3949⟩,⟨Z1028,(R u101 Z1932 101),Z2906,Z4060⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4089,(R u1 Z41 1),(R u1 Z41 1)⟩,(R Z1099 u150 150),Z2025,(R u57 Z3010 57)⟩,⟨(R (R (R u73 Z436 73) u89 89) u105 105),(R u122 (R u90 Z1333 90) 122),Z2340,Z3388⟩,⟨Z679,Z1563,(R u57 Z2497 57),Z3691⟩,⟨Z804,Z1791,(R u62 Z2768 62),Z3973⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u84 84),(R Z4115 u106 106),(R (R (R Z188 u66 66) u67 67) u84 84),(R (R (R Z188 u66 66) u67 67) u84 84)⟩,(R u7 Z1139 7),(R u57 Z2067 57),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190)⟩,⟨(R u91 (R u73 Z522 73) 91),(R u91 (R u90 Z1423 90) 91),Z2382,Z3473⟩,⟨(R u7 Z714 7),(R u91 Z1591 91),Z2639,Z3825⟩,⟨Z868,Z1854,Z2821,(R (R Z3993 u84 84) u114 114)⟩⟩,⟨⟨⟨(R u7 Z312 7),(R Z4133 u106 106),(R u7 Z312 7),(R u7 Z312 7)⟩,Z1184,Z2201,(R (R Z3260 u123 123) u125 125)⟩,⟨Z579,(R Z1494 u89 89),Z2418,Z3546⟩,⟨Z762,(R (R Z1629 u64 64) u160 160),Z2660,(R Z3927 u114 114)⟩,⟨Z971,(R u101 Z1895 101),Z2869,Z4013⟩⟩,⟨⟨⟨(R u7 Z342 7),Z4152,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1206,(R u37 Z2281 37),Z3323⟩,⟨(R u73 Z631 73),(R u90 Z1527 90),Z2464,Z3632⟩,⟨Z782,(R u37 (R u1 Z1672 1) 37),(R u37 Z2712 37),Z3953⟩,⟨(R Z1044 u5 5),(R u101 Z1937 101),Z2910,Z4065⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4097 u124 124),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1108,Z2029,(R u62 (R u57 Z3110 57) 62)⟩,⟨Z455,(R u91 Z1384 91),(R u62 Z2345 62),Z3417⟩,⟨Z689,(R Z1578 u27 27),Z2547,Z3746⟩,⟨Z810,(R (R Z1817 u67 67) u97 97),Z2776,(R Z3977 u124 124)⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4119,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u7 Z1149 7),Z2124,(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190)⟩,⟨(R u91 (R u73 Z535 73) 91),Z1448,Z2388,Z3495⟩,⟨(R u7 Z723 7),(R u91 Z1597 91),(R (R Z2646 u113 113) u123 123),Z3895⟩,⟨Z880,Z1865,Z2832,(R Z3998 u84 84)⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),(R (R Z4137 u106 106) u124 124),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1191,(R (R Z2220 u105 105) u123 123),Z3299⟩,⟨Z593,(R (R Z1499 u89 89) u125 125),Z2434,Z3559⟩,⟨Z769,Z1641,Z2664,Z3937⟩,⟨(R Z991 u148 148),Z1905,(R (R Z2881 u64 64) u184 184),Z4051⟩⟩,⟨⟨⟨(R u71 Z362 71),(R Z4157 u114 114),(R u71 Z362 71),(R u71 Z362 71)⟩,Z1222,(R Z2299 u173 173),Z3328⟩,⟨(R u73 Z644 73),(R u90 Z1532 90),Z2473,Z3644⟩,⟨Z790,Z1723,(R u101 Z2742 101),(R Z3957 u124 124)⟩,⟨Z1051,Z1957,(R u57 Z2921 57),(R Z4070 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4075,(R u1 Z7 1),(R u1 Z7 1)⟩,Z1076,(R u37 (R u7 Z1974 7) 37),(R u57 Z2926 57)⟩,⟨⟨(R u71 Z367 71),(R Z4166 u124 124),(R u71 Z367 71),(R u71 Z367 71)⟩,(R Z1231 u84 84),Z2329,Z3372⟩,⟨Z664,(R u90 Z1543 90),Z2483,Z3663⟩,⟨Z797,Z1734,(R u62 Z2758 62),Z3965⟩⟩,⟨⟨⟨Z155,Z4106,Z155,Z155⟩,Z1126,Z2035,(R u57 Z3118 57)⟩,⟨(R u90 (R u73 Z469 73) 90),(R (R u91 (R Z1393 u89 89) 91) u123 123),Z2351,Z3430⟩,⟨Z702,Z1583,(R (R Z2565 u58 58) u178 178),Z3757⟩,⟨(R u1 Z823 1),Z1834,Z2806,(R Z3985 u84 84)⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z4124,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,(R u71 Z1171 71),(R (R (R Z2141 u44 44) u58 58) u170 170),(R (R Z3235 u64 64) u191 191)⟩,⟨Z551,(R Z1469 u157 157),Z2398,Z3506⟩,⟨(R u71 Z745 71),Z1608,Z2651,Z3909⟩,⟨Z918,(R u37 Z1879 37),Z2839,Z4006⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4143,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1197,Z2258,(R (R Z3313 u124 124) u126 126)⟩,⟨Z598,(R u62 Z1509 62),Z2450,Z3603⟩,⟨Z774,Z1653,(R (R (R Z2695 u84 84) u114 114) u124 124),Z3945⟩,⟨(R Z996 u148 148),(R u37 Z1911 37),Z2895,Z4057⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4082,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1091,(R u101 (R u71 Z2000 71) 101),(R u57 Z3000 57)⟩,⟨(R u73 (R u65 Z415 65) 73),(R u90 Z1328 90),(R u62 Z2335 62),Z3384⟩,⟨(R Z675 u142 142),Z1556,Z2487,Z3670⟩,⟨Z801,Z1773,Z2765,Z3970⟩⟩,⟨⟨⟨Z163,(R Z4111 u124 124),Z163,Z163⟩,(R u7 Z1132 7),Z2055,(R u62 Z3167 62)⟩,⟨Z500,Z1413,(R (R Z2378 u106 106) u126 126),Z3469⟩,⟨(R u7 Z707 7),Z1588,(R Z2616 u179 179),Z3820⟩,⟨(R Z833 u145 145),(R (R Z1844 u44 44) u164 164),Z2811,(R (R Z3990 u84 84) u106 106)⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4130,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1177,(R (R Z2193 u44 44) u171 171),Z3257⟩,⟨(R (R Z571 u44 44) u140 140),(R Z1473 u157 157),Z2408,Z3524⟩,⟨(R u71 Z751 71),Z1620,Z2656,(R Z3921 u106 106)⟩,⟨(R Z943 u27 27),(R u101 Z1889 101),Z2859,Z4010⟩⟩,⟨⟨⟨(R u7 Z339 7),Z4148,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1202,(R (R Z2275 u106 106) u124 124),Z3319⟩,⟨(R (R Z625 u5 5) u9 9),(R u62 Z1516 62),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3610⟩,⟨Z778,Z1657,(R u37 Z2703 37),Z3950⟩,⟨Z1032,(R u101 Z1933 101),Z2907,Z4061⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R Z4091 u114 114),(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1100 u150 150),Z2026,(R u57 Z3011 57)⟩,⟨Z440,(R u122 (R u90 Z1334 90) 122),(R u62 Z2341 62),Z3390⟩,⟨Z680,Z1568,(R u57 Z2499 57),Z3692⟩,⟨Z807,Z1799,(R u62 Z2770 62),(R Z3974 u114 114)⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u84 84),Z4116,(R (R (R Z190 u66 66) u67 67) u84 84),(R (R (R Z190 u66 66) u67 67) u84 84)⟩,(R u7 Z1143 7),(R u57 Z2070 57),(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190)⟩,⟨(R u91 Z525 91),(R u91 Z1426 91),Z2383,Z3475⟩,⟨(R u7 Z716 7),(R u91 Z1592 91),(R (R Z2641 u113 113) u123 123),Z3854⟩,⟨Z871,Z1861,Z2824,(R Z3994 u84 84)⟩⟩,⟨⟨⟨(R u7 Z314 7),(R (R Z4134 u106 106) u114 114),(R u7 Z314 7),(R u7 Z314 7)⟩,Z1186,Z2214,(R Z3262 u123 123)⟩,⟨Z580,(R (R Z1495 u89 89) u125 125),Z2420,Z3550⟩,⟨Z764,(R (R Z1631 u64 64) u160 160),Z2661,Z3929⟩,⟨Z976,(R u101 Z1896 101),Z2872,(R Z4014 u124 124)⟩⟩,⟨⟨⟨(R u7 Z343 7),(R Z4153 u114 114),(R u7 Z343 7),(R u7 Z343 7)⟩,Z1210,(R u37 Z2285 37),Z3324⟩,⟨(R u73 Z632 73),Z1528,Z2465,Z3633⟩,⟨Z785,(R u37 (R u1 Z1677 1) 37),(R u37 Z2716 37),(R Z3954 u114 114)⟩,⟨(R Z1046 u5 5),(R u101 Z1938 101),Z2911,Z4067⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4101,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1114,Z2030,(R u62 (R u57 Z3111 57) 62)⟩,⟨Z458,(R u91 (R Z1388 u89 89) 91),(R u62 Z2346 62),Z3420⟩,⟨Z693,(R Z1579 u27 27),Z2548,Z3752⟩,⟨(R u1 Z814 1),Z1818,Z2783,Z3979⟩⟩,⟨⟨⟨Z287,(R Z4120 u114 114),Z287,Z287⟩,(R u71 Z1161 71),Z2126,Z3211⟩,⟨(R u91 Z538 91),Z1449,Z2389,Z3496⟩,⟨(R u7 Z725 7),(R u91 Z1598 91),Z2647,Z3897⟩,⟨(R Z885 u26 26),Z1866,Z2833,Z4001⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z4139 u106 106),(R u71 Z320 71),(R u71 Z320 71)⟩,Z1193,(R Z2221 u123 123),Z3300⟩,⟨Z594,Z1500,Z2435,Z3560⟩,⟨Z770,Z1642,Z2665,Z3939⟩,⟨(R Z992 u148 148),(R u37 Z1906 37),(R (R Z2883 u64 64) u184 184),Z4053⟩⟩,⟨⟨⟨(R u71 Z363 71),Z4158,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1223,(R u101 Z2304 101),Z3351⟩,⟨(R Z649 u69 69),Z1534,Z2475,Z3645⟩,⟨Z791,Z1724,(R (R Z2748 u113 113) u125 125),Z3959⟩,⟨Z1053,Z1958,(R u57 Z2922 57),Z4071⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z4076 u124 124),(R u1 Z10 1),(R u1 Z10 1)⟩,Z1080,(R u101 (R u71 Z1988 71) 101),(R u57 Z2927 57)⟩,⟨(R u71 Z368 71),(R u57 Z1253 57),Z2330,Z3373⟩,⟨Z668,(R Z1550 u126 126),Z2484,Z3665⟩,⟨Z798,Z1735,Z2760,Z3966⟩⟩,⟨⟨⟨Z158,Z4107,Z158,Z158⟩,Z1127,Z2051,(R u57 Z3123 57)⟩,⟨(R u90 (R u73 Z472 73) 90),Z1394,Z2359,Z3443⟩,⟨Z703,(R u91 Z1584 91),(R (R Z2567 u58 58) u178 178),Z3810⟩,⟨(R u1 Z825 1),(R (R Z1839 u44 44) u164 164),Z2807,(R Z3987 u84 84)⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4125,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,(R u71 Z1172 71),(R (R (R Z2143 u44 44) u58 58) u170 170),(R (R Z3236 u64 64) u191 191)⟩,⟨Z557,(R Z1470 u157 157),Z2401,Z3519⟩,⟨(R u71 Z746 71),Z1609,Z2652,Z3911⟩,⟨Z921,(R u37 Z1880 37),Z2841,Z4007⟩⟩,⟨⟨⟨(R u71 Z332 71),(R Z4144 u124 124),(R u71 Z332 71),(R u71 Z332 71)⟩,Z1199,Z2267,(R (R Z3316 u124 124) u126 126)⟩,⟨Z599,(R u62 Z1510 62),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3604⟩,⟨Z775,Z1654,(R (R (R Z2697 u84 84) u114 114) u124 124),Z3946⟩,⟨Z1023,(R u37 Z1913 37),Z2896,Z4058⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z4085 u106 106),(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1097 u150 150),Z2011,(R u57 Z3001 57)⟩,⟨(R u73 (R u65 Z418 65) 73),(R u122 (R u90 Z1329 90) 122),Z2336,Z3385⟩,⟨(R Z676 u142 142),Z1557,(R u57 Z2490 57),Z3689⟩,⟨Z802,Z1787,Z2766,(R Z3971 u106 106)⟩⟩,⟨⟨⟨Z164,Z4113,Z164,Z164⟩,(R u7 Z1135 7),Z2056,(R u62 Z3168 62)⟩,⟨(R (R Z514 u9 9) u27 27),Z1414,(R (R Z2380 u106 106) u126 126),Z3470⟩,⟨(R u7 Z710 7),Z1589,(R Z2618 u179 179),Z3823⟩,⟨Z864,Z1849,Z2815,(R Z3991 u84 84)⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4131,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1182,(R (R Z2194 u44 44) u171 171),(R (R Z3258 u123 123) u125 125)⟩,⟨(R (R Z572 u44 44) u140 140),Z1476,Z2411,Z3525⟩,⟨Z758,(R Z1627 u160 160),Z2658,Z3923⟩,⟨(R u91 Z961 91),(R u101 Z1891 101),Z2862,(R Z4011 u114 114)⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4149,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1203,Z2276,Z3321⟩,⟨(R u73 Z626 73),(R u62 Z1520 62),Z2462,Z3611⟩,⟨Z779,Z1658,(R u37 Z2706 37),(R Z3951 u106 106)⟩,⟨Z1034,(R u101 Z1934 101),Z2908,(R Z4062 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4093,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1103,Z2027,(R u57 Z3013 57)⟩,⟨Z451,(R u90 (R Z1335 u89 89) 90),Z2342,Z3412⟩,⟨Z682,Z1569,(R u57 Z2503 57),Z3694⟩,⟨Z808,(R (R Z1813 u67 67) u97 97),(R u62 Z2771 62),Z3975⟩⟩,⟨⟨⟨Z247,Z4117,Z247,Z247⟩,(R u7 Z1146 7),(R u57 Z2076 57),(R (R (R u62 (R Z3181 u58 58) 62) u64 64) u190 190)⟩,⟨(R u91 Z529 91),(R u90 Z1432 90),Z2385,Z3488⟩,⟨(R u7 Z719 7),Z1594,(R (R Z2642 u113 113) u123 123),Z3866⟩,⟨Z876,Z1862,Z2829,(R Z3995 u84 84)⟩⟩,⟨⟨⟨(R u7 Z315 7),(R Z4135 u106 106),(R u7 Z315 7),(R u7 Z315 7)⟩,Z1187,(R (R Z2217 u105 105) u123 123),(R (R Z3263 u123 123) u125 125)⟩,⟨Z581,(R (R Z1496 u89 89) u125 125),Z2432,Z3551⟩,⟨Z765,(R (R Z1632 u64 64) u160 160),Z2662,Z3931⟩,⟨Z982,(R u101 Z1901 101),Z2875,Z4016⟩⟩,⟨⟨⟨(R u7 Z344 7),(R Z4154 u114 114),(R u7 Z344 7),(R u7 Z344 7)⟩,Z1212,(R u37 Z2287 37),Z3325⟩,⟨Z635,Z1529,Z2466,Z3635⟩,⟨Z787,(R u37 (R u1 Z1678 1) 37),(R Z2722 u181 181),Z3955⟩,⟨(R Z1047 u5 5),(R u101 Z1939 101),(R u57 Z2919 57),Z4068⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4103,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1121,Z2031,(R u62 (R u57 Z3112 57) 62)⟩,⟨(R (R Z461 u9 9) u26 26),(R (R u91 (R Z1389 u89 89) 91) u123 123),Z2347,Z3424⟩,⟨Z699,(R u91 Z1580 91),Z2560,Z3753⟩,⟨(R u1 Z817 1),Z1819,Z2795,(R Z3980 u84 84)⟩⟩,⟨⟨⟨Z288,(R Z4121 u114 114),Z288,Z288⟩,(R u71 Z1163 71),Z2135,(R (R Z3232 u64 64) u191 191)⟩,⟨Z546,Z1450,Z2392,Z3500⟩,⟨(R Z728 u143 143),Z1603,Z2648,(R Z3899 u84 84)⟩,⟨(R Z889 u26 26),Z1867,Z2834,Z4002⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4140,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1194,(R (R Z2222 u105 105) u123 123),Z3310⟩,⟨Z595,Z1502,Z2437,Z3599⟩,⟨Z771,Z1647,Z2666,(R Z3940 u84 84)⟩,⟨(R Z993 u148 148),(R u37 Z1907 37),(R (R Z2884 u64 64) u184 184),Z4054⟩⟩,⟨⟨⟨(R u71 Z364 71),(R Z4159 u124 124),(R u71 Z364 71),(R u71 Z364 71)⟩,Z1224,(R u101 Z2311 101),Z3352⟩,⟨Z652,(R u90 Z1537 90),Z2477,Z3647⟩,⟨Z794,Z1726,Z2753,(R Z3960 u84 84)⟩,⟨Z1058,(R u37 (R u7 Z1962 7) 37),(R u57 Z2923 57),Z4072⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u9 9),Z4078,(R (R (R u1 Z18 1) u5 5) u9 9),(R (R (R u1 Z18 1) u5 5) u9 9)⟩,Z1087,(R u101 (R u71 Z1997 71) 101),(R u57 Z2928 57)⟩,⟨(R u71 Z369 71),(R (R (R Z1256 u9 9) u26 26) u27 27),(R u62 Z2332 62),Z3380⟩,⟨Z671,Z1553,Z2485,Z3666⟩,⟨Z799,(R (R (R (R Z1763 u66 66) u97 97) u106 106) u114 114),(R u62 Z2762 62),Z3968⟩⟩,⟨⟨⟨Z160,(R Z4108 u114 114),Z160,Z160⟩,Z1128,Z2053,(R u57 Z3124 57)⟩,⟨(R u90 Z478 90),Z1411,Z2370,Z3446⟩,⟨Z704,(R u91 Z1585 91),Z2594,Z3811⟩,⟨(R u1 Z827 1),(R (R Z1842 u44 44) u164 164),Z2808,(R Z3988 u84 84)⟩⟩,⟨⟨⟨(R u7 Z303 7),(R Z4126 u124 124),(R u7 Z303 7),(R u7 Z303 7)⟩,(R u71 Z1174 71),Z2170,Z3245⟩,⟨(R (R Z569 u44 44) u140 140),(R Z1471 u157 157),Z2404,Z3521⟩,⟨(R u71 Z748 71),Z1612,Z2654,Z3915⟩,⟨Z924,(R u37 Z1883 37),Z2843,(R Z4008 u106 106)⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z4146,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,Z1200,(R (R Z2270 u106 106) u124 124),Z3317⟩,⟨(R (R Z620 u5 5) u9 9),Z1514,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3608⟩,⟨Z776,Z1655,(R (R (R Z2699 u84 84) u114 114) u124 124),Z3948⟩,⟨Z1025,(R u37 Z1915 37),Z2903,(R Z4059 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4087,(R u1 Z40 1),(R u1 Z40 1)⟩,(R Z1098 u150 150),Z2022,(R u57 Z3002 57)⟩,⟨(R u73 (R u65 Z424 65) 73),(R u122 (R u90 Z1332 90) 122),(R u62 Z2339 62),Z3386⟩,⟨(R Z678 u142 142),Z1562,(R u57 Z2493 57),Z3690⟩,⟨Z803,Z1788,(R u62 Z2767 62),Z3972⟩⟩,⟨⟨⟨Z185,(R Z4114 u106 106),Z185,Z185⟩,(R u7 Z1137 7),Z2057,(R u62 Z3178 62)⟩,⟨(R (R Z519 u9 9) u27 27),(R u91 (R u90 Z1421 90) 91),(R (R Z2381 u106 106) u126 126),Z3472⟩,⟨(R u7 Z713 7),(R u91 Z1590 91),(R Z2619 u179 179),Z3824⟩,⟨Z865,Z1852,Z2817,(R Z3992 u84 84)⟩⟩,⟨⟨⟨(R u7 Z311 7),(R Z4132 u106 106),(R u7 Z311 7),(R u7 Z311 7)⟩,Z1183,(R (R Z2195 u44 44) u171 171),(R (R Z3259 u123 123) u125 125)⟩,⟨Z576,Z1487,Z2414,Z3545⟩,⟨Z761,(R (R Z1628 u64 64) u160 160),Z2659,Z3925⟩,⟨(R (R (R Z966 u67 67) u81 81) u84 84),(R u101 Z1892 101),Z2863,Z4012⟩⟩,⟨⟨⟨(R u7 Z341 7),(R Z4150 u124 124),(R u7 Z341 7),(R u7 Z341 7)⟩,Z1205,(R u37 Z2278 37),Z3322⟩,⟨Z628,(R Z1521 u26 26),Z2463,Z3613⟩,⟨Z780,(R u37 (R u1 Z1666 1) 37),(R u37 Z2710 37),Z3952⟩,⟨Z1041,(R u101 Z1936 101),Z2909,Z4064⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4095,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1105,Z2028,(R u62 (R u57 Z3106 57) 62)⟩,⟨Z453,(R u91 Z1373 91),(R u62 Z2343 62),Z3415⟩,⟨Z687,(R Z1574 u27 27),(R u57 Z2506 57),Z3696⟩,⟨Z809,(R (R Z1814 u67 67) u97 97),(R u62 Z2773 62),Z3976⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4118,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u7 Z1148 7),Z2122,(R (R u62 (R Z3183 u58 58) 62) u190 190)⟩,⟨(R u91 (R u73 Z531 73) 91),Z1447,Z2386,Z3491⟩,⟨(R u7 Z722 7),Z1595,(R (R Z2644 u113 113) u123 123),Z3868⟩,⟨Z877,Z1864,Z2830,(R (R Z3996 u84 84) u124 124)⟩⟩,⟨⟨⟨(R u7 Z316 7),(R Z4136 u106 106),(R u7 Z316 7),(R u7 Z316 7)⟩,Z1189,(R (R Z2219 u105 105) u123 123),Z3298⟩,⟨Z591,(R (R Z1498 u89 89) u125 125),Z2433,Z3555⟩,⟨Z768,Z1639,Z2663,(R Z3933 u124 124)⟩,⟨Z989,(R u101 (R (R Z1904 u69 69) u97 97) 101),(R (R Z2880 u64 64) u184 184),Z4050⟩⟩,⟨⟨⟨(R u71 Z361 71),(R (R Z4155 u114 114) u124 124),(R u71 Z361 71),(R u71 Z361 71)⟩,Z1217,(R u37 Z2291 37),Z3327⟩,⟨(R u73 Z637 73),(R u90 Z1531 90),Z2471,Z3639⟩,⟨Z788,Z1712,(R u101 Z2729 101),Z3956⟩,⟨(R Z1049 u5 5),(R u101 Z1940 101),(R u57 Z2920 57),Z4069⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4104,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1123,Z2033,(R u57 Z3116 57)⟩,⟨(R (R Z465 u9 9) u26 26),(R (R u91 (R Z1390 u89 89) 91) u123 123),(R u62 Z2348 62),Z3425⟩,⟨Z700,Z1581,(R (R Z2562 u58 58) u178 178),Z3754⟩,⟨(R u1 Z819 1),Z1822,(R (R Z2800 u114 114) u126 126),(R Z3983 u84 84)⟩⟩,⟨⟨⟨Z289,Z4122,Z289,Z289⟩,(R u71 Z1167 71),(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R Z3233 u64 64) u191 191)⟩,⟨Z547,Z1452,Z2394,Z3503⟩,⟨(R u71 Z736 71),Z1606,Z2649,Z3901⟩,⟨(R (R (R (R Z913 u66 66) u81 81) u84 84) u114 114),Z1868,Z2836,Z4003⟩⟩,⟨⟨⟨(R u71 Z322 71),(R Z4141 u114 114),(R u71 Z322 71),(R u71 Z322 71)⟩,Z1195,Z2254,(R (R Z3311 u124 124) u126 126)⟩,⟨Z596,Z1503,Z2439,Z3601⟩,⟨Z772,Z1648,Z2667,Z3941⟩,⟨(R Z994 u148 148),(R u37 Z1908 37),(R (R Z2885 u64 64) u184 184),Z4055⟩⟩,⟨⟨⟨(R u71 Z365 71),(R Z4162 u124 124),(R u71 Z365 71),(R u71 Z365 71)⟩,Z1228,(R u101 Z2317 101),Z3353⟩,⟨Z659,(R u90 Z1538 90),Z2480,Z3651⟩,⟨Z795,Z1729,Z2754,Z3961⟩,⟨(R (R Z1072 u69 69) u81 81),(R u37 (R u7 Z1971 7) 37),(R u57 Z2924 57),(R Z4073 u114 114)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
