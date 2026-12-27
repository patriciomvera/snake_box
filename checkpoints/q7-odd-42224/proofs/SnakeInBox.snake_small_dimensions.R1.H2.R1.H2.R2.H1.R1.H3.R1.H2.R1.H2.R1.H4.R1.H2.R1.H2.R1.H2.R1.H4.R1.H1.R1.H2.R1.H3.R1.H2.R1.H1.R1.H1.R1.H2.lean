import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s1862845 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3195229) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 106113677910169) (lf 1564735) (lf 13134568224772871192612)) (node (node (lf 24740957888517) (lf 12214919222) (lf 24740957888517) (lf 24740957888517)) (lf 127005875314855) (lf 811075) (lf 17114718439)) (node (node (lf 46731190509587) (lf 11274838056) (lf 46731190509587) (lf 46731190509587)) (lf 8707709974640019669132) (lf 6241755205) (lf 140203706269886)) (node (node (lf 50031738724379) (lf 12885884992) (lf 50031738724379) (lf 50031738724379)) (lf 169328817504276) (lf 119311374549144) (lf 3457321))) (node (node (node (lf 4630683653) (lf 3539301) (lf 4630683653) (lf 4630683653)) (lf 2617548835) (lf 69823216672799) (lf 130857387475110)) (node (node (lf 385055) (lf 1835143) (lf 385055) (lf 385055)) (lf 92919941079177) (lf 56630687899719) (lf 15638077617)) (node (node (lf 83572884127876) (lf 13087637548) (lf 83572884127876) (lf 83572884127876)) (lf 16040468655) (lf 909391) (lf 3416479)) (node (node (lf 51129505521677) (lf 1597560) (lf 51129505521677) (lf 51129505521677)) (lf 855785096552431766) (lf 14832853149) (lf 3359031))) (node (node (node (lf 188423) (lf 3482023) (lf 188423) (lf 188423)) (lf 3020234789) (lf 140200551833775) (lf 128108541313192)) (node (node (lf 2214731789) (lf 13087473688) (lf 2214731789) (lf 2214731789)) (lf 32438613270563) (lf 119311039013063) (lf 25233924200)) (node (node (lf 100615582834835) (lf 12214460470) (lf 100615582834835) (lf 100615582834835)) (lf 11215841098488869093392) (lf 5839167571) (lf 3293455)) (node (node (lf 1302559) (lf 1835215) (lf 1302559) (lf 1302559)) (lf 94905178124558541550600218) (lf 140202699612375) (lf 3547567))) (node (node (node (lf 79791760605864921497911300) (lf 3383707) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 94569275629700) (lf 11806492703664705503264) (lf 1639370194860736556)) (node (node (lf 14027071633) (lf 10469531676) (lf 14027071633) (lf 14027071633)) (lf 59926403964941) (lf 876611) (lf 70927023726655)) (node (node (lf 88520954929289) (lf 117660227125306) (lf 88520954929289) (lf 88520954929289)) (lf 12953460881) (lf 1540282755446358086) (lf 3244315)) (node (node (lf 14966579355) (lf 14362116182) (lf 14966579355) (lf 14966579355)) (lf 4362575917) (lf 1013431976446263456) (lf 3342667)))) (node (node (node (node (lf 1597573) (lf 3211615) (lf 1597573) (lf 1597573)) (lf 106113677893785) (lf 69823350956091) (lf 13208364209916567371846)) (node (node (lf 95117487743109) (lf 12886007872) (lf 95117487743109) (lf 95117487743109)) (lf 8486285992611741450374) (lf 55531042054213) (lf 140203773485231)) (node (node (lf 46731190542357) (lf 13892911144) (lf 46731190542357) (lf 46731190542357)) (lf 3288719399) (lf 14832771277) (lf 211114890559552)) (node (node (lf 120407194837147) (lf 1597519) (lf 120407194837147) (lf 120407194837147)) (lf 34638307581975) (lf 6376087579) (lf 3440941))) (node (node (node (lf 10000343173) (lf 3506535) (lf 10000343173) (lf 10000343173)) (lf 87650737709102135901454371) (lf 106115691405471) (lf 57731273498665)) (node (node (lf 1187975) (lf 15436144742) (lf 1187975) (lf 1187975)) (lf 128104984289447) (lf 127008023060679) (lf 130857454665904)) (node (node (lf 17044108140563) (lf 11543412780) (lf 17044108140563) (lf 17044108140563)) (lf 12819226791) (lf 1958095) (lf 3522821)) (node (node (lf 103914654638235) (lf 13893173320) (lf 103914654638235) (lf 103914654638235)) (lf 101717107875993) (lf 14832738461) (lf 3506487))) (node (node (node (lf 1237127) (lf 3252619) (lf 1237127) (lf 1237127)) (lf 6778331173) (lf 9371806279240076607646) (lf 7315742763)) (node (node (lf 5435957257) (lf 10201235480) (lf 5435957257) (lf 5435957257)) (lf 129204361732267) (lf 119311039013001) (lf 8523833403)) (node (node (lf 118209782161559) (lf 15033876534) (lf 118209782161559) (lf 118209782161559)) (lf 106114751783081) (lf 5839151123) (lf 3490067)) (node (node (lf 6375612447) (lf 15436734566) (lf 6375612447) (lf 6375612447)) (lf 105015911211163) (lf 9371950412022486253726) (lf 3227975))) (node (node (node (lf 92919001325701) (lf 3211649) (lf 92919001325701) (lf 92919001325701)) (lf 30239724216359) (lf 106115557171377) (lf 1941709)) (node (node (lf 1812127763) (lf 13892812828) (lf 1812127763) (lf 1812127763)) (lf 97318390292645) (lf 1679555) (lf 69827243532351)) (node (node (lf 119307280490633) (lf 12483231802) (lf 119307280490633) (lf 119307280490633)) (lf 417827) (lf 119311441649815) (lf 3178785)) (node (node (lf 1318945) (lf 1835108) (lf 1318945) (lf 1318945)) (lf 11658630518499585654812) (lf 6778806307) (lf 3375445)))) (node (node (node (node (lf 1597587) (lf 3342687) (lf 1597587) (lf 1597587)) (lf 123708011454621) (lf 69823350956079) (lf 13208364209366475784230)) (node (node (lf 95118293049477) (lf 13422878792) (lf 95118293049477) (lf 95118293049477)) (lf 22542605918217) (lf 55531042021381) (lf 16040960209)) (node (node (lf 1946329093) (lf 11275108392) (lf 1946329093) (lf 1946329093)) (lf 4228243499) (lf 13758931085) (lf 3219847)) (node (node (lf 102815008776339) (lf 14362894422) (lf 102815008776339) (lf 102815008776339)) (lf 1396149973036613654) (lf 14967070875) (lf 3244337))) (node (node (node (lf 11074117765) (lf 3244397) (lf 11074117765) (lf 11074117765)) (lf 93469629776035) (lf 140200686117047) (lf 66527500738633)) (node (node (lf 1302663) (lf 17046757502) (lf 1302663) (lf 1302663)) (lf 6789194545579406164104) (lf 1646665) (lf 1007667)) (node (node (lf 47830836387863) (lf 126455380754476) (lf 47830836387863) (lf 47830836387863)) (lf 1450033) (lf 14027432137) (lf 3211529)) (node (node (lf 103914386137229) (lf 13422592072) (lf 103914386137229) (lf 103914386137229)) (lf 101717040758936) (lf 12913148743045081579550) (lf 3309885))) (node (node (node (lf 40133852209157) (lf 3449251) (lf 40133852209157) (lf 40133852209157)) (lf 55528357404677) (lf 70922862583857) (lf 109412288176133265261609002)) (node (node (lf 9731940489) (lf 126454038577176) (lf 9731940489) (lf 9731940489)) (lf 129205167055019) (lf 8560226109437932765320) (lf 1941693)) (node (node (lf 7895918115861830975622) (lf 139650191573046) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 97318390276241) (lf 1531274456545771540) (lf 3277079)) (node (node (lf 6375596055) (lf 17047347326) (lf 6375596055) (lf 6375596055)) (lf 104466155389082) (lf 123710025179297) (lf 3408201))) (node (node (node (lf 110511187435657) (lf 10201653272) (lf 110511187435657) (lf 110511187435657)) (lf 56628540203047) (lf 869299194305118384) (lf 1957999)) (node (node (lf 10403094675) (lf 10469802012) (lf 10403094675) (lf 10403094675)) (lf 130304007577741) (lf 1925327) (lf 14093889002893577273406)) (node (node (lf 7969714099905612644488) (lf 109964048269376) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 3691405331) (lf 122060287959190) (lf 3178789)) (node (node (lf 18143888220177) (lf 15435874404) (lf 18143888220177) (lf 18143888220177)) (lf 103916399599773) (lf 106993846205060452603936802) (lf 3539285)))) (node (node (node (node (lf 872488965) (lf 3375461) (lf 872488965) (lf 872488965)) (lf 123708011454609) (lf 69823216705591) (lf 130857454854310)) (node (node (lf 918828892453732493) (lf 1106004) (lf 918828892453732493) (lf 918828892453732493)) (lf 10920940888539839889416) (lf 112163609419970) (lf 16040730801)) (node (node (lf 83418980732527781374738436) (lf 100067101294636) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 7449600047) (lf 8707854109071898083468) (lf 3285391)) (node (node (lf 981871590655615122) (lf 1597540) (lf 981871590655615122) (lf 981871590655615122)) (lf 855785096552431766) (lf 51132995575837) (lf 3424565))) (node (node (node (lf 13221798021) (lf 3260783) (lf 13221798021) (lf 13221798021)) (lf 55528088969251) (lf 105015911309471) (lf 15638257865)) (node (node (lf 1695919) (lf 100065759117336) (lf 1695919) (lf 1695919)) (lf 8560118009301034123400) (lf 99135754491495030974873608) (lf 1666398938913718322)) (node (node (lf 47832447049751) (lf 105565330604086) (lf 47832447049751) (lf 47832447049751)) (lf 35737416605737) (lf 15101206729) (lf 3162383)) (node (node (lf 8117414157133615939732) (lf 688207) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 67624193450027) (lf 123710025195679) (lf 3375425))) (node (node (node (lf 40134926016521) (lf 3187075) (lf 40134926016521) (lf 40134926016521)) (lf 95119098552453) (lf 70922862469153) (lf 130857723322538)) (node (node (lf 10805715081) (lf 94568469331996) (lf 10805715081) (lf 10805715081)) (lf 1053944579064430763) (lf 647245) (lf 2089087)) (node (node (lf 1261021641035644936) (lf 109963645616186) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 11879686289) (lf 1761367) (lf 3424537)) (node (node (lf 12819112095) (lf 15435874388) (lf 12819112095) (lf 12819112095)) (lf 35738222026781) (lf 123709622460577) (lf 3195211))) (node (node (node (lf 7379454313395251101828) (lf 11275395112) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 100616656707747) (lf 869298094524989600) (lf 13503584176538449985582)) (node (node (lf 15944596496403) (lf 94569274638376) (lf 15944596496403) (lf 15944596496403)) (lf 6936768500368374268044) (lf 1053962173398220994) (lf 17114710238)) (node (node (lf 7969822190145161560200) (lf 117660629778496) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 169328817618980) (lf 123709622509721) (lf 3309863)) (node (node (lf 10625473221738958618640) (lf 139653412798566) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 12953559213) (lf 59930162274341) (lf 3490135))))) (node (node (node (node (node (lf 1106053) (lf 3244381) (lf 1106053) (lf 1106053)) (lf 123705863954585) (lf 35738356244535) (lf 13134568226422339960868)) (node (node (lf 42334217805837) (lf 12482723847) (lf 42334217805837) (lf 42334217805837)) (lf 127005875298467) (lf 1614019) (lf 16040911023)) (node (node (lf 5704425491) (lf 13087604776) (lf 5704425491) (lf 5704425491)) (lf 8707709976289488437388) (lf 7315497029) (lf 70927023808577)) (node (node (lf 10404368998033204142098) (lf 139650862661696) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1499191) (lf 1794139) (lf 3522857))) (node (node (node (lf 4630814725) (lf 3359079) (lf 4630814725) (lf 4630814725)) (lf 2886000675) (lf 96114251522628260181950494) (lf 1908841)) (node (node (lf 647199) (lf 819207) (lf 647199) (lf 647199)) (lf 128104447402149) (lf 98530627489893313900199942) (lf 130857723298000)) (node (node (lf 85771907383428) (lf 109962706092076) (lf 85771907383428) (lf 85771907383428)) (lf 11745452199) (lf 1712335) (lf 3449251)) (node (node (lf 85835946946058649289785356) (lf 17046683715) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 104465886920854) (lf 15101305037) (lf 3408183))) (node (node (node (lf 319495) (lf 3359091) (lf 319495) (lf 319495)) (lf 24741763391493) (lf 140200551833759) (lf 1925227)) (node (node (lf 3288473613) (lf 109961363914776) (lf 3288473613) (lf 3288473613)) (lf 58827831877675) (lf 128107668906183) (lf 206716776947816)) (node (node (lf 118207768879251) (lf 13893025846) (lf 118207768879251) (lf 118207768879251)) (lf 97318524526761) (lf 6107603027) (lf 3326223)) (node (node (lf 2214846491) (lf 819279) (lf 2214846491) (lf 2214846491)) (lf 94905178115550791936065562) (lf 140202699579551) (lf 3178821))) (node (node (node (lf 84122371432581) (lf 3408255) (lf 84122371432581) (lf 84122371432581)) (lf 1368103) (lf 11806492703664571285536) (lf 1941739)) (node (node (lf 14027202705) (lf 13087506460) (lf 14027202705) (lf 14027202705)) (lf 90671650296583557193433100) (lf 876635) (lf 70927023595583)) (node (node (lf 101715631349911) (lf 15033909306) (lf 101715631349911) (lf 101715631349911)) (lf 7084346957107568115856) (lf 1540282755446358038) (lf 3277083)) (node (node (lf 12819095703) (lf 126458199326806) (lf 12819095703) (lf 12819095703)) (lf 4362575901) (lf 1013430876934635680) (lf 3178833)))) (node (node (node (node (lf 1204359) (lf 3244383) (lf 1204359) (lf 1204359)) (lf 123705863938201) (lf 35738356211759) (lf 13208364209916567371814)) (node (node (lf 95118293082253) (lf 1105987) (lf 95118293082253) (lf 95118293082253)) (lf 8486322024707295297670) (lf 46734143692805) (lf 140203773452463)) (node (node (lf 1677893637) (lf 11274977320) (lf 1677893637) (lf 1677893637)) (lf 4228259887) (lf 15906513101) (lf 3162371)) (node (node (lf 102814874558611) (lf 688195) (lf 102814874558611) (lf 102814874558611)) (lf 1396149973036711974) (lf 104576584825608357357961242) (lf 3457325))) (node (node (node (lf 11074084997) (lf 3539303) (lf 11074084997) (lf 11074084997)) (lf 11208532131) (lf 140200686117051) (lf 66527500755017)) (node (node (lf 1302673) (lf 983047) (lf 1302673) (lf 1302673)) (lf 128105521160359) (lf 7896134315035445444742) (lf 129757943038128)) (node (node (lf 30238247673875) (lf 117659287601196) (lf 30238247673875) (lf 30238247673875)) (lf 16040452263) (lf 1712209) (lf 3547567)) (node (node (lf 121506840682651) (lf 13422461000) (lf 121506840682651) (lf 121506840682651)) (lf 106115288604825) (lf 1826911) (lf 3522871))) (node (node (node (lf 1368199) (lf 3375481) (lf 1368199) (lf 1368199)) (lf 55528088969221) (lf 1581121) (lf 7449960547)) (node (node (lf 3288604689) (lf 117657945423896) (lf 3288604689) (lf 3288604689)) (lf 102815948431523) (lf 128107668906121) (lf 8255266875)) (node (node (lf 118209782145171) (lf 12214632502) (lf 118209782145171) (lf 118209782145171)) (lf 11879702697) (lf 51132995625029) (lf 3178773)) (node (node (lf 2080595991) (lf 983119) (lf 2080595991) (lf 2080595991)) (lf 104466222637226) (lf 123710025212121) (lf 3293511))) (node (node (node (lf 110511187370117) (lf 3244417) (lf 110511187370117) (lf 110511187370117)) (lf 56628003282983) (lf 106115557171361) (lf 1941677)) (node (node (lf 3422740499) (lf 10469670940) (lf 3422740499) (lf 3422740499)) (lf 103915728511147) (lf 1794253) (lf 69826438225983)) (node (node (lf 119309428007061) (lf 139650460008506) (lf 119309428007061) (lf 119309428007061)) (lf 417811) (lf 122609976533143) (lf 3277089)) (node (node (lf 18144022470681) (lf 15436873830) (lf 18144022470681) (lf 18144022470681)) (lf 106115557187757) (lf 7181492323) (lf 3391829)))) (node (node (node (node (lf 1597603) (lf 3514795) (lf 1597603) (lf 1597603)) (lf 106113677861009) (lf 69823350956063) (lf 128108608413863)) (node (node (lf 112711552966797) (lf 1105999) (lf 112711552966797) (lf 112711552966797)) (lf 26940786663433) (lf 97926090784102505085681668) (lf 16040960177)) (node (node (lf 46731190509573) (lf 126455112319016) (lf 46731190509573) (lf 46731190509573)) (lf 7449468971) (lf 15906611405) (lf 3227907)) (node (node (lf 120409073901723) (lf 1835075) (lf 120409073901723) (lf 120409073901723)) (lf 105015777091751) (lf 122060556427418) (lf 3260721))) (node (node (node (lf 13221601413) (lf 3309933) (lf 13221601413) (lf 13221601413)) (lf 1351717) (lf 140200686117039) (lf 66527500738601)) (node (node (lf 1433735) (lf 85772107743256) (lf 1433735) (lf 1433735)) (lf 8560118009301034123428) (lf 40136939708425) (lf 811091)) (node (node (lf 47832447000599) (lf 11543707692) (lf 47832447000599) (lf 47832447000599)) (lf 26941189365801) (lf 114912724066449) (lf 3227913)) (node (node (lf 121508719730837) (lf 126457259802696) (lf 121508719730837) (lf 121508719730837)) (lf 105565532782744) (lf 12913288357382577569822) (lf 3244351))) (node (node (node (lf 40134925950981) (lf 3473785) (lf 40134925950981) (lf 40134925950981)) (lf 6778298373) (lf 70922862583841) (lf 16040960235)) (node (node (lf 10805715085) (lf 10201530392) (lf 10805715085) (lf 10805715085)) (lf 129205167022243) (lf 8560262138234951729288) (lf 1810621)) (node (node (lf 1253401) (lf 105565599039546) (lf 1253401) (lf 1253401)) (lf 11879686313) (lf 1531270608053633044) (lf 3326231)) (node (node (lf 6375858207) (lf 14362001492) (lf 6375858207) (lf 6375858207)) (lf 1548349) (lf 123710025113761) (lf 3457353))) (node (node (node (lf 110512261177481) (lf 10469212167) (lf 110512261177481) (lf 110512261177481)) (lf 88858040197222780681601030) (lf 869299194305118368) (lf 69826438324327)) (node (node (lf 10403111059) (lf 126454307012636) (lf 10403111059) (lf 10403111059)) (lf 103915460010125) (lf 1794243) (lf 14093889002892771967038)) (node (node (lf 7969822190145161576596) (lf 12885549120) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 3959840803) (lf 118761685827734) (lf 3211559)) (node (node (lf 35736342732825) (lf 983140) (lf 35736342732825) (lf 35736342732825)) (lf 12685107373) (lf 57731139264581) (lf 3359063)))) (node (node (node (node (lf 2483101701) (lf 3391845) (lf 2483101701) (lf 2483101701)) (lf 7084274890716363292816) (lf 69823216705583) (lf 1071984270166769830)) (node (node (lf 918828892453707908) (lf 14362001415) (lf 918828892453707908) (lf 918828892453707908)) (lf 10920940892388331929608) (lf 109964384813188) (lf 15906709713)) (node (node (lf 86321931657363) (lf 102266124582956) (lf 86321931657363) (lf 86321931657363)) (lf 11879702699) (lf 663631) (lf 3293443)) (node (node (lf 981886983952621714) (lf 15435874371) (lf 981886983952621714) (lf 981886983952621714)) (lf 104465954168998) (lf 1567303803656044572) (lf 3473717))) (node (node (node (lf 7231862348606289805445) (lf 3285391) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 3020202019) (lf 140200551866551) (lf 15638257833)) (node (node (lf 927837191354318982) (lf 102264782405656) (lf 927837191354318982) (lf 927837191354318982)) (lf 8560118009301034107016) (lf 12101532526851584983048) (lf 206716776947816)) (node (node (lf 84022336846697872777953286) (lf 12214362166) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 26941055115281) (lf 123709085524113) (lf 3211535)) (node (node (lf 8117414157133615939724) (lf 1695828) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 94902964506261946789871642) (lf 140202833862871) (lf 3408193))) (node (node (node (lf 40134926082057) (lf 3219847) (lf 40134926082057) (lf 40134926082057)) (lf 94569275629730) (lf 11806208975238779502624) (lf 1941613)) (node (node (lf 11879456905) (lf 100066027552796) (lf 11879456905) (lf 11879456905)) (lf 1053944578930204834) (lf 630851) (lf 70927023824991)) (node (node (lf 1261025489527685128) (lf 12482895930) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 106114751733905) (lf 52232641470487) (lf 3490073)) (node (node (lf 14966595743) (lf 983124) (lf 14966595743) (lf 14966595743)) (lf 4094124077) (lf 1013431976714764496) (lf 3244363))) (node (node (node (lf 7379454317793767399558) (lf 11543085063) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 127004935774371) (lf 565315) (lf 16040943847)) (node (node (lf 1677893651) (lf 100066832859176) (lf 1677893651) (lf 1677893651)) (lf 8707709976289488486564) (lf 1679437) (lf 17114710206)) (node (node (lf 1269787) (lf 15033958464) (lf 1269787) (lf 1269787)) (lf 169328817618964) (lf 119311441666201) (lf 3326247)) (node (node (lf 88521357631641) (lf 17046683768) (lf 88521357631641) (lf 88521357631641)) (lf 12953559197) (lf 13134568226422340206660) (lf 3539287))))) (node (node (node (node (node (lf 1204357) (lf 3277149) (lf 1204357) (lf 1204357)) (lf 123708011454623) (lf 35738356244527) (lf 1892455)) (node (node (lf 9887797112474236461060) (lf 12483354682) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 127005875364007) (lf 1630403) (lf 17114718383)) (node (node (lf 15944596496389) (lf 109962437656616) (lf 15944596496389) (lf 15944596496389)) (lf 1433647) (lf 7315628109) (lf 211114890608760)) (node (node (lf 10404369013426501148690) (lf 13422362691) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 34638307680279) (lf 6376104027) (lf 3195179))) (node (node (node (lf 78582687194285503361908741) (lf 3408231) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 6644097059) (lf 106115691405495) (lf 66527500755045)) (node (node (lf 647215) (lf 1106020) (lf 647215) (lf 647215)) (lf 101716705222823) (lf 98531217785703672605851654) (lf 130857723297968)) (node (node (lf 85772108734596) (lf 11543371820) (lf 85772108734596) (lf 85772108734596)) (lf 12819226795) (lf 1695943) (lf 3482023)) (node (node (lf 85837127663781805736280084) (lf 17047249022) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 106115288719529) (lf 123709890863261) (lf 3424567))) (node (node (node (lf 581639) (lf 3391859) (lf 581639) (lf 581639)) (lf 55528357437477) (lf 7084410014100092207262) (lf 7449976939)) (node (node (lf 2214731785) (lf 10201194520) (lf 2214731785) (lf 2214731785)) (lf 10994736874783114616866) (lf 128107668906181) (lf 8523833451)) (node (node (lf 100615985504407) (lf 12214501430) (lf 100615985504407) (lf 100615985504407)) (lf 106114751783085) (lf 5704933395) (lf 3358995)) (node (node (lf 2214846487) (lf 1695844) (lf 2214846487) (lf 2214846487)) (lf 94905178124557991190806554) (lf 8265145767599913156766) (lf 3342661))) (node (node (node (lf 92918464454789) (lf 3441023) (lf 92918464454789) (lf 92918464454789)) (lf 30239321546787) (lf 106115691421873) (lf 15906726061)) (node (node (lf 7674638256168252833928) (lf 109961632350236) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 90673421238059478307651620) (lf 12175328519692063703106) (lf 69827243663455)) (node (node (lf 119307817394327) (lf 12483067962) (lf 119307817394327) (lf 119307817394327)) (lf 450611) (lf 1540278906820018198) (lf 3490077)) (node (node (lf 14966579351) (lf 14362280022) (lf 14966579351) (lf 14966579351)) (lf 35738221912093) (lf 6913040483) (lf 3244369)))) (node (node (node (node (lf 1335431) (lf 3277151) (lf 1335431) (lf 1335431)) (lf 106113677893777) (lf 35738356211743) (lf 13208337187768711561254)) (node (node (lf 112710479126669) (lf 1597575) (lf 112710479126669) (lf 112710479126669)) (lf 1384489) (lf 55530236715013) (lf 9372022478413690945710)) (node (node (lf 46730922074117) (lf 117659019165736) (lf 46730922074117) (lf 46730922074117)) (lf 7449485359) (lf 14832738501) (lf 3187075)) (node (node (lf 120407060603027) (lf 1597524) (lf 120407060603027) (lf 120407060603027)) (lf 1396149973036711958) (lf 14967087323) (lf 3522861))) (node (node (node (lf 13221568645) (lf 3359083) (lf 13221568645) (lf 13221568645)) (lf 11476967587) (lf 106115691372719) (lf 66527500754985)) (node (node (lf 1433745) (lf 1106040) (lf 1433745) (lf 1433745)) (lf 97318121808009) (lf 8486430125394151096454) (lf 1007715)) (node (node (lf 47830433718291) (lf 15033794604) (lf 47830433718291) (lf 47830433718291)) (lf 16040583343) (lf 1513254010252525584) (lf 3383707)) (node (node (lf 86322065875085) (lf 117661166649416) (lf 86322065875085) (lf 86322065875085)) (lf 105565532897448) (lf 69825364451415) (lf 3359035))) (node (node (node (lf 1630343) (lf 3408249) (lf 1630343) (lf 1630343)) (lf 3020201989) (lf 35738356260897) (lf 7449960491)) (node (node (lf 5436088337) (lf 15033630744) (lf 5436088337) (lf 5436088337)) (lf 129205167038635) (lf 8560262142083443769540) (lf 8255135803)) (node (node (lf 118209782210711) (lf 126456051843126) (lf 118209782210711) (lf 118209782210711)) (lf 12953460911) (lf 46734814781461) (lf 3211543)) (node (node (lf 6375596059) (lf 1695864) (lf 6375596059) (lf 6375596059)) (lf 104466222637210) (lf 123710025212113) (lf 3342663))) (node (node (node (lf 110512261111941) (lf 3277185) (lf 110512261111941) (lf 110512261111941)) (lf 56628540153895) (lf 106115557105825) (lf 15906480301)) (node (node (lf 82814444134824463330082835) (lf 117658213859356) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 103915460059301) (lf 1925325) (lf 14093889002893577404510)) (node (node (lf 119309428072601) (lf 12885450816) (lf 119309428072601) (lf 119309428072601)) (lf 3959873587) (lf 122060287959238) (lf 3359011)) (node (node (lf 35736342749213) (lf 1835128) (lf 35736342749213) (lf 35736342749213)) (lf 106115557187741) (lf 6913024035) (lf 3473749)))) (node (node (node (node (lf 873787397950718084) (lf 3195235) (lf 873787397950718084) (lf 873787397950718084)) (lf 123705863905425) (lf 34638576148527) (lf 131407143297191)) (node (node (lf 918820095555379332) (lf 1695879) (lf 918820095555379332) (lf 918820095555379332)) (lf 10920688686960707141640) (lf 97926681079912863791333380) (lf 16040927441)) (node (node (lf 5704491029) (lf 11275272232) (lf 5704491029) (lf 5704491029)) (lf 4228243495) (lf 14832738445) (lf 3252619)) (node (node (lf 120409073868947) (lf 1835203) (lf 120409073868947) (lf 120409073868947)) (lf 105015777091735) (lf 1810525) (lf 3375413))) (node (node (node (lf 11074183301) (lf 3211631) (lf 11074183301) (lf 11074183301)) (lf 24741763391523) (lf 140200686117023) (lf 57731139051561)) (node (node (lf 1433759) (lf 92369177608216) (lf 1433759) (lf 1433759)) (lf 8560081976655523119240) (lf 57729259986953) (lf 811059)) (node (node (lf 30238650327059) (lf 139649520484396) (lf 30238650327059) (lf 30238650327059)) (lf 35737416622125) (lf 15101206733) (lf 3326217)) (node (node (lf 6936696433977169445004) (lf 13422755912) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 1531963) (lf 123710025195735) (lf 3277119))) (node (node (node (lf 22541666230281) (lf 3506553) (lf 22541666230281) (lf 22541666230281)) (lf 88255274378863047984037892) (lf 35738221944865) (lf 15906726059)) (node (node (lf 11879456909) (lf 139648178307096) (lf 11879456909) (lf 11879456909)) (lf 837765199746654370) (lf 8560262142083443769480) (lf 15906611389)) (node (node (lf 10330320810210796666888) (lf 12482797626) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 106114751766673) (lf 12544200348022960848916) (lf 3375385)) (node (node (lf 10805829787) (lf 1835092) (lf 10805829787) (lf 10805829787)) (lf 4362575931) (lf 123709890961617) (lf 3490121))) (node (node (node (lf 110512261243017) (lf 10470088732) (lf 110512261243017) (lf 110512261243017)) (lf 88859811084653856798556166) (lf 869299194305052832) (lf 69826438291503)) (node (node (lf 84672462880915) (lf 10469965852) (lf 84672462880915) (lf 84672462880915)) (lf 130304812884133) (lf 1925315) (lf 14093884496544365527102)) (node (node (lf 7969822186296669536392) (lf 13893107776) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 4093943829) (lf 122060220711062) (lf 3227943)) (node (node (lf 35736342732817) (lf 17046683748) (lf 35736342732817) (lf 35736342732817)) (lf 12685107357) (lf 59930430971973) (lf 3408215)))) (node (node (node (node (lf 4630585349) (lf 3457381) (lf 4630585349) (lf 4630585349)) (lf 8264866511433774596240) (lf 69823216705567) (lf 127558852591782)) (node (node (lf 253969) (lf 14362402902) (lf 253969) (lf 253969)) (lf 10920940892388331913224) (lf 112163408068740) (lf 15906709681)) (node (node (lf 86321931657349) (lf 105564659515436) (lf 86321931657349) (lf 86321931657349)) (lf 11879702695) (lf 647239) (lf 3326211)) (node (node (lf 1286173) (lf 15436636262) (lf 1286173) (lf 1286173)) (lf 104465954168982) (lf 15101305051) (lf 3506485))) (node (node (node (lf 1105927) (lf 3309935) (lf 1105927) (lf 1105927)) (lf 55528357404707) (lf 140200551866543) (lf 128108608430249)) (node (node (lf 1187857) (lf 105563317338136) (lf 1187857) (lf 1187857)) (lf 1400875) (lf 12101532530700077023240) (lf 206716776947816)) (node (node (lf 84023517438318590189256710) (lf 13087719478) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 35737416605713) (lf 14027399313) (lf 3244303)) (node (node (lf 8117414155484147122316) (lf 14362001487) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 94905178124558541550665770) (lf 123710025162911) (lf 3440961))) (node (node (node (lf 79790579942186610048679940) (lf 3416479) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 92370051022980) (lf 11806492703664705601584) (lf 59930565189677)) (node (node (lf 14026940553) (lf 102265050841116) (lf 14026940553) (lf 14026940553)) (lf 1053944579064422562) (lf 745551) (lf 70927023824959)) (node (node (lf 1261025489527668744) (lf 13893058618) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 12953460905) (lf 47834326425623) (lf 3522841)) (node (node (lf 10671579287) (lf 17046683732) (lf 10671579287) (lf 10671579287)) (lf 4094124061) (lf 1013431976714764448) (lf 3260747))) (node (node (node (lf 1155085) (lf 11543830572) (lf 1155085) (lf 1155085)) (lf 100617059377319) (lf 581699) (lf 17114718443)) (node (node (lf 46730922074131) (lf 102265856147496) (lf 46730922074131) (lf 46730922074131)) (lf 8707655931444491223180) (lf 6241787981) (lf 17114579134)) (node (node (lf 32437673631771) (lf 12885721152) (lf 32437673631771) (lf 32437673631771)) (lf 169328146415636) (lf 123709622395033) (lf 3375401)) (node (lf 106113677910173) (lf 12684992669) (lf 13134568226422340206628) (lf 3359067))))) (node (node (node (node (node (lf 1335429) (lf 3162463) (lf 1335429) (lf 1335429)) (lf 88521223381137) (lf 35738356244511) (lf 57731273252903)) (node (node (lf 86321394720901) (lf 12885426183) (lf 86321394720901) (lf 86321394720901)) (lf 6715398561535624495238) (lf 1613893) (lf 140203773485287)) (node (node (lf 1946361877) (lf 11274936360) (lf 1946361877) (lf 1946361877)) (lf 3288719403) (lf 14027432133) (lf 211114890608704)) (node (node (lf 102815008792731) (lf 13423370312) (lf 102815008792731) (lf 102815008792731)) (lf 30239992635415) (lf 6241869851) (lf 3309867))) (node (node (node (lf 9463472261) (lf 3457383) (lf 9463472261) (lf 9463472261)) (lf 6644129827) (lf 106115691405487) (lf 57731273498697)) (node (node (lf 9961593105864873607174) (lf 15435874311) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 97318121824393) (lf 98531217821735768159698950) (lf 130857723101360)) (node (node (lf 1237015) (lf 13892943916) (lf 1237015) (lf 1237015)) (lf 16040452267) (lf 1827023) (lf 3514795)) (node (node (lf 85837127663781805736230924) (lf 13422420040) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 106115288719513) (lf 15101304989) (lf 3473719))) (node (node (node (lf 1122439) (lf 3539315) (lf 1122439) (lf 1122439)) (lf 2751766533) (lf 9371810785588483047582) (lf 8255283307)) (node (node (lf 3288473609) (lf 13892780056) (lf 3288473609) (lf 3288473609)) (lf 102816082665643) (lf 128107668971721) (lf 8523833435)) (node (node (lf 118208171548823) (lf 117659958689846) (lf 118208171548823) (lf 118208171548823)) (lf 11879702701) (lf 6107619411) (lf 3391763)) (node (node (lf 4228128799) (lf 15435874383) (lf 4228128799) (lf 4228128799)) (lf 105016045559979) (lf 9371954918371161129118) (lf 3211591))) (node (node (node (lf 110510650499205) (lf 3539327) (lf 110510650499205) (lf 110510650499205)) (lf 56627600613411) (lf 106115691421857) (lf 15906726061)) (node (node (lf 1543675923) (lf 10469629980) (lf 1543675923) (lf 1543675923)) (lf 90673421238059478307602444) (lf 1695949) (lf 69827243663423)) (node (node (lf 119307280507017) (lf 126456320278586) (lf 119307280507017) (lf 119307280507017)) (lf 483379) (lf 1540282755446259734) (lf 3522845)) (node (node (lf 14966841503) (lf 139652339056726) (lf 14966841503) (lf 14966841503)) (lf 4094009373) (lf 7181475939) (lf 3342673)))) (node (node (node (node (lf 1335443) (lf 3318163) (lf 1335443) (lf 1335443)) (lf 123705863938193) (lf 69823350956087) (lf 13208364209916567142438)) (node (node (lf 112711552868493) (lf 13422362631) (lf 112711552868493) (lf 112711552868493)) (lf 26940786663461) (lf 55531042086981) (lf 16040960233)) (node (node (lf 5704458261) (lf 15033761832) (lf 5704458261) (lf 5704458261)) (lf 3154468903) (lf 15906480325) (lf 3195139)) (node (node (lf 120409073885339) (lf 14362001475) (lf 120409073885339) (lf 120409073885339)) (lf 1396146124410372118) (lf 14832853147) (lf 3178801))) (node (node (node (lf 10000375941) (lf 3178861) (lf 10000375941) (lf 10000375941)) (lf 11476983971) (lf 106115691372703) (lf 57731273269289)) (node (node (lf 1695889) (lf 17046683655) (lf 1695889) (lf 1695889)) (lf 128105521160357) (lf 8486466157489704943750) (lf 1007699)) (node (node (lf 30238650343447) (lf 11543543852) (lf 30238650343447) (lf 30238650343447)) (lf 8781505959783715651750) (lf 123709085556937) (lf 3178761)) (node (node (lf 121506572230805) (lf 15034024008) (lf 121506572230805) (lf 121506572230805)) (lf 105565532897432) (lf 69825364418591) (lf 3244349))) (node (node (node (lf 1122313) (lf 3424633) (lf 1122313) (lf 1122313)) (lf 6778363941) (lf 70922862583869) (lf 7181459499)) (node (node (lf 5436219409) (lf 10201366552) (lf 5436219409) (lf 5436219409)) (lf 102816082649251) (lf 7969930299079227113608) (lf 1941725)) (node (node (lf 6715326495144419672198) (lf 12214796342) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 106114751766697) (lf 1531274456545771588) (lf 3227927)) (node (node (lf 4228112407) (lf 17046683727) (lf 4228112407) (lf 4228112407)) (lf 103366643761306) (lf 123710025179345) (lf 3375433))) (node (node (node (lf 92919001391241) (lf 10200743943) (lf 92919001391241) (lf 92919001391241)) (lf 56628540137507) (lf 7121298999747529801888) (lf 15906480301)) (node (node (lf 10134659219) (lf 15033663516) (lf 10134659219) (lf 10134659219)) (lf 130303739125925) (lf 1794255) (lf 14093889002893577404478)) (node (node (lf 6789122479188201341064) (lf 13087801408) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 3691405347) (lf 999917878962077846) (lf 3457315)) (node (node (lf 35736342749209) (lf 17047486590) (lf 35736342749209) (lf 35736342749209)) (lf 12953559227) (lf 7181459491) (lf 3490133)))) (node (node (node (node (lf 1089541) (lf 3228003) (lf 1089541) (lf 1089541)) (lf 123708011454617) (lf 34638576148511) (lf 130857454854342)) (node (node (lf 918828891648401540) (lf 688135) (lf 918828891648401540) (lf 918828891648401540)) (lf 10920940892388331929636) (lf 112713432342661) (lf 16040927409)) (node (node (lf 5704425477) (lf 139649252048936) (lf 5704425477) (lf 5704425477)) (lf 7449468967) (lf 15906480269) (lf 3260675)) (node (node (lf 837756402579759250) (lf 819267) (lf 837756402579759250) (lf 837756402579759250)) (lf 105015642742935) (lf 51133398294557) (lf 3391797))) (node (node (node (lf 13221666949) (lf 3244399) (lf 13221666949) (lf 13221666949)) (lf 2751766563) (lf 105015911309487) (lf 66527500509225)) (node (node (lf 1695903) (lf 94568200896536) (lf 1695903) (lf 1695903)) (lf 8560118005452542083208) (lf 12101532530700077023300) (lf 679987)) (node (node (lf 47832446984211) (lf 102266795671606) (lf 47832446984211) (lf 47832446984211)) (lf 35737416622121) (lf 14027432081) (lf 3178765)) (node (node (lf 8117288054694580748428) (lf 139651399532616) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 67624059232299) (lf 140202833862875) (lf 3350935))) (node (node (node (lf 40133852274697) (lf 3539321) (lf 40133852274697) (lf 40133852274697)) (lf 95119098552483) (lf 70922862567473) (lf 16040943787)) (node (node (lf 14026940557) (lf 92369446043676) (lf 14026940557) (lf 14026940557)) (lf 1053937981860438178) (lf 8560262142083443753096) (lf 15839494332)) (node (node (lf 1261025489527685140) (lf 13087752250) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 12953460909) (lf 1531274456545656852) (lf 3408153)) (node (node (lf 10805829783) (lf 819284) (lf 10805829783) (lf 10805829783)) (lf 35738222026797) (lf 123709890896033) (lf 3162443))) (node (node (node (lf 7379382255801213173892) (lf 11274616839) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 88859811120685952352403462) (lf 869299194036617376) (lf 13503516619794991923246)) (node (node (lf 1220629) (lf 139648446742556) (lf 1220629) (lf 1220629)) (lf 130303739076749) (lf 1925339) (lf 140203773386943)) (node (node (lf 7969822190145161576584) (lf 12885590080) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1387141673934684180) (lf 123709622509769) (lf 3260711)) (node (node (lf 35736342700049) (lf 15436021862) (lf 35736342700049) (lf 35736342700049)) (lf 106115557073053) (lf 57731139018789) (lf 3473751)))) (node (node (node (node (lf 2483200005) (lf 3506533) (lf 2483200005) (lf 2483200005)) (lf 1335331) (lf 69823216672815) (lf 1071984270166769830)) (node (node (lf 647185) (lf 1835015) (lf 647185) (lf 647185)) (lf 97318121824421) (lf 1630279) (lf 15906513073)) (node (node (lf 85772108734610) (lf 11543273516) (lf 85772108734610) (lf 85772108734610)) (lf 12819243183) (lf 778319) (lf 3350935)) (node (node (lf 51131384569883) (lf 983107) (lf 51131384569883) (lf 51131384569883)) (lf 101167352037526) (lf 123709890977949) (lf 3522869))) (node (node (node (lf 73735) (lf 3342703) (lf 73735) (lf 73735)) (lf 6778298403) (lf 140200551866527) (lf 15638012073)) (node (node (lf 1140957193) (lf 10201096216) (lf 1140957193) (lf 1140957193)) (lf 32438747504683) (lf 12101532530700077006856) (lf 25233981561)) (node (node (lf 84023517546408279781031942) (lf 109963377180726) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 35737416572945) (lf 15101206673) (lf 3260687)) (node (node (lf 8117414157133615890572) (lf 1835087) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 94905178124558541550665754) (lf 140202833862815) (lf 3522881))) (node (node (node (lf 79791760533807327459983364) (lf 3359103) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 94569074278532) (lf 11806492703664705601568) (lf 59930162339885)) (node (node (lf 11879587985) (lf 105563585773596) (lf 11879587985) (lf 11879587985)) (lf 1417261) (lf 876623) (lf 70927023726687)) (node (node (lf 84122774184073) (lf 12482936890) (lf 84122774184073) (lf 84122774184073)) (lf 11879653521) (lf 52232641372183) (lf 3195163)) (node (node (lf 12819095707) (lf 15034138710) (lf 12819095707) (lf 12819095707)) (lf 33539064438813) (lf 1013431976714698912) (lf 3293515))) (node (node (node (lf 24740957921293) (lf 12214255623) (lf 24740957921293) (lf 24740957921293)) (lf 127005338443943) (lf 680003) (lf 16040943791)) (node (node (lf 1946329107) (lf 105564391079976) (lf 1946329107) (lf 1946329107)) (lf 8707709976289488486540) (lf 7315529805) (lf 140203706269886)) (node (node (lf 32437539397651) (lf 126456722931776) (lf 32437539397651) (lf 32437539397651)) (lf 1387141673934684180) (lf 123159866687688) (lf 3408169)) (node (lf 123705863954589) (lf 864795044787617948) (lf 13134550210374361710628) (lf 3178845))))))
set_option maxRecDepth 524288 in
private def p1862845 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c0c35f44c18d8223bc51c85770c4623a44718875142a2d2c2608b41095d285636088ef14721afc58588f70e06237c478853911c623a450a862310ea18cc31288d711e62a0c1ae86a90d561a0c33484f9169e28ec2ef4b4f91d221d42dc85d1017601cc072809b006600c4268861505692c2e36088ef0c4623a443a88f10c66189446b88f30a722c2c3408a0f0df61be40f380ba94731b04477862311d2238c43a85390d7e28e45a788df0e0623dc5a88a150bb6178c2df85b70fae13e433486a296a319f45a64b4f8c4623a4471887506ba2ccc46b82050c5a178c4798a151683198c33d86a29473188c35486ab0ca62d0447488e310ea1a0c34088f70e06237c50a85db0bc6076c51c4b4b8d822d04360862316952d3633186a2969719ec30b4b498b6a15b25a3c14501752d162db86f8968707a422f4b4191e618944784b3f8502187259ec63311e12cee2548616967316ec34086f8966f003c091456b805e00cc0b8856b099d2cd629c85da96670d841a680ba966314f405d4b2f8a7e17823ebc0df064202ea386c70d0fae1392596c36707aa0de2595c5e50bf92ca642d870e964f12bc31e84aa964b031c06284609647191432585fa8b8f07842c885c6964315042b140c98976032425b4b1f821e2c761bd8b1b8d6e154a58cc6c907792c5e35886f0962b022c5814b138d5a1ac42ff8b1194420de2587c6370d852c3612489f296171a141a586a896130cac19082b8960f10641c64b05842e11e2573c57d15cd2c0e3b280bb1603061c21c83cc8ecb0b1c3b24aff88320efa57ec4a90ae92bee3ec84e48ecb10dc1e547278e4e1d9256fc20915bd2be651586be95ef24dc1ed891895eb10f421f80ba95e716ec37e4af18832260a577c25705612bb616583ce95d710041e64ae987ea0f32573c20b02e12a762138a9c95930f341e781d915912b9621d839c95c709f421b839895c314bc2f14adf841625ea56ec5a704162b6e29c857d0bc52b661f083d512352b5e2398ad5886610d405d4ad3857208ac15d4ad1884a0e72567c27d01752b36527855295970d2c15c4ac9864a02ea563ca7b08c52b1650586bc95871af45058aa89583118c55fca7b07012a0e1a98a82957b176c2f181db04352aee221839c95730fcc4b14ab78d021bea55ac57d0af6275454289de903b207435e8ab38e4a214a558c4a90ae528ae5158462946728cc3064aaf8806258a556c279073d2aae52a837c95530d941be4aa78bca18942ff4aa588621bea551c0151543120c24284d2953f28842ff4a9d885202ea54dc81d10821fb2548c27d15212a6613c8398952f0c7c54ac1d901752a4e1a580ba952310b41cc4a8f869209f415c47678e561d9a3c5c8410f152836506881a951b0d2405d4a8b90ba206a544c2bb057208ac12f4a87842e05c2542c5410aa5287629c86aa8f7f1efc50e86bc950719ac3554799895218723afc85b0ebd1e263cc88510f112a0653a86c094ff13542698531093929f61a9835d123929e642686c086ef0f8c53c837714f728243dd4a7987c6116a3c2c85b0f0929de2a98a75942e2132539c63f056d26364c6801494e3150435c4a6f8a721352536c3ab130129ae44c89bb0175255e4ab8885002929a62be821702ed299e1ae86a494cb0d74354477790761dda3beca2f0ef9298e0f0819894c310643784a5f82ae1e863d088610ea9297605384e50e76216c3ec4a5b883224fa518c40f146211723d5c72b0f55217e430885e909f21444274a599046212a432c1dd01e6053a3d2c86510a21e9252bc26d0c152956395879e94a70564528c79710ba1d5a527c7ef0f39293610a80ba9497210c35c4a4986ba080423b4a47814e018439c88590e5d29160c383cc9487182c35a838e8e87022c181471f814e1c7c3a14a4184820de251fc08b01c928f612783789477081451cc219017528de3cf86c1143b1cac42b49fd86be01bc15c482f84920de23f7c7270fdd1cb61b3837a8e2b0c0c17f822d05b91c4e29f85de8c8f1be434089b30d0a22444d486fd135626c44da86250c8e24fc218843b088625c44ac80bb06ce0f54360884d0e421e5c1bc837b04662874124824f022a241449188e506be022c1fe83028c8f1bf44da89b10df21a044d98625080226ac44889a9130e12b433e868506ca191c4d68575024e1b041c68711945e212a323c3650c4a179420089a9130e261444785410d82212c426872d0e421e8442187970fd6206c1c6838b0d7204dc09c827104de1c4432d86470e260de41be83d3022a1b5c4fe88e48e27093c12985f90002153c38585050e1a20bc3304711912226a44d38985111e17f42fd8253091e000438787130e221c5439d87db014e02f405d843f12b21b2c36684e4946b1794122826d0bfa182c519c819104721844114a3187161ee4517c8610f4128b622f8a2b909e21443de4a298002029c387885b0e75289e1b3836512b210ec49f4a258002288e38a871294431e6c50fc841103928763358923049e26c250dc36506f5286639587be942f21743f54a158b3a168c27c4a13891e284600084e50e2621243ed47238e461e62507c53f06be1aa2506c85d1099282e4268a0990ba1e5a503c0a706821ce442c878e940b0fc41e482fe9407083c0ff80ba9403189431989b3050224124ffc63b05020ae227ac4f5002927f62d085a909f1) (ReplayFast.packedGroup 6 0x1d0405347298e72029a38dc73d014d0096394802480031c6c00047178e2e000238ec71d00012b3e1d48ace974f2f845f8456b80822e9a013c0270ad51f6629087d8962b12045d54aa187e22c5253fcaa114fd28d63148a34948f00fc5234b758b522dd2524c3ab14912f7e2128bde979b18fc5e64c7f842e2b6a180c66706012f4e3128b2a964f12145934b0786da2c1a547c3a5151d28063188a0084ef010c13b4273808609ca09dc041027509d602182748be312042f846798a4219e224ac47b092919de29086768b63147c2d845b38a3e16ca249c47b0925018601f806080bf00fc02f405d807e0172253c045094d129602284a489470114251452d8a3614b209fc041027d04f6020813c979f18ec5e747d78a521f5a585c527161501e6023807880ef011c03b407b808e01ea0a8c04902a1053e024814e8513012c144428780960a1a145c04b0515126624184988937120c24d45c98a4e17222e2c5270b8912be24284ae89571214255468d8a521a32256c48509592d3e1938bd2835f06bc5a745c78a4e171a432c04910c931f629d80ba98f710c423b4c798bca182a63bc5410266158a39fc73f014d2ca60008b290e991d4e3a987b7107d31d631182b898e70dac1b4824714491c3e387800098e301941584c6f90a6287c3014c69877e31a41bc4c6d82d61772635c3bf18d31e543d6c8610f592a5e06f8a9698cf1ad42fe4c6582960e72631c5b70df931862fe86b506f9317e31b86c098bb14e42bb85da949721845254c5b86b20d1c05d4c5985960f2a51fc071147d315e243854e9447060c0008a230ec11f6627286770fb2216c41a4c5590be212a3c9c79310761daa3f5c06f17c605e428a802f01351e7e42b884d0f8221743cf87eb17432e841bd4c538a26145417f4c518092012c1d14c4f8282048a626c00b0092000c023812302dd312e34286a6989305242b74c478092012c1cc4bd792ba2f5a622c07502f1310e1f88c41859a0f2a61fc67d0df530f645a8249119d30ee0d584749873142428986a68f2f043c3cb885d186f213435f4c318c621b0260bc3ed1862305a61ac5af0b5a2972619c54d0a9d30c621583ed148b29145994c2f84c60ae2616c6810d4930ae053873910b21da2614c6710d49309e05680ab0891309629385230bc12f9e4428be712c11cfe41d873e8abf157c3064c2384660ad2610c249125d307e1b28b5c983b127c2684c1b8b1e0f3251fc53d147d301e04581b497e32fc4603449d8906127260cc3eb182f10ac23a4ae78092011c43a8ae710e1305631c86810d512f9e2bb8be698270eac23c4c1186ca303e3198c0d84922e5a388c7110d7d29d62a08a750d7d1536359854d0bfd302e2a08550959f0e741cd8145159d30260a48172980f1aa435585130ca613e2602c0ef180700d40914c018ce21bba5ffc1e301752ff6286850909992fee217842d01752fe621288fc97cf16ec2f0853b17cd2fde1f688da97eb093c120891097e70d945204bef97de18dc315891297e3120c24284cc97df241431689b297db21e431b8890951b0d6c5464beb8882110c05d4be9829205da5f3cad50df92f963f9884a97c701bc0724bd597aa18025f0c5290a461aa25efc3ed07992f762a0856497b709fc345861897b30d7423b4bd7910a02ea5eac48709ad2f4e32b82d697a30b2c1184bcf84fe1a0c30c4bcd86be2f2e03982b897931a0431c8618978f022c10381be8e1721643858000978b0c241c54bc380ea0ae2399c8490e6529d653a854e97831a0430b4a91874a2a425dfc34f08e12ef61bd8a4f0aa12eee28a809497731afc426885d0fd604545d08b5a8fc31f842724bb785ae0f425dac15d14a20dea5d9c36707aa0dea5d8c365071d2a561cf839d06522a52516ca2d0d7d2ebe083815c975b043c0ae4bab8bd617b45084ba98d5e15425d3c12f025628a25d2c249155129c62448a708f2f1e5c3f58ba386fa2e8635b8550973f04cc1c64851894218323aec355068a02ea3acc8510eb11cae395875c8e771cec0534b9d94a205725cdc5e50c11206e19c881a9733100423b4b9796aa1b02559c1e103351e0655987808e4b1c943c04b95809e18fc15a4b938e221b0218dc31b05b12c3e140839a945715043608a750aa1206e5158b0e8e43206c3908a789723052c1cf4b8f87b22e3a3edc7db09c92e3e0f9845e90371fac40d8b8694e317942fd48438bca15042a98a710fd221844214b8d829215ca5c5c263052d2e26027829c970f17fc3598552970b12245424b838912155a5c0c14907392dfe200839a96fb05241d4839c96f7043c2a94b79953e2cb25bbc62b0d812d6e5ad86be96eb0fec10486d70a2e06fa5b9c16105612dc631f86aa95c315f45704b6f84f20e6a5b6cb5b0d851f761eb845c8e33139438c87dc96d7024c1814b6984d210541c54b67864608bc16e4b6582ae2d8e42a875b90261d6a5b0c3db16c10c061f982cd06012d861b38a40949b080c5264b5f82920e7a5aec26d07152d6e505837a96b318a4136829694630d941f08a3096af09b4317829896ab282c1bc4b53821e0e023f9c8610fe5098621283cc84b7096c0038260969f03c45a5c58f03312d06109835b075611da3dac0a708461cfc41d87b49617076c3a5c0df0175046600081190e1621643a544c18d821304472863111e128e62dd86f8942b)) (q (ReplayFast.packedGroup 6 0x2ec33489a11642188c09383a313e6098c63c4ce386ce273436b866b0cc619a45868933190a0df450487bb19c626043ee840118c627b2671c43108ea1a4c37d4c0186ce234c4ed810f129e1b246718c0107a60dec50487bb19ca26042048339171e24cc1fe88f498030cc408786d70cb619ac4f98b0d12660df419c87950f3a1e6c4c0885f0fde287c23a84790b1210041c989b51802331c4fb4ce386ce234c4ed810f19c60f4c1bd8a090f76339c4c0840908b9339e46989db19cb043c1b383d306f632541fd893311ea09044f689f30f36287c3ce87ef0f2a217c52a86c906ce043c4cf8589136a14e42ef85e30b5615dc4f2854116f6154435c86f10dda14042cb85e50bce106c3ec4ce38d920d9c08788ad139a272c455899f0dae196c33586630cd22c344998c8506fa0f6c2c187950f36020c3d6878b11ea0b9c03e81bb02f606241df840108122604599847499c3049c0ab4c018c72300266fc4870a313006600861899bb05ec2d5859299b70a5c66cc2630c312176004885c99af10245c741298bfe208440f8a550fde0df435b8b7a810709045a9879b0f161e743fc82e705ca020c040812899ab11e4239842f0eb9307660e85608e7b098c09383a28253043c1b382c1057e0b0c3ed87e1144a1c7c2a2817f02521cf2651c975194533465d9840919a1322e0048c8a984309046104cd3808200fc0ac4ac797660f545634cd194f6117a667c7c9127a128c1be8609199b1db43cd4ccb84822b02664c41108261c6a663c5e50c5217f23e8ca8b0fa133163f68a1f0bfd330e41085fe995319ac6544cc18cd20d5265fc2450bf932f60938158997703bc0a84cb983e623ba65bc943002600240088838996b1fcc3aa4cad93c209144954ca1891217fa646c71b0f92129256bc26d0c5219262f2860c8b1318d42448b86834306844b44355801232320d0cca107060db44c0899f13b6234c45589cb0b12100420c8417082a27ec1aa893315ae0f4c1fd83b111ea043c1208b6108ee1e543ce879b13da28bc3ad87ef0f162bcc4f28541026606846568b7b0aa2055c2cb81f10e3e0cc417186490a061f8256bc3b108e51626469898106da0e0c2c489fb06aa24cc5b08795145e2e7c5ae89e513ee1a0451c89ec86ab22b44e683f9076211e41aa8ad68b13234c3648c9512662d843ca8a2f0f5a217c37885890ddd32ce0ef81e70b2532561fc8c94990b00246424cb1931a0df2657c65b0dad32b609981a1071e056414982e699570b042f682288343150409985510342055a076c545025603b23fcc33b00fe0b9a2c4c87504d22c1c097836d16ba2e7c36483db16320efc16186770ff2162440685b09953249c3348c938012324a653c011102532962a285509947004c0088009105932864ed88d312d2100c0878bb314121eec5c787dd11ea24cc64fc3fd192932763dd8a091481326e087837a9933199c32c4c97824e2c1a64ac66b0dad1e1e00087870589324e00880131001324603e82e68fbb0ce43ee4c8f80222102646c0130022255a645c0130022205242ec01310b932265cf8c770802321e2d586fc990b004c008883a9907099411a82989903320446c83d711b932061ec83e512352fc6122829c97cf27a4319890e9757241c4808a28964f0fc404582f8960727a411f8afb932626fc44f8a28934b14fc2f149a18a7e1aaa3a1c3f10e852676165825704f208c2237c42507d60e9c237875d028a0e724ccc35708e92656620801093230d94446837b131b28243d149898b6a164a1e8c43b07a1261e038853d01c925be0c78bde927b0da41b58a24924321841e6490388760f2a471c06501c923062f38a4a913317a4525489591ae0924478488d86ca0e3243ac365071521860ca84f290bb0044423485b85fe0be433280130012097242cc95d17cd009e2bd802690930fc4581401591420052420c871108120ee456883a9073220441c482d911220b2423c8991319209e44e8826902f22a440b481590ea2052409c8a51025203e458880e900f21e4403480190fa20023fec8910ff921162928b2689f3225427c47b791261eda242c04d090912be29284ae8957149425544ad8a4a12b2253c51d094d129628e84a48947147425144a788fa129a252c47d0949128e23e84a289f3223427c4013802613e2004c00909f1004600884f8802b265400a48419182005241dc9a1002920e649e8014905b25bc00a48279322005240bc99d0029205647180149027266400a480f934a0052403c9030029200649080148ffb261c00a47b793120052279c4f300291216242801489d313a400a44838906005238ec7b70e391dee3db877a8e6b1edc39a44e5901e1392053c80f014d000640780008f97203c3e5471790761c5a3fcc83b107117c642485f08eeb21243ba474f90921d3a3e4c8490f911d1642d87448fbf216c57d470f90b61c3a3eac85b10011ca642c87288f83216440340258f8200923c1c7c10f051e363e0878c8e8f21743a3473990ba1ce239ec8130e791f4e40987f88edf204c3ea474190821d023b6c841104d1d2642087d28ca32184328458b90c2162a114c861045103b643080ec8d73211c35c4747908a1ae2328c82d0ca117c640b85f08e8b20542f8458b8ffa162a272c7df09c908a63b682288e831dbc11440ed8e8a03b239ec74901d91ce63a380ec814f) (ReplayFast.packedGroup 6 0x36e41aa859d12c536ee6db86aa9b7336dc1e9896916a2198c4b586d70d561c0c4a9896306ae169c48d83e711b936de29c89629b6b18fc6144db38412304a6c8c5a906a91f5e218847308e236443eb4db18d021be40f386fa9b5f18b435e4dad96ba09b435a860a9b572f4c6d4ca0d0d81369e52c860e9b4b0d941bc4da386a61a92529c1e908ed20260998365021e294c64d45b3901216ca6d0c26904ca28a26cfc29102b136760f2814e9b3703f4086870e9b33320c1c747d18bf61f4425b4d9783d205ba3f6c76d0fd918be2d5862e9b2b041c0f98b9d973a0e026c9c73b0e361c3c49e80fb06f5319e63383789b23075c1ce4d8f927a292a6c6c4890251362e13186109b1310442098a5c98e70e04639837a9b0f190c5084d85805200d415b4d83809e0ae217cc25901220c0c17c865505b93606073813a9aff0a0c1d14d7d8d02188252fca5f11191cde1f1845e8a1b143424e40858e521cdc0424d7b849225926bcc5410ac135de25b860910461f3a6aac5ff009e35526bac1270add35ce02783310561331e3598608905f208c30443218d561a8c190868c8fef092466341258c4e1794092474986ca20ba092c7f50fee2a2c3a4876d0bfe12ec148860c823f047c00281249ae308341ad84789adf285c3fa47a98fde1ea26b6c10f13212a6e54d854e8253043c0944d6b94961e526b4c563196a055a317c62f0df1359e3a8813c9acb293c1bd47c78a821514306870f0f8e128a6b1c5310a31356e1918d5a9ac3042c6a9815d0eae282450b837d00462dea6afc25306f9354e00d801d1aa535760c583cc9a8f2e7c6a38c769ab708bc16b4a9386be2a4a6acc10903e60f8c0ab8b1f0ead355e1b2840f07192c7e5048a17163d355624384ce8253092409486b50d66354e566837c825309240944d518a72135a6a4c3a7029235245344c7d8bba178c2df8c7c9a9f041c1ee837a9a9b1ac43774b47874e2fec1cd839d050a2d1a69cc65d1a71151e2a385491421352e098812d145135261d3821700e22fec23b4c8386de0dc43874c3f887630fa344c6890df518be338860887ef0d5c1fb84748487016c317826d16ae320c1c7829b04860cec2b54d478fa61ea26a2c14b1561105e20b84150e35350e04b81be9a8327bc4db89e71a7f14e42bb85e29a7b26bc25489de9a7715142a94d398bce32fa69ac67f0d4d315662a86f0906b101c69a845e8f0b1e1441a86769a6f0c5c18682969a6b070c1df4d33861a1f62698c5e70bf52da61b68b688d870db409786c29a5f1acc3064d2d8cfa1be2695c7db0bd2289219bc33708221172694c7850e75349e31c82830c31349616486589a470db45ae4d2188321bba1e2c4190789347e27288329a3b0cfc0fb84629a3710c41ce4d0b839e072c1e242398bd208e20d0ccd319e22972078c1a101e223f448588b5021e0d9c68d88ff192a342c47c4d1b86ce043c1ea8b5a9a332d9435f4d1799ee284211ac23504ca0a5a689c6af0d961b3467b87e0991f0a74110829a8d87105c1c640f1834203c44af86c30c66275a361c8c9191e0f4c361885714aa0d9c5b0837b1252041c1fe88ea9a1316ac3784c8f8dae19ac4948ac516c121764dd885c81e306846898d17117603c41e986bd10ae29541b38b6106f622dc08a83fd116503c645d80f10dae1b2435e884b10ae213452a8a8b0cb6231c462886f117e233c1b38c3d16c20df42fe8603116e040c08b854d0bce123c244866f0cce22642c180130012323a078c0f11a12345e31988ce9a131b0c42b8a5507a60d9c61e837881e32354467863304922b141b386d7118e21c45b0837d165a22dc07b8115117a19bc33388b3037e03c46844d138342344c68b83d312ca18cc361885714aa09245a94d1792ca18cc3618857109a295454586d7021e3182689c10f1a2534563348ca29a271afc42b8a551a260f4c6834d138d7e215c52a86d70cd60d9c610837c9a2314d42ef4d0f80aa07c40ae4ca7938a19a40098009194d343629c85de9a170f6c5ad4d0981162b5423a4d0786ce326a682c421083e1cea630c65b12ca09246304239847217f2681c36906d6091c5128cc89a03339c2a88cff99ee33d267ec29700360a6a3eec4090fb933ee02d829899ab33541b6893a99f3010401f815a8f6300043d848998fc21c3438e87c306e6226424a4cf78aa214042a94cf58e3220142cd47ff99ce1ca439f87ff101a16c42a08a850aa214042cd458b8a8606042cb8ce70b1533ce67385b099e311fc23d855299df07bc203845e99db0cdc202845c99d71c3c40485b099d307bc0e8815699cf150c2c2855099cb043c5d94ce3838e07243784cdf8a42147c3764cd588fe12045254cd186e608e42f4854d149530062a984910e1d06860d089148ebb24243ae480787aa33423aec0090026004440342f187f23352078c2f10eba06fc0dd80f10312002409047bb8eea09da0d0c1a113b6234c4b4894f021e0d9c60089fb19c60f4c1bd879d14121d6c3dd8ce513020ecc66f833912660ff447a81f3171e1004670839c99bf043c1b3837b14121eec3ce87ef115a2734563845d03e610044f688f50dfa1bec57985b70b7e19f434289e5190a02ec2a086690a6a023466f8b7a99cb043c1e9837b0f2a208c3f988ad139a10c437e86fb0b5619c4340867d0d0a27dc4f68af30b6e16fc4f28c851666))) (q (q (ReplayFast.packedGroup 6 0x1427b83ef124238ce1e7842705ad331e3f98823198e1592718c4890aa538a6212839a98e3096463844c38aea130c2b84799850218f43cc4d719c5235c45fd4e2f951e09f41a48e2f00560aca255c04d095538be0568077151d38b613e8437073538ae1fd85a90dad2efe1fc8bbe9c5311c423983491b75192631386489c4f052c2ba48518c4e17944284e25873e078c1cd4e2383ce15d2710c6ab0ca61aa270fc43b0df538763e9881e9c37021c0da4e198df61be40f385c49c2f0124025839e9c2b37e41e84e1384fa11041cd4e11856600ac15c4e0f86a2019412c82ba9a5f34bc2b24df981e637e2706c4110cea1bba705c50f0939382619282d69c0f10942384e0584c6360a701c4331c031a1437d4dff8a52149c37c46538ca61a326fec075057537ee03982ba9bf307740a84df78cf618826fac283073d01e603c81769be705cc0148176805b00b424e4d8d8c6a36326f8c005001e09726f7c4f70cae0f3c07981989917045408388c891d323a46454c55942a103c62a474b83aa1d2a6f6c9cd0cd2198c642461f8c7a12a430f4deb8d5e34242c94de9864a0ca41184de787be0efa6f2c0110026121441385bb0aea15b42bc814e9bc7090447d4dd586ca2e5a6e6c1151455367e6cf838e9b8b09241b580fb06f936f62a986b30bf534ae35a8c4f989e1b020adc15b12c530761b283e71b812c7613182b0910b179c695488387560d6c1a48bfb01760e860a283a0843b0d741d2828113fe2f3403a8bfb08ee0e840eb821c82b7220c4b4815b0d812166093899082b72c744a98859033a25a44ae88850c4618c4312895912ce056c29c835d143a36f454186690cc61a0c48d83551476093c2ce8c7f1a7e343445d89610b5616e4083895f01760e042a080730f2a03943f9809b00663072441c85714aa21644b488830c4618c44ac853915063712441cdcd110622ea6e6cb1d12a6215c52a88591b0e371648d83e7049e37326c3c3ab07f20d3c5824883909a285c0838dc5049e08fc129891b12be37544ae888312aa256c2ca85a30b3a15442ab83550a8a150c2478d869bab2c7464a89529b8b21345458a1710ae29541c0837d07a61ad435b895f0bfa1544630c65b1b0921664b488fd0c66092442c88bb020e1b0442b884d14aa285c545838106fa0f4c35b895f18c215446c2c5950dad1e0614b87810d8121664b488fd10b225644af82490c6604546a4c4890e41216642c8962998319f455247c39b622adc59984331661124e38587c30925313e50685fc90b32c744a9821712d218cc62783d307ce246c4af811515b6257c2be821712d2257444285950b461674515835512c22164333853913320d5c2f081e70d4e352433f84488d171a2c21986fa989f257c4b482490c66045451b8380963b25a41f18b1d12be045462789670c4a258c6c288fd049233026c2c53912d2189431f8a831236093c660c381141221346e24c4f92be045458e83e312d2313c47e863304920e04504884d12c61af431c8cc0989f257c08a8b1d07c625a431e8c4f117607cc4b18cc116b6378435f836508be215c49b84010e560a0467083a2989f2c7403a863d12be04541f1819d12c615f46608de306ca375449b83a905020e7c6c28c4e998325a438185391981378e5ad89689bc31ef442786be9bbf031c3da4ddd875205140bb4ddb875227fa6ecc3a905020ae40bc817503ae2a4a6eac95d110a0d946ea893707520a0415c8a9702f12c7658e896912b218c41f18dc510ae29546e6c381022a257a58ec96912b237344af83e316ee04542448857109a295450b8b1c9baf0c34184860a9b9b25646e689669ba318ec5e04dcd849223f4127891b1b9a37426eac365126e374e14083a9073537464b4895f0c621af44268a1707c604542448b1b96362d6a6e7c28107522d7a6e6c9690e0625ac31d866b06a630b25aac6b50c6609245aa86bc998325744b5868116a21be435185b7198130de5048c369b9708fc129893d0e1e372607f837a9b8f0de435a85fe9b8b1b044b44dc3847e28926e0c24f172d36fe08a8b849b7708346df4db98cf62cea289c67b0c31056e31183d312d2056c4b286250c66259c47e83e315b2237433583530a2636de33d86a49b23127c6bc45138cd61b5c4ae85a11b2107f61a98b6a82b725a40fe88fd02b6259c312896483fb36e44b4415b8a26212c517815b04c609fc140893710ea10044a983d312ba22141ae84751476258a0adc9530a26215c52a83d302b6246c1f388dd03fa1326127896483fb188c6dd895906ba07f46db86a9182a1a0c5eb820d179a11d41d28c2683fb36cc45d81fd08f20e9449b8aa9021e257a0adc9530c460f4c4b4895d069e056c12c89650c6225643358a830a6214f464a86a50cf61a0c1aa87150b4202520adc953069e144c42b872b109628bc31183d305660ad41d283ab009e24dc45d836509920e340ad840103d211d2264c623069e0acc1d588bb074a24dc15a8127026625845418dbb12b213245584dbf83fa02ea6dec5390d51144e4b486bf0c4625a46dd89590a26254c4b1853912ca18cc56c8a8311f936ee4b4863112c9144e289862312d236ec1ae88fd1b7318cc4b2451387a625a44ae88850a262594312863312ce23f41ae8bcf1662258c51d8d0d08ea11e40f383a508912cc660a8db11661144e289862312ba) (ReplayFast.packedGroup 6 0x249c12280b91b56272205cc5250a52185a057c0b70cd60a3405c80af06c62f8240ec24905310b662f284a1146629c205bc66b1212273449380b70cb6148c294881d12ea0d7435489c50c76272416c895d049e0d9c1ed8b1117a520766ec89cd09de13c465389270cb63a1412782630e0620744e4863b05022f844a1833114612076312881c9d030d94207838a9bb3249c6ec89c9016e13bc2788ca705b22574740897507ae37644e4865b049e0d9c1bc89cd1c6738cc3cd4e819bb2272432d85230a522994311895d0bca0d9c12783db162217f216cc65b0da2093c2f284ef09e2148c29384e71d0217f44108a5505b225d44e08e7d11d20f2c4dd8425022a2aa44a142d98bca3a0416c89cc9d0318944e642d9849e0f842fe8821151629544268da50d7a250c381890313a102de32d84ef017213c43358ca9194e0b6416b8d5b1d023a0c4848dd91392149c29489cd016e0fbc1e389750dfe1c0c4e840b7939a02dc4ba87031d0b37fc4e840b7801e13bc05b84f10a46149c273824f17a627044108e7d14aa23a40cc83e704c236944a14e838a4a14a4741862113913a0e3148e5313993a067408909048a196c74189c9139a24245e98a8b109a36ba741c5250a521882740ce811392376631d8dd8903b20745e94e81939a196c31286bd109a2a2c1278bd285cb0ce412082e49cff16a42d080129cfb08442d385de9cf7389471680ba9cf3073c0ab4e7793ae043c4674e7594f6286a6bfc24913e1058e141800f1afe0e6c0b181509ce7242c4eb863313b539c652881569cdf1ad41c5477d881e1df2397c70b0e5d2ca608788d28efb2d643be8c1e8f771eec6644b27822e040c5948d8095db282c1c0485b941a2a9a17bc2cb07e20f2c1e781df05ee00345768c5b164e216a6f4c365173d0bde165800d15da0fc4049808b00262a7457a83cf03be21242238de9065a0bdc32c4b27859600341f88257164e0f3c6f481df0175216e17f866d10b52b0608381f3158139b60dc81bd01a6025a72fc419071538d6088893c95db0fc40c78aec98d334ac1be4c17821e154207ec0fd19492bde3b9827685930b241088948948b1aa428586a48593397c64a8e5f1102250c1648a45037e06e40468c6912a2305c49b89511232397c36b8e690cb632dc4a58591049e2bdc1b386f9129e0de4340879b129a38ce50f8bd298d30b2472f8a45037e02340dc83610db239a423a8cb7031e309a126c24d1279291607b89191cbe22044a186d70cb6252c127894f128a29144a88c1715ee0e043ce879b0fde287c5e9894d0f8624fc3188aab891236f2522ce5f1cd21b5c3348cb705920d8423c84750db2309c7198e35031e04840dd816b01ae178c4a448399556215a164c9191cbe22044a182c901ee291449b883908022b544a886c90dae19a44a58af706ce093c1be87950f5a0efc0bd81bb005e025a41cce5f1102250c23a8b331072001c36b8e690cd232dc04b8189037520e61ae82c918d239b441c811d076139b608d83b0948b22044a18a9d148939ae0c781ba948b22044a18a4508e931a623c894311020b2472f8b3308e6077c0dd802f18d2025a164ce5f037e0b24634c5171c550b2672f81b902f606fc48c88811286025c7358b3308ea100456a8a9d12a224dc16486c91296093c1b38c689cd7397c0dc8189196e39a633186d69ccf02441814e65814e20f2168c42705a20f2a731c47908e60d8456a4e61942e2e8a18dc2d906360c9423a4e5b831e0f321fbc65507950b261e98e33059219ac57b42c987a638cc002888112861b5c71585a1196e2bdc1ab809105fe0c0c16480351b7606d41fb81df033538ce0038e5b1c661b5c72fc5a7129138ce3348663196e063c71983cc9cbb198c65b4e5b8cd60d5c64a80911c56168417f82cd196d2ffe023847908e60c7c06d8bfe9cb31cfc3a8813e9caf27d4207894a9cab091c11b8a249ca717946d48cbe9ca30e9c1ce4c2b985607e23d0c7a10719393e58b8b5c97a3095c5e84bf18c6a2fc25c4c6290bca09243928a1f0fee17fc32d84870d56135c1988b889c830f3c0f38e409c9b1a143524665859a199433d86589c97063c2c94e49875601bc0b74d0199e234023e3c47f0f8d03b607e80ec832b002c0ca4dd98a4a14a430d489988f62262041c3e701051ffe28f87fe9a03147c68047c78d661f1a6d0c63b1bb1354e0218da09a9701046a54c7d822e354a61ac51f186930966128c7c8b171b342c54d71874a35c2249c47b09250be600382f89b2b0f8c6ca454788fe151a5d5c87717552a5670b8a949c5f0e9471741fd8cda07f26a7c3671a9d32ae1b98caa81db0dc40764e35801638d2638c35118e129c63138a709b7318e46dc4e478cd624ba649c92719250d564ae8354990b27346424845809a2112257c04d095d12b602684ac9c8b0c9419686589c1327440048e089c8715f46a84cb186ca043c658838e9c830c942234e3f858e0f2a71ec58d0b911fb62f285410942122430687ed0aa538ee25085410bca189c24485ff1032207c3f9876f0fde159425d8553024e013c07b81749c730b341e74e37891a094c2ff4e0993a2004c008880e85df179431385fc85db0ff433386d685d30224002803900560bb417482ef079a039428c81ab0331248621383cf045a0b5a0cac195001e001427b89211c120f3a71ac195001e)) (q (ReplayFast.packedGroup 6 0xcdc42a876f0f06091c615833f00b20334647829b097a09dc25387cb0ef1091e38186bf10ae286419b8a551096217c20981c919c61bcc58b86c516b60de433b81031caa20da09dc9ef07c60f541f088ef12c624b417b87c1027628fc424413b87c623bc1ea896307c224b417b87c107a61c0c35f884d142e215c52a8a19121e26bc2bf86370ab205240b68f07011604ec11b840108c20cc43358303140a08cc0dd81b50b2a03dc5d1423795d2310c1ce818f02d63bcc754413b87aa258c1f188ef07a60f8449682f70f823c1c05e87030d7e213450b88570f062954425885f113e264c4df815308aa113409d81c90386071467186f3162e1abc36286c70ce21c341ba8247046e33dc39c8a108e1b0bdc3e08f0701161e041be826301ee0e8c5e381b5079216842d48c991d5104ee09d81f90de61bc43b587690d5e1b14363873f0e1a34dc1ba8cf68f83002c0018014827707e43b587690e7e1f042d886c719ce1bbc1ba8d3681d7360409d80eb16b5323628e8c8c9e2f01040228bdd11353c561b5813a8a5314a41bc4f13862a1ed2788c091108d3c3e13187809e1b0a0431d861c844b089413b4f0382ca3c0a785c11b023a209a784c11b023a211a665c339199529ee1208b2d14f61f72783cf05160202ea782c285086e0e8a0b6c16d1e07081c54a4f0187c60e0277fc14b01ea171c7134efd805600e42684efb831603d277cc4bb0192017277bcb411dcb3b9437e4ef5849e24b23ebc431074e311c3eb4edd8012004c76e4ef38b522f1a778c66f1d553bbe08e8eee98af165462b4eef840e05c2776c43b156d3bae1d482810731305629e8c1491070a044414ee9811638d2773c11511e93b962e180ba9dc70a0444182b89dc3084c10080ba95a305245684da38c76368a76fc5c10df13b7600888409db7223c4c289a71362370c38d4ed9840e02ea76bc0090022004c4094de58012379276ac11d023620ea769ca9313fd3b461d4839e9d970ea47654aef98e20d44577883a947f0d641038a3e9d9f1a8c07186a49d9b0a0c30e4ecb9c2e2fac5674ec780e23b1a764c07101753b1e10381789d8b01a46f98175152e00d41584ec3979a02ea12ec8ad07a60f8c1f083d511ea24cc4b482f70cd621241ac808b0e860bfc1668eb3178e047412e4ec18b6a382275fc3a507353af621886fc966b15dc2dd8b34908b188442286189cfb18ec73e46878d0e188275aceb51d770f8c1ea88dc9d730f544ab4eb792ee0f544af4eb592a60f7446f4d7187f635c2759c5a10b523212758ca9316613abe21d83a29d5b09f405d4eab8012004400988269d530044004801300293a9e31b863313613a9600880130012205a751ca0d0bfd3a8629c8e969d3f013c2674e9d8a6a321274dc5a31d3316746424e978d0218e43514b8b97160e6274ac63917813a4e3118bc09d23004c3fe4d158cc63452747cbeb0dfa1bec2e18e8d8d0a02ea3ebc7d7154930965018c249d17293c6b64e8993aa169c4754e8793de169c47b4e8584c610041cc4e839bf20f3273fc6810c3139f6340861a9cf72fd461088f89b3b36742b640af815e39fa733c0af1cf52ffe0578bfe951b02bc5464e63815e398a17bc0af05ed1d2e057874a910702bc4414de5815e37926b8c0af1ae10876057821c966302bc5984da1815e36826ddc0af1b751f0e05787c2968f02bc5a34a93815e2a4a178c0af05e100260578008802302bc0084995815e2652009c0af002511be057846e97f702bc5fd4a97815e2a5a5f5c0af17d52bd60578af495ab02bc56a4acf815e2b3a62dc0af18b52a560578a94966702bc5994aa1815e2a82526c0af149928ee0578a3a959302bc5644849815e212254ec0af153902ee05780ba940702bc5014e5f83ce078c2b84e35836a06fc2c7819a81bb037407182b8995f0f4c6574dff8cb637664e4896898df10246374d6d89122dea637c3d508bd2f86201845c962304545d94a33890e1342518c3e7143528a6093839893a31c743e649cd826635b24e0c4a10ac126ee1108a2889fb13f452e492192420f324a1c24918d114a671a83808a4f1ccc02f45238bd208a2143c22f050d13c60f480f089df049c2b344e782820e7a05bc241070102be05b80af0a4614a435140b7939a02dc4e08523015e14a435383310c4613bc27884e71bfe274438186bd10ae286429383551376272447489430b2a0f8c5dc49438a4602bc29486a70dae0f4c4a149c98b4e27161fa86d68a4f13bc27885230a4e139c204846108ba07a41ec85df0b4e23a24d4c05f0e661c6a4bac18b1aba0e5407a49438a46149c198846303d2177a484c26d072102de05785230a5225d405b890906ba1a9a493c2591ccd02de4ba89cd015e148c29480b7128627043538357124e13bc27885230a4e139c73e88e9138a25761f38c10918f0db472f455d8aba183205bc975016e2702292c3810b2a0f4c36b40b78a4602bc29486a706ae249c05b88c70c4613bc278852709ce1b0442b884d14aa285c73e88e90a4a16544dd810904822e8a292c5230a4e1b5c23685de816f188c360885714aa148c05785290d4e0d5c4938331074e13bc27884e704822d843c0835504c638a2057c9c5015e188c4e680b70cb613bc2788ca9048a394c4e48639135226ec05cc48918de1b02057c9cd016e02bc4e286330cb6148c29486a906ae) (q (ReplayFast.packedGroup 6 0x2e345c88eeb155a3b14242499d8752267408d8eac906b18fc41a46bb978e1aea761c489049e1c82756c3a9029226745c68aad023a1212742c141023605d25e3c4ef10952c5659687950e461eb43de816c92eb0d9c4ba44ef8fe613bc58a48358a7a1352031c9ed12f61c0c043806317ce1af2031c97b13da1c0c48788a1113e264c4df81531096215c3d68a1914aa1e0c11b88ef02da258c1fa8b01106a24b43b282f710922a6c5e38062906b25ec4f6890f113e26fc5f388349cab286452a82369beb215c35e4dc994aa28644dc8897131608da5e8c0bd1091018e1038bd102f2018c00a4bc787e2228442487651602081c5e38bd10b4216a400a8ea900c63bbc1ca8c42846f0f8c647823706d63722647c337048e117c14d8462956b0ce448d499d829205d40b980d915291cb64a98eb50e59131e2f289f2892b0f843b54087810e27ba0b3c54901ce159209dc25705620d0c1a880ba81870f8c47640c184fa0ac2043c97b13da1c0c44f8993137e03044f580870d7e212c42b884d0fe6217c50c8a550ece285c24a8127029205040b2816713be15fc4ea8541164216b42d7813b11de0f8c08a80ff17662d6c1c08ab50d620da40118e0d144a2bec3b08247030a118c06181a2827725ec38186bf10ae2864425885f113e26fc0a9819d098e258c364840907aa31bc706813a898f1f144bd84c70dd11f1631289e88dd306744bd87030d7e215c50c884b113e26fc1d4838302a61ba400a899d125a1cdc2008b6e8ee72a4c158473788be1174065833518551ba60ce8823113e264c14680170e6e104437586e913d21794525860b06d20dac5b64737913e26fc22f845d019630ac4f485e51bad131e45083a907c224b44ce884901160d4400a80e5098e383a24ac9ed0e061afc4268a1710ae2954425885f1046227c4c989bf13d60a341c1873713be323c07b8bb312c615fc2588ab513aa15042a88cf71ad62a6c47783e301fe165c5ad83810d621ad41b480231c1a289438e870f0fb61f143b98673092a09cc312860a9537047454d4d6b87522b8c4508279153210e47614c8f93be27b438186bf109a285c42b8a551432212c41188a1113e264c4df83a90afe01d44ea816f0a8207a4637896315c6323c47783e3022a2ee422f8463156a2d6c1c08cf70b2e100419880230d6a24f4119839905761f6c13186230ce6182a647cdcf1be92db6387877304e52c5642f8e548e6f1c0c35f884d142e215c52a8a191096217c41188a1113e26fc4f583a90af62ab44ea84ad135e18ac39b80f71766258c5718b7d087202ec20080bd191e15442a98cf7091635ac47783e301fe165c22f845d16da2c540f68dd706d22bea6b5cd6b1537046c00a473787522ab477f801500d205bc0f48b7d1536100439b88ee9cab1fcc41185610d5e1acc3788e850c19388e034811d1b9e05bc6fac1fb017530be3118c2e9b9f01bc103816e9b2f07ec76c4d6b823a2a6a684cb2119db2f9435f4c47988e3ab41cc4c8f8d5e34242ba4ba18d5a1b943054a9b82920ea470b839d073e3c0c194816f00de388c05d4a3f8bca122454d85fe810f021c4f649759ad62cb2092c489024911565048a171741021e4bd80c1010e01240a489ef137e264c44f890f0e06285442b8a1914aa115450a88570f06286442587ad121e27ac3168703113e26fc0a9819d02da20d44ba8962810f03044f789bf1326227c4878703142a215c50c8a55010e115647783e301fe08dc19b8454810f27bc50a88570f06286442587ad121e27ac31687031142227c4df8153033a05b44b18087106a25d64968849147e15fa41ac70307c20ce442282410ed60cdc209829d103703146154087810e206c496416d8d920d9c1ea8c6f19da20d4615840901961172043c3fd02da15ec3b282f705120e7c0b58975010e005240dc90f13de1f74422896308020fd4647881a9a5316a47044ba39746206a64cc4a111c90b961f082e4991f0fd45d14c07808e3b225e8c00b0316301c05d4087800612b4580881b086e02ec04381b50b8e15d25d1c3a3045e0f2a5bfc3e311b128162d081b8908b0f8419c845c90370e8c1e5832305111e3619688448ed70ce423140c192f603041d4828113da27bc38186bf10ae28643b58739094e2d7c3e5476b93da27bc38186bf10ae2864060876b094e1e343e5c4ab1e191e361d4828102922e447758df50802005422f811d00d2365a3b5c8a107520a041ea83e112c6373c496857f073e2f44424863d0282383c00a474f82b6259239cc3a905020f8c1f08eb511b20e7c5e88e171cce050463888148e1b34a416244a787520a0403a863d05720cc45bf845c818325ec4f680c113a911561238af908be0a6e19f8cc8848f07b40fa871a846f395429440ff86d603fc5ad413b88ba032c61540c193de1c0c35f885714aa243c09d80c111de04541c080eb849227a2060c7030d7e215c50c890f066e212c3f9889f137e18141c18153046e15fc4ef84b101822be422f833f08263324646874f01d62f72060c19d0e061afc42b8a19066e1e3444f8993137e18140a98247185602f419f80c108ba1004204896311420fd442483cb125a0af412082e2846f067438186bf10ae2864487889f132626fc1c181530ab205242bd89af0536206c22f8c6f125a10044b183f1114208dc424429b8c6e1c0c35f88571432) (ReplayFast.packedGroup 6 0x161c2cd4ec9993609345a94ec785ee22847548d1f0602024427a4ec58cce0b3417d4e6b8b2a35ca730c5a11cd535ce5048e609017202c4f64ceb89222dea62ac6b706d20dac6b6870f17a31cc4030480b80c61c0c46689bf1326227c4ea810f0d7e212c42b884d10be286452a872b142e33944b1880b16b6286c1c0879f0d6e252467b8b7b004624f45e88cb908be2be40ae80c719912f4640188a1113e26fc0ce859b0b0a27a458b824f19922f44496480b80c6233438186bf10ae29546728963109a285c3958a191096217c517810f132626fc1f183e111de24b440589e918aa08cc129823f0492243c67583af1292103c7408d5704c635cc0fb856b062e1bbc37986af0d8a34026b9c15d1ae61182675c249121e08cc450884906a219ac3a14c5591de33944b1810f1142227c4c989bf15520df44a486b10d6e212467b8b7b017a124449e88031992166c2c286f09017018c46687030d7e215c52a8ce512c6213450b872b1096217c517810f113e264c07e8797182e302c2ab86af0a86008c40589491d02355c0978c55044233aa405c3e1125a0f8c47788a1113e264c4df8063119a212405e89e9047e28944058cc90de233a42d84e85818e006c6c94d65844215aa2afc47f08f6262c5bd88be8a0314042af416d803e2234073816c80c7018c4f749bb8206359469d457f953e36920fec0591aa505b622e845f10ea032c18489ba80c727b44bd8063129205b43818e8512c60f540fe80750c7e15fc50a4e8593da07f4031894906ca27544bd870313d23a14477811507c62d6a742c97b00c62524207889f137e05b40a9819d1d0a24b4756c3e1049e36943ca8723145e1ef4446845f038a1cda742c3f500ea06d417b8a9b002a096404883010076125c754818f0b4206f20fec06312920d944ea897b0e06103c44f89bf02da054c35f884b145e22347408e8507a60f8c1f083d511de24b44b181b505ee2a6c00a806904b2024401d81fd09313a1635f88571432117422f8b5b0612032c0e28115185539d63188b229c9f0b3417f4dcb8e761c6c6e58528973718945cd4dbf844209d2566c11709222b346ba4daf822e12446ba8a4f0aad35d608b8d5e9a77040c69d4bc78a42147c379457f881e212c42b8a2f14322954740845d1b4a098c1988c2286e30fd41b8436f8cc63aa20b6c153137e264c44f80631292243c4bd89ed13aa09544f587030afe0eb44f48be704921af4561884b10ae03dc08a8117145e28644778d57178e049c4ef8ab102d90956381840f0c5a36bc425885706de1e0c12a4199879606641e74bb989fe2ee2652c103194935ae3f4854e8333077c0cc44478cc621720dac3f50236062c6ae83cf059a0b1c22381b50372024c2d080109a9b198c6544d1f831638e40084cfd81220c0264ec26d0c5a183c521849f1ae931e61368c7898df09b44634c3386120c346a6838a90b739d422f424b8496216a5e3c365081e355c093813902e626740f4833f08c11ce649983650e712ee668f86609213046c4844a2d87c628b22bfc97b121e15fc477889f132626fc4f6870317231afc72a8856964b0cfc0fa8460955b0ce41f2845c940b045450d43918082010c1c8457f92f627b438180631292243c4ea86bf10ae1e0c52a8a19109628bc2078993137e0d94446857f0af6277c09c8be713d209245d28117133a0cfc592829c8aff15fc0b6c15312f6018c4a4889f13da1c0c4ea86bf10ae212c4c989bf135e18dc4268a8b142e295450c87ad081e06740b6884512c624b417b8a9b1212005400b89e90492122405c8ba50bfe040c3568c55186627462828585110924260a18efa8e9b2744252473987c23274422444783b2111a2afc5050c050dc60c78a04819b0334615436f904628bc136862d0e722424737855e84ab208c517840f04da2d7439c89091b5a0dbc1b881d10cea04f43a6875104aa1c3a54cc517012d26761c5838d026e354a42dc4910bfd1e36497848912451dc63a386e70c151ce6517885f1c9d1ba62078409126d1aee5bb848910b510de2448aa684ab1cfc19f8cfc83f70e0471b836906d60462031c06313dd03fe1278380810f0ea4549835f028a2a546ee406380c6021c4bd89ed01fe28544508aad04aa277c4bd870310ae213450c8a1703f623bc39c84a7135e27a46df89d483f722841d481fb028a3b4a12ac28111420ea4034806f073e05040a2801501761e345b740ff886e23bc4f589ed12f6227c4c989bf00c60a341c189d5142a213450b885714aa2864425885f10461c0c1f180ff022a2ee45ad83810b32165c35886b50d6e0da4706855300461c2c38e8001127a1dc43f08779048e19cc1398af908be182c6648625067a095221bc08700c626744ef89eb13da25ec1d489d50a821aec2d78437153227a44bd870300ea07ec0a28a1510ae295445083a90c4a1ba407b8a9b070209e409d8ef48dd325ec381807507523a1450a8857143205e437481e918de258a54cc8a107aa0f844b1892d05ee212454d8ec6886f021c031897b13da27542a08a1510aa1dbc42587f30e0626bc31584a10aca049c0fd804f097612244f441fb91420ea40ba817701ee2a6c0f4820703f6201c54c80bb086e258a35dca1510961fcc38183a90d762c844d7812700ea05d40bb80f7153607a44038d6b12c51aee31584a10d752ab614083a90292))))) (q (q (q (ReplayFast.packedGroup 6 0x234c4cf89e5170a26ec2a78acd022a289438b85950a02120447a87db0ea22c8410585831b0217740e085c880bf234c31a824904e6122403585e90bce1acc35a84fd0f36287c30187230f7a1e743f787950fe622ac4cf85791376154c2a78acd13ca289438b8501090220c43a88b210cc2360419c81cf038a116a014c9f30db2112c4698063115a18142f2805f010e253c1398457036a01d431f85391aa22a0c2438933049e36943ca879b145e287c6ab8601024e196c351832109da19fc24e8a4d005205c20dac6d911a6276c30285e508ae112c0318273136a12b47958489036a15fc4f2824f126619ac263879514360454277cf2f11e9131e5178d57024e15ca25dc3f30dad115e225806304e6276c2be8579136a279479581b484e70f541f083e312d224cc47a825d8cd627220dac4890afe3cec1278115126623d405cc66b1e5d021e36c844b11a6018c4f9805f0c0a22b41d481b5017201d431f853902ea2a0c0148086817306d4469805f07520a3430289db1156267c4da84ad1e5612245c689e51c76128405c8253047e1f3c3f48ef91a761cba0dac8d300be0ea414685e50c0a276c36c844b00c622ac4cf857d0af226d44f28f2b0912128405c87cf0fd2206425d80c91a7638dc2ff805d047e1cba05cc4a10bca1fcc41186df094213bc139406b8bfe288427e405f8db2112c4698063122a017c4a7840f1eaa1df41ea83e308ae06d44b4405f91a61b64225806313b6245412480b90c521794302825d09fa1e543cd872310461c9450f87bd04961fdc2ff865b090e12244da8539171201ac2ac805f15ba234c36c844b00c626d429c865b139622ac47a8b8d093e131c33886e10cea1a9c198829d08b607d4293824680bf1b6422588d300c6276c4da853909fa1c8c3de879b0e4a272c455899f00be23d458a8dd880bf04546478733199e19c4353833100be118a035c6d90896234c03189db0a7227942578541099e013c0358071053a0cc419c89330b5e25a44e483f30dae3ccc2ce8bbb1c9e32122d7c6c912e913f6596838112d203dc08a88f5041627241b88dec817318a42f289cb1156267c2be8579136a279425084890a8204942ff80b91e36206440f85ad0b5e208c3b788510c1212dc064826b0ce613f2386c1fd053a0ce419f870c83fb014c0fe4e5d8cd239727aac749131a307a7a9c649050236840378e669ea318ac31289b09e7f206c14e4eef890e2a12022c0450086183202fc29d03ea017a3bdc77b107d3b262cf8c84898f188c2638608834f0a041d141858d62337a03fc41307c63d2c08481f31d921d84664807f0346069c2cb818499ab2454665893292ab25543648cd48f431e847a24ee38aee12b2712c5b51dfd385e60384ce8e73071467186b1071906d622588d311ea082c2d383f50e7206d417b8ed51e7d302608a83e3143528fe07b85791811142e1fa83f311b10ba622f845d019638920b6c37502d9041627582e8804b041401244818a3e120205cc627147d00fe31880b8803300fc00c45098a12142c36b4c55807e3152174c0ab05d10a5623d8294804b123401249d187c23bba042ce170109120624089d09d8b0e947714e538c52394a066c51b019919262be864882bf0ea40af4bb98a362ee200cc0bf00312216240888499970f846654e679c2e399a16cc62705b12b061f18ac08efb09243be4dfb87e237ea4ddc36b1375388e0018e2298f318a463c413b801a04ea730c3f51cc139261f98ec4991b0114646483580e620d268fc3f11a3d2b461d38ad08647084c724428786460a1a7a7c06f05613d362d385a30b3a236462088e89e97040c1b5837a9e9339546fa477583ea118a14ac5291a3a0dea112c7750e6624f402f8a4b044a0a52516c1f314593d1e641838c9e8b07cc08481569987212c42b8a2f143229546ab845f1436330c6d24ce999d2339c0d04f4383ee2be27a0c6c50d8e1dce3578772903700fc40d4f3f837e024441d4f3d8b3e392a79dca1b149f293c5c24e5983de396279cc36519353cde2d384f09e6b16743ae4e91802200247484f338b463cc633786d69e5b122419c8bf10cbe116c02c81c51856297408a8f2c9e5f169c1fe86d69e5b165c2aa4f158b3a23a2712c1c91855340e50c8d029c1b11ec24085fa9bf7062c6fd81b89a3b008c49e4d0394aa347464d8d0316a537ee2cf85a51a3d330e0e2816c8f9713442bb84ae804b02041288051004a330a3bbc63f15261b9413e82b28dcb18fc5498dfb0175057e14088ad073e38940af8ed282eb15f403a8a6f02ea05242574087810e2a2236fcf1b0dbe1822324c5790f9509ce2f284a10a820e0c411885f14963c543248e0d06d21d443bb827289df1ab441186e509dd3cae4fb8f298c4e27ca78ac54107061fcc2778a4b17ba16bc78a4f278afa01d45374f25891e153a791c0cf018e12f2372c6e50c113c862578a6f8c7e29ba78fc57918913c7623e84810c113c6e2a089c08fdb189c3f64e4380ea18fc7214f198bca18a465f4029805200dc6a84f078db2112c77d4e5983ee1cea020c0411cb1052e0a585709e0718ec3464cff80b618dc14e4c5398a6145461c83270e291dce67f8ba8810b38943b940198032021277fc5a11c953bee405897a8fcf1cd43f34ef3847e284a3a1c84906b21d0a777c33904822afc22d4eeb8a8615140c14ed999ee) (ReplayFast.packedGroup 6 0x1042588029044a27b429c857713ca150413b857f021e09cc5a987950f3a1e6c39187ad0fe61d6c3f7878b0f7a305c5bd8cf70b2a124425d88f51e82327c499864903d2116468685ab0ac604b403e896906ce16bc1df8587110901f64e4865b1bda0b9c03e8e608c932e740ab845b0262192225dc54100522d4c3ce87ef16f6124460b8595021e33dc39187bd0eb6272c4558041096207cc6ca8f450b2e116c0968131110a16bc4b48649126619ac25d4649818e274419a8a4684ef276c020822513da15dc4f285410a7200a40a9844b0802113c22984510dc615fc0878b53173a35a43ca879d0f36013c09387f30fde1c946bc8b7b093e121c26886230c7e24541d98b8a844b089436c844b04e6202a112c9db13e6272c4cf804100521b64225880b021e14e42bb89e50a8209dc2bf822516a623d43ca879d0e46169c42f87ef0f7a3d0422f86f103d216ac686457f93e62c34127891502be24ca13bc9cb008212c401484010812104c2088969060e24cc13b88f5092f0fd44e48e5b1bd90c1e33583f318823ccc36b8c1b190909de0f9810f049e332c5a98ac11b2a1e7419e87ef19d6291a121c4a91a8a18e476684cd09aa20ec24b802c836b09241c0417d92620bdc68f881680b72c040a840578a7220d455e4041808206d44da80290db2112c4ed8efb021e09cc4f9848900ae25a420486c906ce33943ca879d0f5a1fbc1df855702f6165436b89891bd9015e36c844b1df6276c1398029136a01044f98489163e1d5c6c681b5139622ac4cf805711ea3d1402d8127126619ac36b8277095a15cc2e5857480af27247128dec80830f4c01489b5139622ac22589db021e0104121896908121b241b38ce50f2a1e743cd87230f5a1fbc50f87bd077e0ef42bf893307fa23d40f9817d176a116c02b8307140d15fe4b489db136a272c4cf82df05860ffc0ce89f3021e093c2448d6d0aae1acc2a186010cbe33d2121c04113b60f4c4da89cb1156267c01483f307ea24cc47a89f300b707cc087824f091236541c08b1f00a2015c3ce879b0eae218c3f78a1f1ada155c62a8b870d5e1acc2a185990c4e180432e8d8906ee0cd46998ce90de9010601489db021e26d41e981b50ab2272c455899f00b636342bf896908121b241b38ce5176a1e543ce879b03e607bc0fb8a2f0f5a1d6c39288f5077a0efc0ac83fd01d224cc16182bf0582396402082430ebe1d147758a4a8aff0fcc1fa893311ea09046ca41b593da27cc01489e5136a06d44b489db0aab15047458ce4836b27cc2aa89e513b600a44da85411ada09cc3f88a5516a608cc127893306a619ac1f98f331c9206d22aac91513e626d40148d8d13b5149e32a83ce8a2732e45d788ee89fb092459644ef8cd22172263c57510ca164a25cc7290fc614b224ac1f3020e201a240c1071321115e0f9810707c6216a19fc66d0d5508960f98107157e117a0afc63f1505021e526817081030cfc3ba406b8072120a02fc411082628643c18e551e7e118a02cc57d075201d45be8b0f1e41014e20084a10fe6208c5ee8f1b024e1bac6c5839880531b6422588d300c622b401489f700a6245431d80590afa14e402f86a30d5237b4549859d04062b6a02cc6d90896234c03189db04e600a44fb8053122a18ec4f988ad136a01644a7806b049e24cc3358a831b4614fc29a867b0d0602ec6428a4d0b3a16e436b85dd07fa15e447a89e5022a3cea035c8d30db2112c03189db0052014c48a8059129e103c13989f70c7622b427e8795145e217c43a8263010201ac35685130c3219c4341805f0dea293429a85ab190a16742ee406b8102234c36c844b00c6276c13984fd0f2a28bc0148053122a01644a78d57024e103c43a826313ee18ec03589e50a2618642b8805f0b6a3a72035c8d30db2112c03189db0052014c48a8059129e27cc4da848904e6150479d806b1dcd02064ed88d30db2112c031802900a6245402c894f081e09cc27e8795145e21d413189f70c7615e4255861c80d7234c36c844b00c6276c13984fd0f36287c4f986010b5e37fa02cc9f70c7622b40af8649050236847688069029205042558ecd1075014e01489f713e6276c36c844b11a6018c45689cb1156267c124827309fa1e543cd87230e4a1e2c3de8053136a15f429c863900b2017c351865b1bda19ac2ce893315b6176c17381e9041629342da845b092a23d418289e50dba1fe404085411992103c112405f915a19ec3418a4d1d36178a02cc33106721aac335893280a7234c36c844b00c6276c4f9824904e613f439187bd0f36287c392879d0fde1e543d68a2f005227dc4e588ab133e18d42448b130c0601ac32d86b50d66179c2f48053129e103c43a8d5704d23cb4499827712d20efc1de80e903961c32029c9f311a61b64225806313b618d41248273091201ac2f485e70d661ad427e879b143e180c32d8b130e461ef4392879d0fde1dbc3ca885f0fe61eb401489f7115a272c455899f0706017c043814900b224cc13b896908120efc5c6849f09de179c3598489049218d43018115030205fc2aa8bb90a0212e4029888484ef19941f98f33036b3a6436b4059891218d419c8bf1052e013c02c81b508b607a40b880f70aaa16542f185dd0a7e16ac2de80bb0dea0c1433b877b04ed06d620887ba810f17a42f386b30d6a122430189cb1156)) (q (ReplayFast.packedGroup 6 0x21bc46288b902be22cc2d38c9f1d5a22da0afc0290e061afc13b8856810f00a40298f070e06116404388a3132e270c0af891107521afc4258857109a1fcc42f8a19142e05d4478820b0b4e327c49783e10e6e117c0e481c519c62c847a08a3f13c105d601487031e0e021c029815f0d7e215c52a8a191096217c4e18997114604541f185af06f6117422f86b103ea07b4377830d048e0934503415f80521c0c35f88571432057c47885a7193e2114497415f9386265c45180290e063952043c4590052014c78387030d7e212c42b884d10be286452a8a171516021c13981f902ea0f84339853915ba235c0af88d882eb05d4277867282eb00a4381845d08be032c7a58bc7049e0cd41c0837901ee045c3588369162e338c1748bab111e0ea4253817483f300a43818631091234ec0fc83d30cea196c36b85950aae153c1ba854c8ceb12243188439807e0dd46de41f9887202e4470887303f1125e2858f331c921b5c4e48f148873371c127887b123e07e2139c0290e0604541f185af06f6117422f8f4b04e6094c12786b103ea07b427786ef061a3b6a043c0290e06112c27e8249108a16bc336849707a619cc2be8add1d6a23643b2866b1e661b5c2ce8f4d11d210e41668c0703320f3c0058141035e021a339c8e50172248a24bc0290e06211431984ef092e2562336c2490c66122401f8589044a196c2a683d30cab36142a745af822a3c022bfc0290e06117419c84ef8a7215f4014870308ba117c19881e915b617842ce85ab0de619c46a686a683f3117422f8dc7019608fc129824f0e161da43c781f901420d0222cc02900a63c1c381886f118a233c35f884b10ae217c50c8a5504ee22cc2d38c9f116e0f8412783778e6e117c1bc86b119c509de7838c8b04ed08de1a0879303f107ee01487030c663d2202cc00b00062102029cf0708021024029895f00b23a2447583f51cb639a427789c880b300a40298401081e251446489d70822104c783870303f608dc02c86bd1216372442b41fb87c600a44c588971372232438181a513561af40fd885710aa242c50c8a550ede0ea45be8dcb161e274c0fa89d908c612847914053881e100478386d900a6395c374805f11b6169c1fa89c91cd219a472d8cb680bf00a4381811507c609cc49f805f0525090e2548a6e80bf14e41f1893b10fe2504014870314aa39541c088fb049e18fc541891880a700a42048f070e06090c029896502b623742d38c9f15ba246c56c8959049e18c42448b970d7a1ad475140539e0e100412180290e06017c451899713860a6c4788053136201645c889108537169c1fa8e5b139239a4653405380521c0c35f885714aa212c4e189971146100408a83e31caa0dec48886b507522df458789e100a627c202fcf070802090c01483770b5e016422c8add11ae18cc2bf80290e061af44258857109a217c52a8a8b07020de46e381170d6211ec6958cdf0cb6272446b887300be24f414d45af80521004381811507c6016422c8c37070111661248e7b07e619ac6208f331e6a1b5a1bbc4011e0e0ddc22c857f87c20f4c2bf445980521c0c0d286bd109a2a2c42b8a551e0e1164127850b0aff3d3425d445986f2371c22c8d2a8977142c73486d70cd632a472d88d8892f09245aa82250bfa1166244865b139223921bbc3e300521c0c20081a50d7a215c52a8411082604541398381134e261444788910492372c48280bd159d090e014840908023c1c38188cf1176090c4598c8b04ee0a4e42b86be84ef00a438183e304e6230c29c88c5117e21bc52a8e55070222d4127863f150622da139c63109121af44268a171635090e1fa89c91cb619a476e85a71cd1017e014870300bd08de02c8e7280bf017c6fa41fb80521c0c35e884d1516215c52a8a19049208dc5aa81fb06f108961248b550bfd069631286330c6226cc6e9890480fb20bc425405787160e34138826f0ad501060bd81a48053276c020802900ae253c2078f070a7201f447a85a7193e24cc2bf8273139a36944f287230aee1ef42f185db03d216d422d8ded044901f6020894f1e0e14e4207802913e6054c225819d03e604241d7857f06ca09cc6d2837700fa1e541988a2f10460e2c1318243126619ac35586a70c7e18e4338891518f227da121c53902a6112c4e88225122a37b45e6859d157901f62bb87a10266279202bc9db1396267c02080290db2112c03e80571016043c13985390afe2d4c3ca879d0e46217c3f787bd048623d42d38c9f0bc6176c49981e90b56274422d8915066218fc35486711e821bd2121c02913b6112c36c880b04e6010429c857f16a61c8c3de879b143e1e54411810f00ae01f44f981f308b612ec4f2824313ee36542f28331009e09dc499866b0d561a9c311863f0ce2182c149891484ef274411289150cb618fc5ea422586620ce4355863f1229015e4ed804100521b64225880b0a7215fc02b827316a5015e014804113b601f4200840912d2112c36c880b021e14e42bf849711ea015c371879d0fde1d6c3ca87f30afe276c0878153089636547a2804f024e08944f28a851af2121c24f84ce844b090c1ce83a307660aac13e82a51c41015e183853902a6112c0ce81f315823354198863f0d5637b4331859d0bb6015c2f18abd0b6a16442dc84af02c602b45db407d93b627cc4e588ab133e) (ReplayFast.packedGroup 6 0x7d62d58c76826b23dc47788f3167223b203fcd1d16a5010609a80290e061afc42b8a551e0e01fc020818599ca017e46e80b916a6132448d404180820a3401487030d7e215c50c8cd700bd05d61b982c1163101fe020813500521c0c35f884d142e215c3958a191096217c783815303ea01fc0c28bc708ba117c06581ef02ea0cd4087855f19a609320c2c07f03ea010409a80290e061afc4268a1710ae29544258f07080205d45a9824f053623c20bac50b10f605d203fc3b500820a3402fc05f00521c0c35f884d142e042467888570e5607cc67c81351432117c3b38a551096217c64d818500fd07d6020828d00521c0c78382df07e607d402fc13500521c0c35f884d142e215c3958a55143207cc084845f08c633e40ae8411018e0d0402f8790849b3d043ff86f0808304d401487030d7e215c52a8a191e0e0104126827319ca02e446e4273826a00a438186bf109a285c42b872b143207cc0848cd708be33e4678895b1a0623f2126c0290e06054c126827311ae23f42d38409168603c2139c0290e0609cc20487dd08be3cdc46c427391ba246c2d384f10ed50936014870303e6335c2318ab511f9091e5fa8b52808300a438186bf10ae295409a80411cf62d4a020c13500521c0c35f885714aa3c1c16f8041066e043c0da80b911e101061f9813500521c0c35f88570ece28640f9810908be100433586d70b2a01041e6423780e603920fdc1bd0372022c564413587c63c1c22581351d6a07e605c8ad8826b04d41e980290e061afc4268a1710ae1cac4258f07021e0f84669833702eb054c2af810f03ea24bc46c89250b4e27247a08e691952396c0c7840102e907d633583530dae125c2ca82330f2d05d62c181530abe043c42f86f11bd62dec60b8cf71a0212442cd85e71b1e200a09ac3d300521c0c35f885714aa3c1c22581351d6a2b642d382df021e05d436b4135851a0f4c01487030d7e213442b8a551e0e043c1f0813502eb196c7238633128504d64e486d7112a39aa043c2f7102d017e08a82951635014e783844b00be232404388eb0416169c02983e11d6e0f4c09a892880a7017c04388eb1e0e169c029815f993e24a2029c02900be232404388eb13ae225c4dc80531e0e1c0c1278add135618c435e884b10ae217c50c8a5506ed04d617b8f09037e37ec788408780be23240298f07010e0f8c485802913ae262c44b89b90e0604d449481750d7a057c661894482eb188c3188a830a7226aa0afc90b075226e444b819d00521c0c35e884b10ae208c42f8a1914aa117422f81e903ea07b46268a0706120c3437786f30d621b245d0837b02b6276407b8f52826b275c014898b112e26e4381824f0526286452a845d08be14a419a8246810f017c4eb898b112e26e40fd405f80a63c1c0148703010e017c4a5813511e2169c64f892f07c209da09ac05f010e252c0298f07026a057c1f1817482bf270c4cb88a3119e0f8c01487031caa219c6618a050d7a1c8c75387bd0afd04d602f8087129600a438183e50499017e0438f070db2112c02f83d307c20f5409a85a7193e39a436b891b1952063c7258e411cb504d602f8f0704e6021c029815f026a0f8419b83d507a600a426088d911ba215c426866b06a63ccc50c8a55142e2a2c24b81f904b219cc24e8e4280bf09cc02f8053010e04d40af80291e0e1c0c17482370d7a13043188add0ce508de01487031096215c517885f14320e445e3845d08be032c11b87390d622f14615433791f202e446b42e984e6017c02980290e0609de35f80290e06212c517885f07222f1c01487031096215c517885f1432117c39c873684e70f8c02f80290e0609361b2811516b5092e2ce8ba682eb045450d87950e4628bc42f87bd02e908de06586ef19c60c3411b417580521c0c5e3839108ba117c0fa81ed1866281a02fc053010e04d40af80291e0e1c0c02f88db0d7e215c4268a1914aa285c5458add03f224fa09ac15f00523c1c38186330d7a212c42b884d145e217c50c8a550f062a2c5e3813502ea0e4413982e9049a1bbc35886ad0d8a1b1c1c5824b04ca09245d285ff0206284a126c0291e0e1c0c31986bd1096057c09a8a2f10be215c50c878302ea09cc1748823178e0e44126884d151609dc35886ad0d8a1b1c1c582690fb2123c12485fe85d323844aa825d123d09de01487030c661af4425882310be2f1c783815f026a05d45178391049a213454588570f0629541b282491d022e946ba8d3704ca040c2a68001149620f42f3867684e700a43818bc70c66091419c829708c20a741348739103505d601487030c661af44268a8b142e236c56e866d127d04d678380290e0618cc35e884b10be2f1c4268a8b10ae28644118a2f155a2c9402f8391049a04d437786f30d621ab436286c7071a0e2c12581d104d21cfc053880d106616c44ce84db0cc2383209ac0290e0618cc35e884b10be04d437883e302e904d601487030c661af44258a2f0722215c50c8b2510be2f1c4268a8b0d621ab4362838d0716092c13482650cee20fc41e871f03da04d42308001051e11ec2ff417580521c0c31986bd109628bc1c8885714322c9442f8bc7109a2a2c19b845f03da1cfc053873b101a20f433b84e109c6179c2d8824b02e909562fd85050a9d0936014825508fa2b5a0bacc831339057e0148f070e06))) (q (q (ReplayFast.packedGroup 6 0x10400b89a3139e22bc120808305ca2d4c6ca83110f3a01543ad8358848727ec20683a30a7228044fa42278082005c33486631d82196c4fa8c5d136e04fe3188a81018718c43608a0d155501fe00b804113ce25444fd89f513de010400b840312d6100403f83d307c60f8457583cb11ee24d416689c9031e19bc704407f86ca043c00b80411e722d6c6088a0908a6245c4268bb50d82013c3188625136e27e42bb824280b719ac4964017821e10040a980170ab21504253805b03e61134229813f01862d6c35f836710ae21343cf8a55142e157c58d8cf700fe200c2cd85851a12049c113805f12c5089e22581530499030e09f805b089a07dc0f9810f002e15041c884a70802112c4e5899f11ea27b437e86fb0b5616fc0618969080a33941b38e590e3e1e543ce8bbd0faa1eb43f987ef164233dc689859b1496161c1e182271a962b344f940c38ab2054c1fa8d5d02a2030a09fc05b08a611340878017027e2d6c1b282c6827f016c2268017129e0d9479c80bf8f2a28bc3f98c8880b7043c00b8401089602fc1e9844f07c60f841ea805b0d7e213450b8c0b0b2a12ec56c8c9f1d69016e2ac844b02a623d449989691aba0bdc41d89f305c6016c09f42e3821e054c4a783af06ca04cc0ab87550eae28bc5048a17071e2aa45d28b8504c608cc48a89b500da29ca05fc01708020ddc05f82c7054b043c2a086fd0b5635a409385590896054c55b824d054a16dc4b189eb19ca27a4504862514f10a960a9844b0ab2043c2a086fd0b5635a4093824d156e1bec33e82a512c627ac7548ce50cd21e5420687f30a623c6c4d742a5956e31441ce83a303160a6c1d98279054a26843348ca9194e00240088355049e205c1b38625172d093637d86fd1d5e31441718591049a0f32171cae507663abc152818b0df619f437e82e3081a0c1c2e28ea903c21424126c3d107e60932183c9a105350b8e335824d0da2240a163c2c712910b2e6958b96858f100455b894d1102250408785410722129c02086fb053619c405e894b0c4a1794360884b10ae208c52a860b19ca3c4a155c377021e129c16582958a3a147c14a40bf802e0ddc08785410722129c200844b129e0b1c22886fd0df616ac6b48127025a030c4b4840519ca0d9c3ca879d0f362ed46b087f30fde1e2c50f8d7919ee02fa0c5c39d07460aac1d940bf86ce267c4e58401156e27dc4f985e514961b2c36683b914222974272823f017e20cc29182e30c0e19842fe40c3915a15640a98ae51d5e0ecc155827d054a030c1f9824d07a216440f080bb03161712163c99f002e0ddc08785410722129c02082c70eae1d645048a170f7a326c6728a8508c601fc18587b308450b1e4cf89cb021e005c2a08391094e055c0ae82c712d210146728367158e1e543ce8d61177a031c3d687ef1a961c7c67b8d13149617bc11381a10b0e0f0a163c017021e055c0938377129e1564200844b02a62b9475783b305560a9409f83f3115a1bf437d824d07a227b42c8829b031737b44d0413f9d5e030e1e689030dfa1bec2c881e1049a0c1c2e24017821e10040a9801703e6113422980c315e6279447684e316b6251c1b3896118c61bec1fa83cb079a195c6fc8eab07463ccc6ad40c38802010400b8453089a07dc0f7810f13da264c44f89bf0d7e2d6c4258857109a1ad435b836506ce0da41b5882314aa1cac50b8b7b0f6a2d4c0118319062a1c5c38e87510f9a04fc0ac8459156e27aa00bc10f0802112c0a9818b13ca13a41e9844f07c20f5406186bf1256258442b82f71aba1cac4138157024e005c4a38c430946396c77840178802357417b882713c2005c001898f137a0b1a274c18b13ca043c200844b02a6138c4a389df0df6318c33e86811d56278c334853513c21034312812716ca1b02271cf39141221343608ab713c618944f044a389460e747578ba3054a249a163c38906ca102c2008aeb0796061c15e82c7017602f42b5823f0bd20df43a0879a89b71bec64f867d1d65062e2008af313da062c2008af313da2284087844b02a61bf437d8ab71d1e170433e89eb1d5219a429b846102ae049c20644618eb621543e286c0881b0e741d183b305560a9435542cb821e010435f8b5b1bc2138c231418b88022bcc087894909b6102c20684e1025611841e9844f07c60f8435f88ef125a215c52a8aa911420f2c1e682cd058e0b2c0c7818703163aa405d84e9017a005c5814461881a102c2008af311421bf437d8ab70b8619c434289eb017602f42304105879a061c1e582c7017619ac62d8537020a2daa277c3b30739138e42b836706161cac24b8ddf1759138608784e1089e113468c44e186ca043c5ad8f3908a639c226dcaaf129113262a18550896b170477f4359892e1ed219fc53706b20cfa172c24105ca1e245a942e98a3e0ba2253c5591e2e32d466944a3834e0ecc572439183a60e4224bc1c71cf111ee5c28d6f1e35118644f89bf0e3e1f3479c879d0eb61e544118365021e2ed40ab83890256116435985ed1ac22bea22cc6110c1612d42514391838e073c6b44273937a09ca1bbc10f1e720dce0998e70866f1e543f98c76861b280c2d2871285d314746bc89bc85371bf437d85bf1d19023604681b6846f2a4c11b429599da35e2149c59114c509de501800315e6209a139c98f11362972126c6571ab5) (ReplayFast.packedGroup 6 0x66046807f0a820b1c08783590032054c02f81ef0886110421d824d017a061467283670aaa1e543ce8a09159a1fcc3f7884d05d2157c54286c10be618cc2fb89751a260ee439a80611b2906161ac807f011a017c0f78443088210ec126810f0032054c0ad896711ba1a042d3820f0df206144d285b70f3a28242c087ef109a3a843348390849b113c5eb800b0006003402588a90aaa2f243fe41ef80be0b1c046810f00fe129c1ac8019002e112c0a98c510dfa0a6c55b82a50b5602f44cd89c703e607bc47980b91262093c5a987950f3a1eb43f987ef07a22c844b381270499017e163808d00fe15041ac86250bca1b04425885708b2295421d8ce502b6017a046c9e906b20b1c206808d114a27c421d8beb0d02259429f86f919ca16dc50482e7109a1144351440d80fe043c1ac82c70032181425788a5089e14fc046843b12ca33943ce8a090fde213454286c116ee121c311862d136213440398910811b0d64452844f0a7e02ac03f82c70032112c0a98c630df60a94173867d03d207cc2068ed711e237e465d85a3011901fe163801913be22741ac844f13c210f436086250c6218cc4f189ad121a1a0403f443d803227844ef889d06b2113c05e898f021e112c0a98857109a29543958a1719362d4c67281b504a6258462a843b197a09321b5ce950fe636421acc2c70032005c1ac89cd1102252c1b586c10c4618943188633055624fc47d8db117b63ac21b5c36b002e0d644e688811296112c0a983af021e215c4268a55142e326c5a981b5170a0c64513823311f610f421f86e486d70b1c00c836b002e0d644e688811296112c0a983af021e1bf437d8ab7053616ac338894d08f618942f2893f0d82212c42b882314aa182c0da8263179a23ea1acc019058e005c4a38f390f2a28241ac8a2f109a21d436082630c4a18c44f18bc913590dae00b836a88c3127c51942c793da00644f28017058e27cc2308681156e1be421d85b712d237b42aa8ea11369118600c89e50a82267c4e58017058e27cc0878041095e27dc2f28461122a2c3431481b502521e543ce8723091e1fbc3de8459087625a44ba86cb0d9a0ee43ef8b8f10d21c1222cc6fd0df616ac338845888c322b4227853f021e118421d896919ca15543ce89b50fde01cc31f8a33150911861af8c630dfa37b42d5845308f626d222cc7f31046158c39e860a86b327844e6894a861b22b469686f90dfa1a141868af48033005c22c801913d20d643408ab708c2252421d896319ca282442686c10c4618c459d89ae88c33ce46088795121e28bc31d8cd910e90d6622c801913d222844c9810f13d611841ac86251d1e1b0405e8857109a1e7c52a8a170b2a06d464d8b5304a6093c62a892d193e144a1acc9eb1292189451b8f3880ab02ec57a8e00803311642ac8017008216ec59c8a390dfa0fdc338868503c6049c02480bb017a043c4c88055003210ec1ac896719ca1e743ad8f4502ae04d40f4846286b3043c31286c11096215c426882314aa1cac50b8f1d036a326c5a9815904a6315200cc017021e264434280bb129a006431283590d822d8c7a240558b762ce41fb81270dfa34b44a5843b00aa25947a28a5119c9118e2d3871288b327b42dd8b3907ee2bcc0f1804914721a1405d81271a5a0c3474d88f513e62cd44da84891ab1015651c86850b7623c44528a031d1e0154389859f1dad0c364568a03061a3b24389445594b21b021b5c36b12910aae15589e288a714f45b844518c461b02227cbeb05350fde1fb8574889b15d426184ac8847124432443f79dc615c21e8c36707720ef41df82bf0e7e1d8c4028eeb1db22ef21dcc6cb0d9a1dca1c8c6630cb637b417380130012004436080c3090a18943fe8e95102d0dae4e689de86b3236c47a8f391416130218cc36506ce24da163c2c713c90c462d58d46860f170426342e78cc6329a172c1d908890b8e03984d0858f27344a742ab939a2532121c43b0735089e6cd8c0080ff18fc50740558b4a344200cca030e26167c186867d1bc9005e02081530802005c458807f0ab2150400c83d3089e089c4fd89f512a21afc1f183e107aa213447b893512d6285c1638e5b154231044248c1716f635b47048595090e26dc29985188033010400b89f5044e25441218041002e089c4a889f513f601fc200865b003207cc15584510cd6198c334893500aa382200cc041002e1b4432d89fb044e27bc4a8810f00fe15042ac839113ea273c200815311ee0b1c4b5840519ca0d9c3ce879b14122d6c3ad87ef0f1621342298451175a2dec67b86c1003217dc05c82e712690b1e72d83cd07960fdc6fc8e09074619bc6ad4227802e01044fd807f02661382082c36717790156127858316a601543ce879b122e1d6c50f8f4517a60b1a03fc0170082279c458840100fe089c1e983e307c20f5447b893512d6310c72d8d5d18b23824082880e844f005c020810f13f627d44f782430d9e089a121c0170082043c4fd844b0802054c4f782e30dae1654743879f08aa07cc360875719c2090a171c0170082043c4fd844b08020b8c47b81f305ca2d4c672824f12d60fcc49a42e593f6054c3ce8a090eb621340ab86c1024e090a171c10f0082005c20089c907fa25ac49a8ce506ce093c3ce8b5b172e1d6c22986330c4a055c48b82c793f2049c0d34055821e)) (q (ReplayFast.packedGroup 6 0x93c5548b53129a0f4c1d286d71226196c3198c68833f285c2a587470d8a3d04508819f01d9109e4f588d1002e25fc4fb810f138e266c45385950b461674752864313e21b3c177884d0d82188c319852914390bbe50b8d730aae132465282531de500e64fb88d11412213436086230f3a1d6c3ca87f313d6005c4bf806d13e218cc618891313660e941ae8539129a1aac33186691d4a167417781e9175a013c01c87cb1aa10bbe4f585391a7e177c0fa89e280db23444fb89d9021e01b448989f11afe0aae31986c110ae213452a8d7318d22d4c2ca8cae80db2764468801712fe01b41e989eb11520d7428884790a6e28ec47984270b0d01b64f888d1002e25fc4fb89eb115207bc4d9835d0a7218fc35586731506299433486630f3a3a943ad859d00da0bbc23b8d3f08020aaa177c1e914762eb40278b0880db18fc1ae89eb11520bbc2d6868d17f602d45478b6f0eee01b412f45c586ca0d9c2e2894c8ce7234400b897f13d622a479c8d07129a259c2128e2d147611da08ec075029204745488ee08cdb0ecc1d88653884a0f2a299c06f1d950596770816515210fb603287ae823b15ec5f4408782360474043420d87da19241068dbb153a14ca324c4730c9211e20c3ca9d0176061c574464986c22a72308c3ab09c1181e56a8ee48bef0fec6d945ef8c6234ac1b945c58b36259a2e1c3670b83093c1b945ad8a7a02b431f86a90ca6114a2d2cb411d95166e1f78e068b0f0f744b3455f88760fd457486fd1cb6157c0a48b7d174515fe319863112263c9c4d945678d9229822afc1e10b8904be09781eb02ad15562158af28a6f084423c4533869a11c2294c35d1225144e23c8473085e2a32288c47108e60d3451d44f5875209e47a78eca89e30ea40a08dcf1d950b163c282c482fb063c0be4413991a159a208c70303e6041c50a8a2d16b62be442b841308220da452a872b07023a140ae44e9881e330a272c5630ac204b43a644978c7236da15bc0750c7a0ada18ac6311301018e2b68b490b82018a148c5911565029e01985110939006e099810f06ca1fa43f88a2f0fe629543958de9071e2f741be815902ae125c18a8d9f0036031452380a709421de414844e386ce1b245254143828615ca270c47908e2084c54e40799be601e226dc98d143507ee0c781fa890304cc24044c787c203fa148c2911b7d130e00f83751b2512ee1e9837907020d9c083895307ea237a25ac6c91a41129e37d83250cb10a6642b87831096208c1368ad70532127c74f44a58c6628dc5d244a38c661b02145c6e71495015657a80550dfa07841e640398d521aac705800700720ad4195828a88ff10644c8447d8f2a1fcc6bc4463998a2e1222cca9f06fd0a3e147838e838f071c40d443f884e38fa0e6c41d077e0734378443d86ce093c1ed837888470e6c5e68bea881b0f1c19282d48627106c1de83130ddd0f4631d8e7e877315041dc85ad0fb628443e48137094a15921dcc5411642158409b874c872316dc2ce871286e718c45cb413b84f204ea1b5c97d123a091447f43598806348a19fc817061b1894409415183ae0542177c35d18f6086422742c784560e6a152c1d111190a6e10a8ee100c50976124829c849b115442842278a42399433c41f988fa11fc2b241f79ce2286a0dac2811cf9062e1278da4830b005c4ed4041849e0bba00cc3731435005e020801700320f8449a83e311ee04d605c89ee80cb094c6e140178032112c00b80651d6903ce1138bd080cb00641ea8017003207e44b14017802e00641e9843b18a2112c0a981b5037a1d9421d83cd0dfa16440f0829301762654079818b067d005e0208065002e06d40c281f303ee130446d884b10ae28bc52a824d1bd221d41388134830b061400c81b507c623ba126c8e111ce236c478888d06ca043c43a8aa91aea35920c2c019036a005c1f188db030a043c52f41bd87c22dfa0dac019036a09743358c9f0b52168475482cd0cfa19620dac1b507c224b20dac9c9036a0f846a64185824e04cc4768b39030906d62db8f3c830b16ec1fb408d8b4a167c27c407f837a034c0dc4065803201941f188f480cb019400c83d30896054c1ea83b312d201fc4f2808d129e2b9421d8e8280ff019448a89f31b1a26d445689ed0b7615dc37c8af30b4e0cb4612406580320f4c1f183e107aa23d4499896900ca279403f808d80320f544b483e311ea005c1b28d470b560c344f64065896a01942d48f3080ff253c21d84da80cb0bdc4568c851a3e13d412c8cfc80bf019412c803a8033010400c805f13ea043c046807f122d02363198a37036901fe020801900be27bc4fa81ef136e14e400b808d11ee07cc08789cf030a18fc5418935049e2d4c3ce872314121d6c3f787bd109a1b0431289f90f3201fa0f7c63109121b0458f884c830b0064020810f00be005c225815312a20ebc79c83650f2a1c8c5048bb5145e1ef4426804f10ea116c3608263066231d2046c9ef13ea22c42d380b9126a093c5a9879514121fcc42686c10c4618cc3128631122e27e44db8bcf0a72280c2ef8d410b5627346bc8951093e2cfa03fc9e708462a1202fc019008227ea00cc07f06b2023400c805f13d61a0455b86f9087616ac4b18ce50aaa1e541b589ae80bf0064163808d00fe15041ac86250bca1b04425885708b2295421d8ce512c5) (q (ReplayFast.packedGroup 6 0x84433c83d30b0e0034321808d01da203c215847302d617742f185b70a6a13e2076c0870c8602340058003019e048407b88890422067433c83d30d7e21345458a171096217c44588931e8203b43228adb112219d445240ed8dde1bb420085ab18da11ca067c3910d7e215c52a80cf021e2aa404386790b0e0ed44258889042206741e983910152000c2d386d7037206fc28b817b012e03b429440cf810e2224108867907a602a40018871019e169c5ba8d42819f06740438ae711120844023804910e205bc1d58bed10f2152c44e88910cf20f4c4cc83910d7e21543b788570f0629544258a2f06ca222c4498401111a21d409b813903fa22946ba848904ba354c06784be8cf322241c886bf10ae29541b28087008e0034001804900162d6c07b8673102a084433c88468ce702cc05880a9022a29aa2c3c3910d7e215c52a800d0006002c4ab88470ce622242c3881507ba2812339c00d0006002c4ab83910d7e215c52a8a19109628bc4458893007a3ae42018b2d176605b444681c508bd161e2c38087042219cc006800b0006211c1c886bf10ae295402380490cf33ce4438816f075621e460888a48ce70034001800b12ae0f6c2e2c0b91001161e00680030016255c1c886bf10ae295404380f702422ecc50d888907b620046c3857f90f21294452454b808e01242bc8a86812706fc0dc8093031e13e2294c88b007a0b7c1f483ed1149144602580470c7e0d7415a410b8216357a1c8c3910a520d9c2888881009601241cf800d0016000c42383a5074e21e402c88ad021e1afc42b8a5506fa092445245299102012c024839f115a0034001800b105a14441c88881108e005c43883a910f21afc42b8a5509fa2292288c00d0016000c42388810a2214a4416801710e2203c1c883b501520d9c75c8ecb115a229460788788a530034001800b101e10c462845119102012c02488ad0e0622242888871074e0e7a288c881115a1c0c4448391009601242888879074a0e7a288c00d0016000c423810f06ce22943198249082320e436042dd85ba0bea1c8c881016602c4054839117ad0fde00b8a6a872301240258eaf116200340058003074610944168305801a000c00581cb908e04fe00b805281d30f8c2084087801a1f0201cc08712fe03a44988c95010e25fc01c89eb01d224c46c3891313ee27c44ec83f90b4e23cc08a8357160a0e9c252894c81d303a44ec811511e603dc4f58039010e25fc10b81cb0af20fec2d38b75027d072e4f8824f01d2276408a88f301ee27ac01c808712fe085c1fd85a716ea1b5c0dc81bf0cb627dc0e5857d007e26ca0e5c9eb0072021c4bf82171152178c2ee80d70b22078405d8ea50b9210cc34440e981d227da0bec401132103a607489e313b227c4127808712fe00e44f5817d18fe26cc5c283f70fe20eac1c8835d14aa17141bf417d93d627c401c80e9095e15fc4f189d90b2a28aa074c03913d615e44f8824f010e25fc10b80e902fa17742f085a70a7223cc25683e71e3e15fc288417d93d600e4043897f042e22a42de8b3308ee11d41d383ab07a62534608891281d327c429486d9007227ac2bc855905be021c4bf8217115205f42d585bd166603a4056853f0bc638842d185a7039619041d587ea8397261c013809a81d310044f8824f010e25fc01c815311522fec54e80bb129a0c644b3830515520f6c364879513221eb442f83bf077a1bd407481cb058619dc3a9813c82fb093c4f58039010e25fc10b88a90bba05f42f085a717f614e4479894d095a0f9c2bf8dd48a5300e44f58579010e25fc45489f90b762bcc0be8ad48a2337544a643f78962244c5f7824118be28ac42b859514aa0fdc1c0444f946e28121fbc3d30dae196c6bf803f13e10e4601c808712fe0eac1e989eb042e22a423c8473151a0d3c214893107b6259a0d2c3ab07de1384239835b153905f610a8b2e810f14440d2808711e60f8c1c889f6810f24c41f9803913d6082c2d38087037e06e4049809102f90e464ec8511034a24c41f9803902a627ac02989f9017219ac29488f30dae04542ca879e834b27dc4f583e113b200e40a9805313f214442a588f3022a06944a6858715e616ec1fb840110b106964f5854b11e6045401c88a9089e10ec61f821507223a942d18ae113e226cc0d28ec28a9727ac2a589c88b0f12bc4f58039140a282442685870d81152e32d803913d62b744f889b3049e00fa288c03902a6152c02989eb0ce626cc4fc896713ee14444f8843d1412213416f844b00722b7429c83ff0d821b5c31185a30b3a2d44752467392ce27dc28889f1049e0f541b383728a9700e40a989eb1152198c3348ea50a6e014c4fc45378b3a16dc5a286850d2229342ef45118a2227e44f58931017223cc4ec81151766282442689f70a5327ac335803911521b043118529149a14dc2a586ab0a7212b42c3c57f13e1152e01c89eb11520d4c62d869917de16fc2be85e08a6f188c35286a306a614e45f74529868e3932288c039084f054c02940398072276209fc5dd0b6a39a4752406d865a1a3201cc8d113ee043c01c89b300da0f4c21386d70cb604fc4f84427807226cc4f588d113ee043c4e3899b114e16542d1859d1d4a27c43218c3105de2132036c039136623444fb81ef13e100e6213803911a2005c4bf89f7021e01b44f88c951262) (ReplayFast.packedGroup 6 0x31c4d4451386b62f8a001c0030a251c8e0018d70834b000c0d24537800614da08ec003023905960018164841b000c1064649800619220c3c003030d184600186108c0f000c303429b80060a6a02ac00300a907ee00181fa8e27000c6cb44238006108a035c00300d5138600184e0846f000c11b46e580061b92386c0030eed1c2e00187428b0f000c2c3470580063b822a5c0030a951bfe0018ef68de7000c74744e9800613a2378c00315191bbe0018e628dd7000c3a5421d80060872205c00308151ba60018dba8723000c1c8433f80060cfa373c00315250bc600182f08dbf000c43044838006120a279c00309e51b760018aa288df000c237468d80062fea345c003152d1a1e0018bea8d07000c57a468180062b5233dc00318b519e60018b328ceb000c5854673800628ea332c00315910cf60018a9c8177000c05d40b787ce02da11dc3db04760cf47a145c387b6170a261c367066b090431b8b9684770d9c1ed86bf10ae29541bc823b14322d6c67784c3080a0cd422e42c992720b2446d4641802e211a171c63f0a7a0b8a31ecd9d0ae518ee63085568c0b16ac37a408d8d0a10cc37f4003800622b201cc08d007101b6302806c8b5b18142d6455f8c0a157a24bc497007118e677680388c43374401c461f9afa00e215bc2b700710f461e880388c3b39fc01c444d8c0a11320dac1b50071186e6ed80388c33181471041a7834e00e230bcb0f0071185678680388c2718145d145c59e0a00e22c3c883007115fe60a80388aab368c01c454b9da600e2294ce9700711446750803889f33a5401c44e99d8a00e225ece930071058e0b18038895f199401c44ad95fa00e2254c61f0071122e6fb803888571a2c01c421d843a00e2190c6050641102e598803887ef36e401c43f1956e00e21ebcdb100710e463e18038867f2d1c01c43059a7a00e2180cc2d00710bb66938038851f336c01c4289979e00e2142cbc100710a0e558803885030a1401c427f84fe00e213dc615007109de3098038839309ec01c41c7850600e20dfc4a90071066e341803882db19ec01c4137850200e2076c63b0071033e31e8038819b181432040b98c7200e2059c605051102c631080388153186c01c40938c3200e202cc61d0071013630b803880971a0401c40478c0a12ba01ec605095900364ff803880170d9451e824f1c65000e0018889007a0162001c03d008e0034001800b0e06024c40740498a820d941f18115177900f6006800b0006211c2ca80a90c86012440a888b112600f4339804b0d82213417788a4809702a4026804b001a000c0058df7067d02a60068003001602a400a859d0b4613e2054c047012622c438180591111024e006800b000601644168391114a012440a83e30126304443c40938006002c0068049102a016441683e3072201344238dd1140a0cfc51b4059914a000c005800d009220541c88c9510fa097c1b283e7147a2824426805910f21444618889080b30e444528c9510fa000c005800d0092257440a4049801a000c00580150b4e02e443e809300b20124006800300161b5c32d884702422294127803f15ba2242049c3f5001a000c005895700b2012407b8047009a012c1fd882d0e062ecc4078a091afa213419f86c080b302cc05880a9001a000c005820b042201641fb882c809302c405480030016012427684f705da025c0df81b707ea066a024c0b9008e0e44026804b001a000c005887d0092255c049882d0e060f5c4078d7d114a0cfc04ac24f1ba9024e02480b10152000c00583fb0dae2a6471a408d8d022d12043c2410c5a3752024c371139219a427c40478722021c1b286bf10ae29542c38095019e012404680cd16b603dc023809310fa28f4452409387e2024a023c00d0006002c1c886bf112600f44458095010e212c51788571432295406780cd09d2203c1b283790466112c1c180b30096011c0f4820b08be2be402c83af08020cc413b82b102660a3c43c40cd801a000c00583e10b89012604a8049060a22c2024c0cf012a0e4435f885714aa021c026800d0006012400580ed019a22742dd88470ade3ce42bc887081db0034001800b07c2169c1768800819b013402586870072033c0ce809507221afc42b8a551432212c3f98365010e0034001800b16b603dc4238f39019a2b9c22f88910802321c78d40cd87220d945ad80f70d7e215c52a8379019e067404a88550ede286442587f3145e021c4458893007a3ce457388911e36128431581c902da102c0e380cd0979033e04a83910d7e215c52a80b3016202a40068003001620541f18a0514d502562c383910d7e215c52a808701520034001800b111219e41e980cf102a19cc1f38aa9100208cc7998095060213e42ce8c94819f02cc05880a914d6021c2d3819d07221afc4268a17010e033c07b8893111610ac4588f4101da215c52a8aa90016000c09088890422212c42f8a2f007a14a4200888d10ea1bc411085ab19ce17742bc857d113a22442a08a85026e122c68b45298722021c06780f70016000c0908889042219e41e98473075615fa215c3910d7e215c52a80cf01ee2aa400580030242021c4448211033a19e41e98587076a213450b884b0fe600342aa842b113a11cc605816b075616542ee88790b5609045908801026e14a2076c0cf0016000c09080871112)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x27b405f897b01d6243c02d801503f6196c4ea8f0713de19ac49689e9043a093c4b182cb007e18944d783f107ae1a0c373857e83f727b405f80eb121e016c00a89d512f6005c46683e307aa0f844778963125a0bdc54d81fa802b27544bd8f0713de005c466840b0dae165418289e90c4a28ac4ef820707c60f541f088ef12c60054496440b93aa25ec78389ef060a27a431286c110ae0bbc52a824f17662ae4496420793aa25ec78389ef060a27a43128017119a081c1e4ca3706f5081e1b283671292258c21d8b7c802b0fcc17b85a10b52242400a8ec680b703ac48789d5017e25ec78389ef002e233407b811511de016c1e483fd0dae16842d482071d51005612c8014840f19f469682070df619640f38713064a11121e4c9d5022a23bc4bd8f0713de005c46689ed125a27a41828625146e093c1f08b2d0316258c2af8948860b012c07682dc85a7188c16e405b93aa045447780f701d6243c05f897b1e0e27bc4f689e900b6258c33486cf07ea39a4754818f00fe01520fdc3f50cce19bc75486cf03f5016e02d821d8cb6275478389ef049e10f401f87950f3626bc3f98a1f17a6033c02583f107ae1be437385ab08160ca4054849f1af20c12075c0bf13aa27b407580f7022a23bc10e8963051a27544bd89ed13d22f9c12482d30cb619ac496836f87c20b2a169c3f512f63c1c4f78017119a1b5c2d085a91d52081e02a867d040e1bec70c865912120f241698e1b00290876146897b06ce0f544f48be7181903ae07589d5017e25ec78389ef002e23344f6821d10ae29541b7421d843a1b021b7caa9176616bc4a4896311de157c31c42dd8df61be43528ecf03ce1a0c18f8687088908761468be6817f27544f6821d021e02fc48782dd129212944f442dd817e27b416e821c85df215c52a884d0a4a35ca16ec90f13aa043c07582dd10ae213439c8a551ae623bc1be859507f60d9c36b89630cd20dbc2128e5a85bb2f9c36040bf93da08744ea810f06ba02fc4a48723074a23bc2cd89631a9e1e74504875b109a1b043e28137001a0e7c0278cbc817f0d74087815307060d9405f89ef05de1afc360862305ba198c334866b06de27a44968c310c4a093c4d78aa90f2a28bc3f9885f0952125c4b1819503c612b44ef8b9f0dc631da256c1bf0a6212b20f1c14f03c6075c23a45318b8e0164270cd5b079d125e364841907b6125a254c3d307de258c3648419092f231c58389cd04c6049c4ef84a90ce2181425642dd93d20d7408782ef0d82188c35286710d5602fc4f78c310c4a26bc0b6819b08a614c475482dd125a093c55487950f3a28bc42f87ef092e0f4c1f789630d92106458389cd0dea049c4ef85ab0959125e36b85950b1a163c605830113be258c64b84ac85bb0d741fc8c950b42163c18087151776001c12c82dc86030cf41e642ef86ba227c4c989bf1096215c4268a55142e2aa450d823307a627a4127892d192a19ac2ca82fb05de155c5d482bd0bce12242fc89af1b6a194205fc36506ba043c05f8aa913d2093c4968c950cd6165470183010d8228ac42689df142e181c2ab8453091226ba180c6230c4a0c0205fc35d141202fc42689df0d82188c3e2804b0602291476f836e85332f94360421d93da233414c890f075627541ae85f7092e13844a4821d0c362d0452484770c2e311c05d81650292058413e89df151e0ac431f823313d238ec4d7461b87560d743a286ff12c60d9c2fb88ef022a1a34037861b0b5a26bc4f485e509121cd23a2c74108e210b438246ff87de184210ec3ab0c4608744d7862b09d21bbe30b806f0d1908761ae83ab00ea087454785ad0e0a1956346847689c30eac1ae85f711de138424b89ef13aa0d9450286ef07de258c20c86548ddf0d741d5847108021952270c3d307ba13844b146558f2a2824517884d07161b041318623057201d44d7863113d1125e4ea835d0bee23bc1d585a512920d9424b8e030e0a1bfc30386ef080201bc1e98a050f2a2824517884d071630bc360449793aa125c4ef45a58862169224bc9e9092e18c43128391135d125e08a86c11b9a215c2ca8a55192a24b407fc3e701fd0a6646689d513da227c4df828d01d6125c14c89df0a8227a45f386550d8212c41c8884b10ae28bc3c187450e72252447783fb0fad1d161b28acd039d0a664f48e030e0a181c1b08743129203ac4ea86330caa0e442bd89870a7a029c14c4743874e31ea14cc63305321b0224bc28d17ce125c3604741874e11cc39ec47906c21a32392c79b143e1c943ca8a2f154e12440e74497851a2f9c4f489ef13aa2134545885714aa03ac32a889f132626fc39c88ef092e196c33186690472180c2fe8c691d52008424785e70206160c508473990ae295442680eb022a02dc6b9892d0b2a325224bc84d1516215c52a884b01d60fec71586d70b2a16846b98ea9022e153439c8963087a138c49685e506ae125a39cc3fb1c561b5c2d08ea9119a112c56f88570f06212c51784b101d6227c4df864905a20e9c0c3894906c2073c24b4655935e122401f86c10e42196c4268115142e2a2c477854d07f6195215bc3a9026e0ada39bce23028a02ea389c3a909e2384c765871301563ba239ac3d307f23bd422c473387ba0dfa397c133160d1ca652a843c86171fcc4118d2e839f09b41b2838f183e073c5ac881d0616) (ReplayFast.packedGroup 6 0x132221c4430b3a1bf23e6c35316e1034e18182fb01a61e260ec87888f97147c42e47c58aee173a3e1c67b0d4d1f061028219017508ee44b898b00521c0c4eb80530f8a19ac2238929142a215c52a87c111d61f0c11d84c712be03dc03f47c9912e262c07447c58dae1f0c3e088ea8f8700a40298703112e262c1fa83fd12be08ec49447c18052225c4c580e900a5111e33484468f7714e426a47b78cb619ac78c89288f6b14bc29f80bb10ba19fc33186a48f6714fc00a47a1842211d23ccc21708ed1e5e29f85b90ca91e4e29f86a68f1f13a42e9459f8422167c2e94789864a02ea04fc63f013d1e1629a86fc8efb01cc15a477b8b3a1bdc37386a880ff063c03f415f9d12057c475477789d2147c28d477582920e9c10b817700e21a345c0402d8a7202e42bb81bf0bb209cc2e684d517fa00b22ecc219040a17623b9c9fb13ba1dae3b589350cd627d4319810f04920ba23b5c769021e09043608411109a0bbc35a8a8b0cb632fc4fa47698c6627d23b3c21906c211d20f6c0290e0604fc4af890b14f624a201cc03903d902fe01c80be8e4b00e439241cf8072073a074c03901d108ee01c823a833f00e40cf43b980720ee200dc03900351d9601c8a10897300e425c40578072015a0fec03903f91d8e01c8dca8ebf00e44424759807226723aac0391aa5151e01c8546882f00e420b475380723412041c03901051d3601c8898834300e40d0471980721c623a5c0390fbd1d1601c87e08e3f00e438f473f80721cfa39dc0390e751d0601c87da8e3700e438d47398072291a208c10f08211bbe64588b3021e23aa339cb2913b5186e29785cc87030de41c0852786ce149a308ccf10a8233dc61a45e384321a322f0cb9318dd177e46d81151289149e4af811511b914864758c9b1165146e6518011002600240e543d987b21d0228bc53b099d06b60d6802f0a2e04840ca85270021137e45b80171239137629a85790ad9136610280ba852b14ec10c801484e706fc2bb84cc834b14fc34040e18ba203842e740398a4200e2052c5351a59028e28f86d6813f14e435540398072146c4d34039834a25cc4dc801700a606944b989cb007226e426f809f014a028c26c84dd052a09cc4e781bf09f1177629a8c4889a7135426985070011176e29a86f88bb302ec33c85d783361aa22eac57d042e1732189c6c90625073636481cc8087010c5b645c78756186a256c3ab0b8d0f661d384ac80b70f6402d4525874e1d12126c627049908de05582368a2718fc29244a98af612a2109c2130a2504761d3811c80070e94001418b87c2062a14dc0ad053500562f080148ba7177c00a45d18bba00522e7c5db002917362f18014842b085400a4219843200520ffc1ff0029080e1018014840b081400a45b58b6a00522cfc59f0029085e10b80148b97174400a45798af200522bbc577002915f62be80148b7f173c00a45bd8bae00522ddc5d5002916e62ec80148a7f14fc00a45b78ba6005229dc53b002914e629c80148b4f173400a45a38b7a00522cec5bf002915862dc80148a6f16dc00a45358b760052297c5350029147e2d180148a2314bc00a420b84160052107c20f00290a662d380148497172c00a4211842200520d2c0b9034900e600a8703139e144401c86630cd2092a0d2c5211396146c4d380151372069448385390a3a147c0cd86730532092c2d186691c56325447389c31cf6045431982e985de1b0214cc59d1a7e270c17486330531147e29c86a90d4619e43348205049616742dc8d0c8a3b05b45a644e98b3a0052125c013002200243db41a5834a00520fbc3ef06ba18420d2c5210a36269c06789cb0a3e147429b81a512e61c0c50a884b0fe6217c3778cdf12821abc09b85610e6a26f20d2c5370a36269c28f81a5118a092c4a081f706ca15dc4de89b90266043c6a38541080210646b4895b03d20fbc23fc35d08e9092e28d89a70a42157a0fbc537034a2314290851b134e033c4a081f70a720d7412585e283ef0d94290851b134e033c0f482050ce60844378827f11ce041c4dc847f03ee0f9c1ee8925087e256a0fbc51b134e14840fb8377024e0a0c4de447f83d20f4c2358d8317690696290851b134e033c2be807509d20eac10b8d87128229a40bc81a5124a049c07b895b07b611fa39ac1bf00b114de28d89a71372273c29080cf0e6a25cc00b88c50afa01d42888d510cc614dc33480091c151cd628d89a7139e14841c8451b93961cd442a876f0a3a146c4e18631096e12244dc47358d8218c44e147158e92333463c45218a42272a389c9c117ca2dda290c5210bca270a290c9c30c4a115429046ff87ce28f2292c35d0a491bbe381840f178d148628e85210c11199e1b38b968ccb2d5c2598ad68ca30d441a180ba8c371c1413e8b731521171e377800c8b53380c303459b9416353a03fc07f0cca06e22c7c14115c915fe31f8dfc85fb2d9c17e456b875206d42a580750955157e09b83a5179a1a3430b45319c0602ea292c3ab178512b63a282010cf112a60df8142892f29dc360440b80961be2203c0ed01510bde1d283ef0b361094130847306921baa10ec16d0cb1081e076835d0cc605b435241fb8e0a05da0f6c15d02b207c42b540eb8c4a2b1426340bf8bca1af442588571046286452a805b1b9610146eb845c80b7101c0f6845e802b)) (q (ReplayFast.packedGroup 6 0xea468d80358d1a0d6c0018a910e0a0ea4109816f006a06043cb8be305e606c432a421380060ea4150806f0d1a0e62001c3a90b4a171c001874704f21ca4153817702de084c1ae84770d1a15e43cb8f0b17c600bc28a83f90135084e3bd85c700060ea439482a702de05dc5ec84650d1a06c43cb82128ef70a9c1d485c700061694394816f02ee2f64232868d0ab21e5c5f1802f05e2195604d85158a2a0312153c7470b8e0ea403782a70ca91dce03a857d02ed1ca63a3827d0e511d1e2e3800307521d1c378846507411ca60a28397168202ea2e3c7290b8d1dc634687988ec70ea43cc458782b62372256c58709591d1e1d482b10b8e1cd603786548e23085410180ba8d8b10ec72d42e58af21e1437c80e105ca1742325c2df07fd170629d80ba8abb1be437e82e58d0e1a0c19682e48a0314d437984d7842a14ec00a44b3945e307a0e4c1c90e690ee61b28711173d0a3e2e985d10a721602062c4eb0a5e174c0f385c8804708d445981330982212c42b884d145e1fcc52a872b142e2234210841f11d60d94099854116f6043c5ee8aa902b2055c0118d9f0966031439c428b8afa311211ac23511ae130442b8a5502a61404225821703ee0eac1ae84d708f20fe446c843d11e108d6260884b145e08d443a8265183e23ac145815307720a3c280c05311bd0a3e260884b145e223409c8541051a215c52a836511c2085c64a88f1112a23643a48acd087a0f4c3ac88dd017a0cf4147847487731504260884d142e212c3f9887311c2165428f84e91816153c47481170c8623c4244848f077108d6475828b051a130442b878314aa212c3f98401081e106446f88dd042e0fbc23a833106ae191446c8aa9022e0a3c11a86e316420e2459e8296851f0cc4260885707de1e0c42588230dae23c4349869d0c6631e414742358982215c3c1884b10461fcc43988e10b2a147c2748a7511d2190c478863318f21d8c247823507710a2e260884b104628bc4268365051618b41368b5d0aba1794478428b851a13044268a8b142e215c3c18a5510961fcc1b2887311c223c444a8633174a34dc4758541159a040c325828b0b821404792428b945e09942f4828b071517061dc8a25007e20dc2e0464b8d8a192c3a34763891200fc6308a748e530d243824721837200bc0dd464587de39ec1ab843f0e0a11d22e0c6450ced15761c7855d0ee1135e47e88bb12a623741ae85f683030e941ae818108e112565048a8b1b8d11761d281371c51035e06b80d109a110262478764845b0cf423a4169845a05a4202c2990dad05a64fd816907a60ff41fa893512d60d9c2e089f4845b05a432d866b13ea24d412789dd007e27ea107c3fb053239a20b4c9b7053205a473483fb1306277400b88d503eb14e41074169880a14e410788d5193e24d44ee80170ee6260c48b83fb05be05a44b5840513ea093c36b89dd0cb619a44fd8e09087a00fc3ca89b70fe614e410788d5002e260c39182110b3e25440fa8d40841f082c2be85cc82d310141fa86d70cd238240c7819500fe396c72583cf03ce356c19286e701760b5c29f820f000e08b42e6812102d605a415844058b4234a21b7c79f0d81089e25085e50912212c42688550fe6208c545876f1e362f7442886090192074418b8b23044d0a6e31f823b8a72135a0afc27f159504d631884890bf62aac3018d310d6617a400f81010a9e1c742cb85990e8903664fa80d9122e277400b88d5026a26dc2be815e826b277431884890d82215c4268a55142e2a2c11d829b126a19ac09a86d711ee0fcc08a8bb302b50a6e12783e11b8d08ee2ca8e87022a155a0afc9dd0a7218fc03a8a8309ae24d4243824f02be173400a851f09d22e9c24e86e7006e07940b8415f84060a6c10586e7017623dc35481150336189439040d98ed227d412480d9141213f44b5815f0b5e27720afc8f71d0e0fd409a86d7126a196c1b740d98ed229e2065c94513ba1c547aa86710103100437d405b92be016c04040bf8e52215a040c3d506ce02044ee870304763a2424a805281031dec48589d71ce6303202dc95f07aa0d9c02d892913ae18946e0405b8102016c38189dd06a619ac05f80cb0d4e1bec29f8686819727743358353013e00f44d586710d0a19f43e589d70bca032c541807d13a61bcc3c28535089a02ac2e98e2702920e541cb80d9119204ec638864080fb18ac03e40bf80b619ac0408353013e26ac315870313ba112c05f86710d0a19f43e589d70bca032c0af853513a601f65bb84a100f9057e37e82e50ba5032e297853f10ba02ec29b859303be1bf205fc05b0cd602041a9870313ba112c353852f0df21bec29b859d10ba3494222408192be242c31683d506ce30344eb405b80b6257c4eb86250d7a215c52a843d02bd016e02d87bd109e020202dc95f00b6282442680818d7a18944eb405b87aa016c22e845f0196262c44b89d707aa189405f405b9766322c02d83d50812100c20289dd128a1d8c05e80811d96242a3b1c89713161d8c4eb47e3841e02ea14ac57705291ed619e83ca8ef703b41f8840b07ae14dc3bd86e70f691f2e27487ca8fc308142d18014852b14e429a8295011a136400a45ad86be16b23efc31f0d110a7642b884d0f062a2c6aa829c8fbb18fc1ae8ba68fb702f402b41818d1a0864001417f82fe06043b247d58956) (ReplayFast.packedGroup 6 0x2c2021c3a9008607a41058215040602ec328813b04fa030415c82590c46017c034814103963b2c40740698176311c57184010d0e3aec034870301b101a63df845e80bf0ea40148069188e1a1c4fd40438086017c0148ecb13f501a61d48141028a02ec09d80c104b220ea02fc0430752017c0bb8ddd028202ec328813b04fa030415c82591cce188c1198eb90cce255a02fc00d0ab215f425586150afa010c00683a91ea201a436084a110961fcc02f8427011603645ee86871451022e76589dc80bf15f47a886c1109a285c42b8a551096208c006806909420ea413182790235010e00683a9015604ec021857d00be02247a880690d8212844258857109a208c52a8a170116098c08dc60d06161ad435985eb024e1c4c0b780f706f60f8c6808f0911d5022e03483a9015604ec1a8815318e20ac411980530236211c35d881281130ea4055854a80bf0ea402f813709ce2bba02fc57d136a276c1d480ab0276003404489f310760504273816f04c603dc3f64043875202ac2a583a900be05040938179015604ec006855907060a3402380890906204c41d862501163c2440a851707c6010c034408b875205e407b805f02820d440068123011607ec072853b00d102261a8808883f738ec3f6823316390226044828a836333dc673874b0b65024603a857d0f7500ce1dd86b107810036019800d02920ea42bc8b5f04fa04dc02f8a9501761dcc0f3803d1891017e037821502ed00ce5be800d8542000c4bc83a913c2017c243800d04f214cc1218961068617944f28625010a08cc5bc400d80be0a841d4800d09ce14cc0358084801b017c048848300660a842998137001a0b7c765825703f60aa44f282a1000625e40d888ed04160a2e29f80e484af0a8476580ab00be024403583a90e19024602f82a1075200140a08abb01221c3424d409180be095c283850f05460a7c355400d80be0a841d4892b001a163c2738ecb06a2095c287850701220a8c3554257800a1272048c4ed0a1e023c17e400d80be01ac49582a10a660ea41a989e5001a15fc145405f85420ea415d89e501da18fc1cb892b04ae017c151825909ce209a02fc2a104ae0a8436c800312f20ea408d81b10a66209c47680c11e16024402f82ac85170a8412b83530db2000c4bc83a90cd6046c0d88533104e23b4060870b07fa0be212bc25705150e5e15d863f13c203b44f2835f935a093c171c6bb13a50aee15086d9000625e41d482e31d9602ac037834303f604ec7078827023627920fdc2a11d9607ec1508ecb01561b9c03783a9151107ee03780ab07521b9c0fd82ba86870a8476580ab0ad50b8e15083a91d96108c1718047026d0ab61d487368543000c4bc89e7027e274a0d8c03d036207e62bc85dc836301a47a881f907c601a40d8811513a507e61d486b506ce2584121826303f2182c109c82310962dda0fcc6711c3d06c61bd8161941204464268b76808712845bb884b10ae1fcc52a81f90aca1adc2a4837b02221fcc1858cc70aca0c5c02186b704422e5a08dc11b1d96036208dc14100d20ea403780d90b1e05845bb885714aa03dc08d8bb302cb161c4b240699ea2000c1d4897100d20504109892302ca1c0c06c8ecb0cd60d4c29f839d0d4e1bdc32341658d7a215c52a800312e2054c4d58165000625c41d4858f03622ecc4ac421380d2050400189711ea20ea40a989b100a626dc1ce8a27042506c607b811509e22392060c343018101a6001897102a606c403487fd02ca0a2e27a835f1d9501a60d8800312e226c40a98165075201a4145892306a60ac413e8f510d82215c52a82ad135a098c2f2884b1046182c33887f3135609f41508127072e2c842d587008543000c4b883a905410ab60018971075205244d582a19c462b944728b1112b10a2e00189711ea20ea41098a2717020e744d6812713561b0442587f3164216ac3234213849e0f845cb41b1800625c40d88f5104660a8c14587fd04b2248c1f082a1042626da150c003084e25c2145c233000625c47a8815304ae248c1f0816504270ea41cd8a27172d06c61d481b100de0d7c15d8ad30ffa07ee1af8215051506c6001897102a63b2c0b2c053136d058610a816e806b04fc4d54003875200d41098003055a058439a4035806a05242bc81b0806b059401a83a904561bc410b85a503f61e642e4858d0d1a14fc2e641658542059401a83a904561bc4001800704ae16943cc87970d1a2f8c28a85f701350a860b28035075208ac378800305421dc4145c53f05150a860b283a900060bc412f403580060ea414f8035072e1e62145c03111c500d61458431075209f438281770af200d2145c003053e1d8a115c42f074106c61d481b083f7085c3cc87b30d1906c654881fa823b047400181b1136a0a2c1158ed48517047410481b1136a0ea4145411d800619544f984ad0bca06c44da811d13ca01d411988f50e5225a44ed8c030a82045428985c70f2a138c4fd843105411ca60018655084a06c44da807518060a84289c3a915221c140b7422b8456144a32ac1b1136a0ea40a08a910e0a1dca2e3c3670e6506c61d481b102922a4410987050af205da0d8c003046612b40d8812713ca27cc179c9db09422f7470e82a78bca189c65042a187520514378879883630ea45488705042605dc00183a903620e6414f87988363))) (q (q (ReplayFast.packedGroup 6 0x247c43d86d707a624a41ff801709be07d4491878d0c6230444dd86c1172e23e44258253047e01941828a2f10461c5c3c885e5044e375c1c687510682027409e404980562464201836d076a24cc225891f10f6072438189351252005c26f804907a6116c0f486d3125e07ec6a683ff03ea248c3c68631182226ec3608b9711f2212c129823f060a28bc38b8227071a1d440e2813c83f724d4497844b09be24cc43d85370116102c17285390c4a24ac0bb89228093112c499802b1232072438189351252137c20183b503ae2364640845b03d2072c2ca84e90a3e324c05280491255075e14c820b03971b5c6a6853701161a4437c41c9805624641da8ad917c1070e3128da9154d06f60158919094a24ca0d9cd4d0dad05de1138b7681bb18b422a80858c5a295a015c9331252021401583a7116e043c1d288f9125e308415540418c6631a432d82ee80570214020802b0302096a015c1c90056248c0208233126606f41e981c31236080c06e81fa80d718dc67d402b810a00ac21687c1085e19e40e48478805701040bb82c718ca2004015806b0aee08cc04281a3010a0f4c1f7891b0406188c11d417782ee22dc0208233126624a44958541039621340d983d316a61b040e187950f3a246c3f78b7b03ae138c2f9892e83af072c4958929010a1fd42a089351d7a16ac2b181271a35072e0bb88b7008208cc0d98a0912520f4c5a941c9810a100421884250d1a1194233893503ae246a0d9c085037a10b421781c882ef02140bb80e3842e15f43ba847308f210c4217868d01c6135c71e85cc82ef02142be82170082072c29d80710b9a05e40bb81b31809072e1e980410466070c48d81cb0407199c49941cb810a000c47c89330c5a0cfa020c0850082100421884250d1a24d448d81cb08ca119c0eb41fb8c6e23e20ebc3d30d9224cc494808506ce0fec46c853f022a0dec3ca8a0910be213436086230d561aa436a86710c0a174a0e5c0410396178c04241cb810a1cf402041c98f8219e423c4041925206f40e488d9022a01020e4c3fb010901060de83d30386246c1b3837b1412213449986c10c46010447c8633125d070e1f78084837b02140d1c47108e6081433c40c1826e033c06040dd810a24cc00183a505ee1c8c45b8617123623642cd8b76811b140c27f84be808302142258a7d074a01041594089811a1f042e940859252022404284e90a3e0374649408589be24744998085051a24bc73d86330346248c0fa88d90d82282c2d741a3926602144978633051a39ec48e80890e06036435d86c10c72215c48d80af94aa13f2044c92f12520224042891d126618cc35e885714aa13f448d884d1516092448f887b0b5e014c46c89350346089463383790922123c32d893d10621984321850b1c3e1b5c057890283470f4c48186c51a9a387c36b867d015f02bc5a74089923a005c4944085810a137c4944085925e23e41d48089037a248c0428137019e27f4733408582a624740d188f9001a156402381bd124601d41d48ecb1c2602ac04241bd91f200341d481530112247449981c3049a098c0de41c38752054c09b81bd8486068e0298934811323e448e893310f6246c56c8929027e137c49a800d0ab224bc0448923095618c436082270369022649984df001a0d9c2a08acd123e21ec03a80890d822e5c4258857109a08cc11f8a55142e2a2c15b8f4b0bca1c7452586cd0d961d142478254811324cc31280891d9505be29b8d4c82ab10ec30941518a72173a08ec0cf03910376499891d09ee165438180d90532353446c81bd0cfa04543cf804388a20b7200dc01b1ad9009648a815501ba04740218024827738545724043874a10c4020c27d0275009648a804300de047406e815511a627ec13e8263074a22ac4cf89f303020f4c1fd83f907de23d44998969020e093c36485c70f2a32ac01289b502ce04ea012c107049e171c3cd8a1f0f3a1c9c3ca87ad06ce17943138041004a054432e850302fe0f0c6f382e10802294c0d141678b5a1a3209dc13b09b211da0aac0dd023a01bc021891513b619cc75f842512d20d9c34683a5179a27cc39189b50bca189c24488f502a20f74499845905e20fe4335823301a505461ed824f08b104ee10c847680ef0e941cc847702a208640eb8005001e097c158870d00ed047648a835d01b9046e2b085d281bb010c4698185130103061d2842f0d1a1bc45e540b18f3a1e6c3f78a1f1b7901be48a81370086234c076806f06a606144c083a50abe0ae41598e1100ee03741a9818105ea1aaa037c933122a010c076813711a622ac4ed8673002e26041d2845d0abe0d744b482b90566384430b83db06ce0e7c027823300ee1004218812706fe02f44fd87950f3a1b243d6885f0eb61fbc1df83bd02aa070c15f82c30e3e204441f86770dea18446794043922a010c09b80ed0235010e021806f1229021631f86e70dca02ec0588a8880df00342ac804713e604744c0802913f60ea404889b501823b2c1cf806f024e021411982f2823704744c0802913f60ea44fe8eca812318fc04840c184c627cc00689331156267c2508851104a20a450b8a8b0fa6276c2a082d909122e141538f1b0cbe19742a78167003e08f42c28764816314f477e4043922a04744c0802913f63b2c0378042811714dc3c740698c3a012c05c805f8956) (ReplayFast.packedGroup 6 0x70c1098044822714b43f38ef8808b1284318804501921dbc42a8b76808b214425086310bca182418b823d0d8212842f286311096213442a87f310462a2c3b780450c1217ec25b8e750cbe151c25c89c103a2159207dc65d0cbe1d2a073c3d700961a9433c82dc81870f5c02580ed060a1bc4352406f80de253a035c62d0bc1017e1ef86c91bce05d40bf404383fe1f8a017c1c705da017a010c97707f6010c00289d713b6093c010862505321b5c32d8daa80430fec06189d7000a093c4ed8021128a1c8c739802f12be0f6c165402f87f62c045ef896f084a19e4223847503561b5a010c9ab000a0e0c0108e7306ba17dc1c883fb0532084429c847f013e0a242e9844703ce164422481b90376065401781208043276c360838313ae093c44b884b10ae21345178a55151610f455486030bfa257c07b80210bd20834073815301f60ec42498207051213ec42e86e906e1010e00289770086044c48589db13ae09141fd8c5f1096215c426882314aa1e0c5458b6112be01ac0e187b70cca1b5c4a28b0117be109433c8c3a80d70fec06189db1216317c42b8a5516c2257c4268a8b0f06212c51782450c6e225c4c58c69005608e424680e702a633fc6e2806b07620ccc387838315ed039e07b83fb112e262c0ce88c9023208241ec8b7501ce0dc44a2888d10ba1004168847506c2061a089c005008625dc48589db0c6e0904106895f01df0f6c333404392ee0fec02181811289010e4ed829906ca0fec36b89d7049e170c618895f10ae29541be80f700fe111a015c24f0c050016002802b125224cc49181c507a624bc3c680430187196c20240438c621b044268a8b142e10e201ccc31109a285c08780c2805724a446c8115000a248c49981c507a624bc3c686311862125c42686b3142e2a2c31d85fa800b00144958933125203bc01c80ef000a24ac021891d125214e401585d5116d00ae499802b12321b0442b872b109628bc1b281c507a6010c48e8de902661044089840108fe39ea077c933000a24ac0158919125e010c48e892906ca07141e986230c66189447c853906ba176404f847508f2353420083ab09d222dc188828e8073165414c8dcd11b100162bb81b3116e24cc49480ef11b224bc00286250d82213450b8109038a0f4c0cf86d70b2a155c01c85f905dd067e32d8039926624a407788d9036622dc49780050bca189401589190d82213454585fd046617ec248848f142e212c0de88f902120714021891d123e21ec1b2823f0072154414a8597033e24d201cc9330056246436088570e56212c41181090962010c48f887b0f8e098c1388a7d172a00e2002c1bd11f203bc46c81b3038a0f4c021891d005606fc06783dd12360a0c31e8865000a0c040398a7e837b24a407788d9036622dc4978109037906ce0a980ef11b224cc49484b1038a010c48e802b123221ec49783dd022a246c0fb88f91cf618cc5d28725005903be0d985a1125e03bc0fa88b681df13ac4948043123a054c08781bd11f20d7407785b50ae103be0e283d300862474015886503c600140778e6c836707141e98299036507160158919126624a4021891d125e304447c8a7d0396075c49181c50f2a28243f9884d0d821894016809f0a7224ac6a685d909d217342e9857d0b5631dc45b41c580862474499802b123224bc60888f914fa071449441d7808624cc0158919125e304447c8a7d1252075c318844f11b107ee5058a048397010c499802b123224bc60888f914fa24a4311863f0d82248c42b81d714aa072a0ebc1d711f224cc4948043123a17dc49781ef116d075e499802b1232304449741cb940a23620e2ca051e7223642fb88b682df0db420c86c9077e33742b34113808624740f4821102ae042446c40498f8217442e6859d0b81010e225892909be005c49980491236010c015891900a624d435f885714aa302446c850b03ad02765388620808724a4499804912361c0c49a802b1232112c48f887b09be044c46c816f07a6281408a879d0f361fbc50f81c5125e010c32d8d4d026a14dc491857d02a1010e4998703126a012448d844b09be044c46c816f005624641e98a05125e28244268043013a012a021c9330e0624d4024891b0896137c08988d902de00ac48c83d3140a28244268042839319f432c83c70df507162ca84e90a3e302c64980a5125505be024891b12661c0c49a844b09be044c46c816f0b2a13a428f8d4d192619f405282dd1256188c6e6416f8396085402a411387ea075a024c049076a2b62024c11300562464024840306da1ee4517838b0f7a213c42f87ad089607140fd8935081605bc0e441fb86da12d41898b190c9a088c16241c99266012c16986bc838b24cc01589190092100c1b687b9145e0e2c1318703126a102c29a8068822724cc02487bd109e24bc04ec6250d8101260248331013a1654274851f0532324c494813f126a044c6a6867d0a721a9a089c929076a320432188d9005624642018933124600ac48c836d123e21ec497878d0c621b04425884d145e1eb450b8a8b0716153c2ab83090d5e1514089854d077a08843c3409d813a24d409f8928813b0124497809d1a9a14dc49489330816189436c802b1232112c43d84df05ca24ac02386c11096089c517892306b2024447c409d926624bc36c802b1232100c1b683b50896)) (q (ReplayFast.packedGroup 6 0x7863d3876d0c1e127c2b64085845e06ac2bc862d0542078435e884b1046217c0428c9d0d5a16ac29a86ed13e90786316820918f106ae117826d051a06ac0ff81e1046a307c4638401055225e44d689610c8a0b8c4f042a98c5a0a34154897112b2085c1f7864508ea0cc43c0423584da18b43d3876d18f2278415489b083ff09b438182a11d01078629c822f0afa1b640ff8979042e08f400a829909d217244e988ed03ce078408a82a312c231bc1ee84da83ff18b40ff823510a61b0211ac76d18f225f20ffc539045e15f436c862d042e08f400a8595053213a42d585c9046a079c0f08dcd0546257c63784190d9207fa151c3ef079906ae0d580dd13e906ae0d582a30cd6001432d822f04da18b41548a3513620b9c2be84e90a6e0542151c0dd05450aa62508da716ed0a8e117826d0c5a275c360884b1046183c25089b10d82215c52a82a30dae07d41e98a0511e10a8e2ca82991b9a23c206ec5e501b906ae4e981ab05461b5c14c89e111da31e408a882b14aa2e92151c9e107a61c520d5c65b0cd606ac4f0420990460822150c62d145e0822128c3d307f22904002422f845e090e4258250845f02744118c79045e005c4eb422f813a208c63c826d0c5a28bc5218dad070a0214146838312fa090c463896507de0ec411742518c5a1b02121c26d0c5a1ad42f289f50d82212c5178e6f071e1004099878513c108be517882316ba31e420081a312f9059e33783f906ae314c64a413b8486387c09d832b045e02ca0a5c5b50ba104462da814b0b2617441028196815f1794057409d80ba235402988bd013a04441f788bb06ce0f4c64a800511a6233c1278167116a18cc5cb41b58a7202e42ec416780ba235402988bd013a325400288cf049e234c08883ef11760d9c1e9843d0f2a1e6c42f8a1f02ce0dcc461416780a622f41ae86c90a7218fc04f86a90cb619c45e985d90abe174c12888b88183059c060411180ba235402988bd013a325400286d70cb6233c12788c911a6044429c803f1185044604e86d70cd2234c02e88d500a622f464a8005119e093c7348edd0cb604445e9882114aa06d40c08e53116906d612788b906ca2aa421e86ff01ee22ec03f88b28223027436b866911a6232402e88d500a622f464a8005119e093c7348edd0cb60444076835d03020a242ec84750ba6079c01f859101761124461892109c21df2088c09d0dae19a446988c900ba235402988bd192a0014467824f1cd23b7432d88b50c6600fc46180b90bb2174c165856107ce0f6c33c88b311761e8423c84250761027646981b511920a64459809d00ba235402988bd1916044428e82070c4602e44678c3d1a92230a088c8c911a60a644598595022222d43168dcd1196322c0da809d0cc6017446a8053117a1b4c4678c3d0d76230c2bb87e10cf21a9c33886570cfe1f0423a847907620e5433685731176127c2e3829f999a2e6a088c2991166322c469809d0cc623242ca805d11aa014c45e835d013e230c46784890aae285c08841b591a614e446188c9053222cc2ca88cf19161224318808d9502155a02ec08d00ba02745a885a71a590176467805d0cb619a43358663000a3b7429b840b0bca234c312824f189d02be53881d710310176467808d0db21b5c07388c907a6234c31281b50a72230c02e88b9012a02bc0028857193e295450288b2836b233c04680e711a6189436b86d90d560a8c373859d0369023636c8623053e0234331867d1cd2196469686fb064a167415180bb0dce1e4a046c29f11a6188c150840b0df21bf434b86850d1e1a5436b85d311920f4c02186c1011a22cc42b88b914aa2812150c29f11a6188c36c85ab0a6a14dc2ce88cb1dba19a436b88c90a820a8402586970546027c38988c285470f4c46488d3187a2e5c057836705de22ec08a83f511650a8629786fb0d4e1f0c232868b063e1b9c2e683630b02131406a8d62853f234c3118595053222cc464809d014a373446541b58ba61a2c37e40af91aa06d405788c2836b2ddc0618c5f116902be46a85390a521b0431288ce813b13a414f408d886210ec45d808d051a027c012805d1185023645e83d506ce22d461e819f11a50176467805d0912232202ec4b1015e00f431586d910de22fc46486bb16ee30f4129823f0492213442a8227142e2a2c3b788cb1a76027437980650e1e02f43f2873100ba12fc046852c815f18e445d804b09622a9445e828b0956233c0da8631116a1b040578856853f147c76e428b8a6a102a141c6630cd2146a019c415145e1eb443a830f006509e64f089e5128e3044486420b8a72082a139c657079509c628f851d09d23b5a12bc5390afa176411e858d00290956099815884a316ac20c86f4849b0d5c1fc866b01a611c211ec5390ba908ee2ec86ab0ba6158433c423990be1d043ec87190be21bd440684e30ab616c2112c017119d0886465801713a5084e28f829911d108362ce801484171c4400a420990961af2101c36d08322c62100c2f1000907fe3d286f483c710843a987551b31075e25087f3104618bc78d41cb86ae00120e2c6870df901e6055820103ca01e20dec31f0df506ce1f5843e835728d4002417f875605fc3828433069211c20cfc62d172d065629c80b904e5061e1fc800482ff11cc23c84350de104666a7874e808b011412881c2808b) (q (ReplayFast.packedGroup 6 0x3ad400288df002e014c47b88f111ea034c260884d142e00341f083d3055209b436b80550b2a114c47286bb09120dd42ab40d3801a0f4c00288df002e22cc06988db1d6a014c1f088f7055210ec02a81550dae0f3405581411695034e47a88d70982212c5178c1f11ea0214338800511be100420786fb11ed003606988f5001a130442b8a5506ca23c451e80ef055203f6136809e81df23d44788625000a237c260813f11ee005c459887311ca00f411384dd11d9034e47a800d11ae18b444a8dd4801b23d400288df0982213450b885714aa212c3f9813f11ee236c00b88b311c221cc00688d70c5a034c472803d03f223b42a08c990e26075c5ee81d10d6a17b4593837a81a7001446f813f11ee110c00b88b30afa140447680470a82034c07780bb180e14ec28b8c570b9903be22086890dfa14dc10988e90a221732069c71108823802006c00511be04fc46d8017116600342ac80470122001446f80171166236c006854111ea23dc260884d142e212c3f988e110e6239464c8f510e26075c5ee81d10bda17ac59381b081032c84476400591ea23844788625000a0ed41f7808103ee0bdc1ae88b311b60d242608411109608cc11f8253049e28bc17d82a905ca0d440d9824306a6306c4744081800a0fbc47a88f111ae225435d84c111ca21345458bd30cb61b5c040851f07de23d4260884d15162f4c32d86d718360a8c42b878311ae23a429c876704e60b4435380bb066207745ac861311b5020647a84c1109628bc2008425183e236a035c4e911d1001647a88f10c4a237400288d700d622cc04083a506ce1044119824f049a0802040c8dd11e223d4260885714aa020421e82e4810323d4260885714aa23c446e8081087a0aa2040c59511ea0014260884d142e23c403588b311ae0d74040810f0aae302c24488ed11ca114c2d4408191ea23c4002806b1166236c260884d142e165407e88dd109628bc361885714aa1eb41b688d706ba179431288e110e623dc36488c7149609bc2a186c906da042c2088f39087a288c11983d3078a0af4156406b91ae0d7446e88f500060eac260885714aa10f415482e5030e0bcc0bf8479184e1e2406982b904b22eea002c8dd11ea23c4312806b11ee001446d808506da1304338884b145e02045ae400591ba03bc6608ebd05ca00142c688e880d7237447a88f10c4a01ac46d824901de0b5404e8367082103be478824901de23d21a8c2c711ea237417b88db03ee22cc26088570e56295422588e110e60b840f4810f1e72094c0ab83e902561ec216ac3a7030e0804382842d05aa11c219bc3371e7107ce2e685d30b6a16020f5c9f513f627743b5891706a205a447b81f3130607c40f489a303d6060423f895108020d941ab859509d2147c6d78e09040e18945c9805686af0d440b488f713f627743b5891703e6260c0f481eb08fe10040c0895105ca0f9c0f789cd1a8107ae4fd89dd0ed6245c1a8816911ee07cc4c1835d03d20f4c1f781ef12d626dc104809f0c4a1b542af8d4103d6254207cc12d01f2055a1a8c9fb06a20f4c0b488f707c60f9c1ee898303960aa4172896b13ea06cc4ee876b122e0d4c04f84e9136e3824244831105f608cc0e1435389da142461c8f030d550d464fd89dd06a21dac48b435193ba005c4c189fb13ea07bc4db8353141221343608625005a157c1a889e686a727ec4fa81ef136e18fc29c8b53049e0b6a1a8c37712a10d3e01e82888693112c1b2831917ee0b221a3c33d0432192203cc2170cf21a8403c8014868b135426680671c15044e46180171355032629b875c815f189c24485e509420b7c0eb80af0a0a1f3c0648113096d006e2a0801a868704cc658432b80260caa01bc0370a1904062a281010aa10d0649c8945002e22e2112c22513ad0436248810d170d0cae008800906550cce34b868f05590cae320884085bf15042f2848903ae35aa112c22512f9059e2448462800b059c002424d849a0012010c2df004101de16f8076863f314c002431b8f86001218bc7cd000907b616f81ec81a7034c00241ad85be06b2188c4af00090c2e2aa8004836706cc002430985be1032181c2df1cd90c0616f836a85ff38e400242fd993e001217dce4900090be616f8ad885eb0b7c18d42f3977e0012178c2df1ab50bb616f8cac85d70b7c61042e5992a0012171c46f00090b8660c800485bb19ec00242db9506001216cc2eb00090b5e1a3800485ab0d14002409b85be026a166c2cd00090b4e1fe8004858f0d3c002409985be026204bc2df012d0b1616f82d685770b7c16a42b985fe0012047c08f0009096e16f825a84bf0b7c12f42b785be0b6a156c2fb00090aae1818004855319ac00242a587e6001212cc25900090a861a8800484db0d4c002407f8b4201fa121c4010fb60cf211ac5e500f9088e3d68a2f0d9210644638b070406138c1878223027217cc327823883d71504084836d07ba0064240880903e207ac20a8c7d0e7108be0848a2a841328dc6a741ff90421fc408a858883a7074c15241e1801a243456888fc835724e400688fe81bb100c5784085845e06ac2bc826d0c5a0d9404280dd03fe1c0c06c853503c22d74200878483ff25f40ff8a2f048507fe117821706ca06ac2bc826d071e2d740938401010e11d433c834d0b46082c01e856e810f0f4c1fc80870009) (ReplayFast.packedGroup 6 0x40e2ed84b10b3a198c0818e6907a6196437d81c9064a02ec29f8ecf0d4e0c6c37382bb019a00bc13c41038cc6176c4f2859d0b2a169c14c86a7063600043738679121a25e41f281150f3e317a071c4e90a3e3aaa06cc6690a3e1a9c30d81bd0ce9034e01e8574805300a44c040d191f6241448a891111fe0f8405040cf8cf21e62064c6b30be6154a020c3e7049e033c47f813f007e0b2c00289050c46189402080e70a72102c5a686690191033e43b890107ce04540ce824f019e22d42f78b53059624143ca879d0c4618943f987ef072200140da8539005a14744868541150a302c24885f30b2a138c2e985870b560fbc63b8b2109ca192447d8127043e19b42e282c4819f21dc48083e7022a067412780cf06fe031c3ce879b000a1fbc50f813517a60e4448240cf86ce0d942c388fb07de0f62063c3e7049e0dfc063879d0fde033c001857d047a1dd42ca8c0b1219033e1bf879d0fde2e5c31186250afa08f429c802d04ae16543ee8c0b04f1031e12783e706fe1e743f787950056031c0678c1d00ea24fa067c631120a15e44d681f70a822a144ac85f309c5031e00183d9120a0f4c31880748057093c1f3802b120a18c4050807511f61ad41b3816703c100ae1f3824f000600ac49f863100ea07dc18c407589120dfc22c879d0d661fbc718402b86ba0eac1f3819d049e307455486230f2a085c3cc8a2f080221d44c88263024e384415981730246003c12f400d800a00ac08a800d00c7128c50580fe801b04fc08a806311fe01d407f879d14121fbc42686c10c4a00342be829b1dde25e2031c24f12e218c46a4402b800a04fc0158a09109a018c618897080c7000414c81f4805700ac002400d8af601d431f83f7037e003403184d28057000409f8153053207d44b886310d821224318888712da093c4268855142e2a2c3b78d3b086e00ac5c385ff0cb6045c35a85e90dae1c3c1e987310142290477c893911fe127c30a4081822a03fa02ac5cd1c7a0052002c9fb00aa27d44ee8169000204540408917094a001205fc4e9029501961f08064814318c404a4081800a0d944fa8169000203644c1821707560d7423c847707a6061c2008a3d0f2a28bc44681270ee626dc3188c1c80cb0f9c0108000800b001448b895100ca260c001805480cb00144a880d9004900164a889fb01b2260c032800512d60d9c16a88d513ea27741248633082100164fd80d913060194002805480cb01544ee808100ca260c12083a700020fec74386d701c627ec32d89b7007e27d2040c9fb13ba1da4035c115146e02da032c0d913f501560f588d48083189402540338c46189429f804b0d51008e1a381a280030004475400d819e01d408e84a90db9001610b82e28003001447a80010982215c52a800d11b6008c46f83ef08ba235c1ec88b3021e23c444a80408047000400688db000a04fc31c88f6801b0014478803311ee04fc46f802311da000400688f50c6613044268a8b10ae1e0c52a884b10be28bc1da88e110e60d943a48ba51aea043c08188b300aa100420f842100ca2ec40f18265144a1ebc1f4833b04ba07f447281bf095215ec2b68293054501961248389027a207414b8751018e1cfa02ac875111a09941348a250e2e1ebc41b875107d204f469c81d30cee1bd435686c7197e197c3b24033804623b4002828a80470014478800d11ea130442b8a5510961fcc517800111c2008c47b83f10816100434185ab017a2c8409c83651aea1d62006c8f1001a235c47a84c110ae2954002818b027e23dc15480c2801b235c00088df03ee235c46f8001001a0d941f788f50982215c3958a55076a238443988b30a42043c1be835d08ea23c40f4824f02ae0fa409583ec801b0d9400083ef11ea130442b8a55109628bc0028401067a21d4446835b04c6049c006837d046603b447882b5049e034415482aa801b03dc087832311650006478800d11ba23d40008187017e1302000c8dd06ce0f4c00288f511c221cc46f864b002e04fc45988f70982212c42b8a5509fa35d45968f4b11ae08cc11f806500021d843bc803300aa236a019c7ad145e0d9c201838b04ea0284019830f03061b341de400d91ba001447a88f106ce003446f8017027e22cc47b84c11096215c5178a5509fa10f459688d70466015446d84030716098c1e84055826e0ea4765853305420ac2006c8dd11e2001447a84c110ae295421e800d11ae0b1c17282a9040e0c7c035400d86ce23d4260885714aa35d421e884b145e23844398633049210441bc837d1166040c02a8a25001a020447b8b07021502063eb808111b5015647a8633109a2a2c4258cd101a61b2446d87d711ed003647a83670982212c124884d151618cc42b8a5506fa15340778103082222cc6ba843d00aa0034085c2d511b5015645988f50c6613044268a8b10961eb451788f700aa1f5c5b488da81df1b2c460405591c221cc07780548103001421588f50982212c3f98a2f10e60e3420084170dfa02f42d586070101015647088730f0e342c02a40ef8d5a1b3420485fe81a72134545884b19a209941db852280ab001447b88e110e6289438d80bd0d020fc2006c8f50982212c5178b6904922134545863306ce215c52a837d0a9a040c2088d75087a1eb447088730d92138c0118b0719a2179c3c387171a16359a002c005001a))))) (q (q (q (ReplayFast.packedGroup 6 0x3b5a022c0890b9a14d42c04033802e0a3400385390a52011c3e0808b006621743e589db014638ac172862d0d8201945fa83ef10ae29541c040338a72005c02387c1011614a414a805d051a112c00386d9006601141b086ab0c46132c072804904960b9436b83d307de0fec07880010e0e0424435886d00a213ec034899f115627cc4f2896918e615041b38795020a03bc2cb871880d31b0442b8a5502310146004809a8093005c00380890b2a147c10980e3045e3212022c0170f82022c14680070d0202ec2ce844301120ec428f81a3190a021c65b4033802e14e402380330089011e1a68c4a808b02ec3e0820c8067005c14a8539000e02b41b0821900921aac04585950a3e084c0718623003f373464240178066011400f851f0a5e186c36b805101b2036c0ed867507a614d4338804b0e2202ec355804700ba08940348835076601f40528017011d029636c80370276032a03ec8ff002e242a034c623044a02942f286d900d22604443897702ee25e2034c22100fa061200fc0d1008a00cc0038ca3190a004c0048011065621742418641090a03542d585350b3a3aac76b80af1d2218c400f8068815f14e406d8e1680d3001c02280d110ba32140048013002201a4360884d1516215c52a86d707a63b5c242830509f21d7474882490912371a034c007008a034464280d50a6a16742d38103060a039c02580691dae1d7431186a70636098c19880ae8207001c068803319460cac00880130012120c24280d50b3a169c02280db1c2e3a442ca885d0a6a044c75540db8d0a06f435340d580a21654205800701a2321442e8009002600442428ca3065600cc37c856d0d0a038c105810b1d210146019805081a300cc0684045808a00cc0688dec808b0354154824f008a196c06a86251b5503563348033000e3b5c068c53709d201462e880e10ab901161548669000e102c14585371a2a37b4653801300120044242828500d2188431180d08067001c01985350a6e014433482a91a2a37b4653801300120044755832b090a15f474884470c620114310806901a31d741318339015f09143c040518066092c2df85350dae0f4c028805d0b020894294808f002e00dc4ed83f5054a1894000824f0d82041c576408f930225dc312810f0d820bbc124824f062e23fa028c0330a6a092c028830501ce188c03482630b3a16fc025831b0d4e0cc404783f10afa1b5c1e9824f015e276c4da891509120a5c24a877e815f2e5c3c0836701a210ec47e408f93e624445fa878080a315f4019824b0dae14d42d58051054a023c05789f313ae26c42a08712815f00cc29a824b0afa1b5c02882a5011e0f4c2d580af13b626ac315824f0e261adc5cb40af806614d4125857d0dae0144152808f07ea00040a985ab003e26d4312824f022a0ba2047c9e506be2782028c57d0066092c36b83d30b7e172c29b859d0a6a001c01b805113ca27844d68eab02062584315868506ce2e5c05d8249049e023c48682dd17c5014601b857d006616ac2a0805113e61c4c4d84051806e00cc2be815304961b5c1e985ab003e26d44ac89710c4a0d9c5cb86c1049e215c1698a551622000200fc47b09423c6c3fa8125151602bc00f82a68067001c20580330a5e14fc29c85bb038a01442bc86470dfa1be433886850176077c2c98c851d5608d476b40578bca189c24487d0808b32140228ed680a3014433886f880a300cc2dd840b0a7200f4297800700a226044be8ca312e2179403e830712f1014620580330a7200f42dd852f000e0cac18380330b7616e414740338dfa001c06d80ad006603542e981e9042a010c4bb800100ba2604205897d0c4a17944b680bd0802042408b843b06821b044258857145e208c395815702ba04cc08189790ce215dc3058971070e014402b4117800201744c0840b12fa189410489528067036c20580070066005c04e857d0af2085432385d30116165428f80e302273214085c62b05be3b5a019c0db000e00cc10a87cb0ba500ce06d8007021600dc4ed87cb0876174c36b8945044a1a2c1e982a500660252085c0db015a102c003865b0cd20aa4195808b008600041f280370876276c4a2800b0449036e34180370816001c0858017013a15f42bc864701b61654274851f0426038c642862b1b99042e00380d501b715742e940d589d2147c65140078cfa001c37c40a5822625c2022c489008900de4ed805b12ed001e331867d0cb2167433e866302161a9c37387df063602940038069050e071c70f82ba800f035414c80010496165433e866302161a9c2ce87df0176036c33a86e70cf22d44311831b014a1b6402380cd099e00dc28680070576387c1d6817900ba089408b80650196242a08bc103002e08bc4c040d58cfa198c08586a70b3a1f7c05d80d50cea1b9c33c831b16a2029473486590df6072418484450c96003c003802f052203340db81f50241042e2ce86630a7e129c05d41038bb6042c4d681030df1042e2ed89e50a72042c3318b510a521a9c311863f008e0cc44f0890d0bca1be42ce831b0cf20bb44bc82210afa0a74360410b8a72176c071810b011205444bc857d0441042e29c85db0b3a14dc755866901b21a9c2be8679044225e2081c5370b3a176c4f284b10956040c75586690a5e278435186a7063618c419886e7049e24340668f0f0c3d) (ReplayFast.packedGroup 6 0x11c23a84791c8a018c038809d07b20224036844903ce082c2558095011e022c4a240958cc60874143848a811f02140668c28811737344a340898b7615f435386ab019a05b2038c153076210940344063808a198c36b804708f211d4200804b0b2a083c0008007000a018c04e83b10d1a0e54212853f0d4e1aac338816d019a11342bb85ab0ae6127c03889d7053e0462038c1090d82212c426885f142e2ea437a40638cc61b5c02384751c8a083c0038070808b01d41078001039601ac331820f00021b5c2ca8075008a02741ec81cb13ae01946088944808b072c0a9804513ae322c03140758096083c00086631222242c03a81cb17ea02241ec805180a20272044cc1d11f501d6331804b12161b5c2ca820f0002001c023847508f239146e6890d00ba0274038c3d90af201b472f844880db011c23a833d085214fc35386ab02da195c6f780cd079e01c40d7817080bb054c1048bf90761012e33186d7041e00041ae82070302009404e804708ea012c36089451316275c425885719160d945178a550232357c121404b86ba198c36b804708f211d4012809d0b2a083c00086c110ae295402586a70d56195c15780450665012e29f833d0231011e3e085bd1a69009610b8c12803f005c33189db022a22ac00f896907de27cc36b8595004a2c346b987a30efe011c0a983d9129e0d945d28daf14aa07fc4da81cf009314e405c851c808f198c1f786d70b2a276c08a8023004a2c346b9877f0eae0a3416887c113e6190c04e866d076236340948d0f0cae0b3421289b5091e03fc23a85390f3a0cc433c86a30fde0a5c0e080b9099209ac0d0402587de198c16887c100461b5c2ca89f313b6267c2258025122a253c1038a6d006611fc1b2809d136a36bc24482430f52155a00fc0170cc6276c3218007000a0f7400f809d13e6011c1198249049e00940c381cb129e0ab468382bd0f2a1eb41014047800e001404e83dd06ce0454455899f08960dfc03a87950f3a1e6c4da87ad10be1d6c3f78a1f0b162e1c24787190e9621b438481cd06261cec0198d0f122900ce1ae809e803f27cc00b89db022a085c321801f05ca061c0e582d50b2a11e423a894f0756100450d8105122a29542a08b0d03fe3d544f283f71369007e1b389db022a22ac4cf824f06fe01d43ca879d0f3626d43f78a1f0a7215f411e858b170e16543ee848f092204042a889150e8228943af8541058208a44f282670059005e00b8ded190a147c0518e2b05ca0f4c1f7800113e625a41278367003e08f44da89db022a01d200fc51f13e6028c1f7896906ce0b941278e2b00020f4c27d88ab133e001c002809d020e0dfc3ca879d0f361eb43ad87ef143e007c4ed810d0b16017c3a58419083610744a7873b1a1e009200fc5e70cba17f200bc01f0066005c02382e50a3e084c3e58ed7022a0924028809d074e129465b4047802e011c1e983e704261b5a023c0330482005c023804b00a2012404e40518d82043c177404b889600843e586d707de0592024c01f074e005c3608b9705de04541a4404780660904333401f8066005c00f80a31c560f4c1f78001007e147c172852f000e085c30d85d30af2172406281e51ca20bac18c8b96803f00cc00b801f05ca1b5c76b83d307de09143338354803f011c10b87cb04260a640048013002212140918115003e15e45c6817302f232dc093814717fe033c1e9817c808f1f2c10985950066027408486c110ae213452a8a170aa21adc1288d730412008c6bd40338066147c00b8e2b0002028c1f783d305ca14bc02388fd17ea199a023c00706ba1aac35380ed00da00fc1d58798807f01a404e40338eba0d7400b809f1d2200cc01f809d16ee215c4268a55142e011c1f783fb06aa353c000404786ba027c74886d70b2a084c3e58ed702122e0a01fc21700060eac2fb885d196e11e40008b7707a607ea019c35d002e004c0048011090a03b430a8ed70d561a9465b853f03361f0401f8033075617dc23c8001183a061a01fc233049e0b940c3829917760aaa019c09d06ca104442e40178552329c00b809d006600fc72e824f06ca014404a403f8cd200240098011090a329c154865b0c2a1d74122805c8067329c154865b049e36aa00bc669088e004c00480110906121465382a90cb6093c01f8dab1d2214e405c857d0999001e00380170066196c33482a9008e012c2ce85370cf237b46538049049e021c04e8217047a1d0c7488e5d014200fc0324087849e01761658d2b00a31044032404b808e005c04481a50df901263348ca70c6218941c88e90808f1b3c019404582120f9c1b740338092005c0198217000e022c02285950a3e084c3e58c85002600240088485022a13740718c0b008e285c3ae884d0d8218b425e4047802200240098c85000605fc0618cb7030e3b5c1868c1c808b005c0238033011208f42ce867901761a9c355804b0dee2d040664033802e01740198049008e1f0402880890dae01142ce83ef07f619e400086ab013e188c48a820911f9014602e8049002e011c3e0808b0066001c28f82130f963214009800900221d741ae809f01863b5c748830d0d76082412782e102b5012602480168067005c01980498a7e1a0437e859d0a61007e2ca84e904261f2c00f80e2806700cc02e8017000e011c3e0808b008a147c3e58e911b1a)) (q (ReplayFast.packedGroup 6 0xbc13686d7000201f41528633006e1b0409f810910ae29543964017800e001400484e9002601140a980290092005c36b865b0d261a7c34e81f30b9a174c2bb856100be1b9c09f804b9ce6021a00bc007000a00242748013008a0124198802907a6005c4bb81ef12e2005429c811b0dcd005e0028703027e016c1fa8016808b02740248007000a00a400484e90026014c4bb800d055200bc13682dd0dae158415285d30ba2011429c86a10d3215e43ea4049800e0014014800909d2012436b82a9002601b4025809c80db00242748049000e001400986d70d3a1a4c154865b03d20cc4014806d0b6a164c375834b063a01f4729809280db004c02f870307c22be202fc15312ee25e412780870c4a18cc04988ff04c604dc1a183408093001c00280290092054c38882d700a3004c025c053001a25da024c00909d2001c002809d009207540ed8592809300a406f86e705ba086c1fa81ed002b25f447f83010946282c25d4009800e001400482830012001c0028015003d005e1278ac1000100560048007000a04fc02487770dae0f4c28d852f0052004c00a804b11fe03b416d86ab002e093c00683310dce0c5404e8971021e12ec3ce879b0fde1e2c0288a8512f206fc2bb85a30ad9014624385f519221462025c009000e001402487770dae0f4c00980290c66128c124804b05de2e5c01782a50a4d012600380050012004c00a80290092007c09f8971062a017c36b83d300a203b402588ff06220924333895280bf001c002800900520054024801f027e25c4009831502da0a64025831106163ad44a988ff06ce3032028c009000e001400a8049003e04fc0098971062a05b410e80290d4a012c16c4015802a001c00280090052017c33180130c4a01ac36b82990002014402f86630012005403586d7053203f402282cd05fe06640c88df105ba0ab2022ceb5008901ae1e9806301fa0a940224063800e001401480130c4a012c4bb80370e06014c1fa80eb02a61bba02fc0150a72001c00280090052146c3bb86690dae0c841e986230c7e004c02282a507ea0004028c04b12ee1c0c029810701d5012e0028017002501160038005002600a401b813f12a623fc1b38249033d005600380050012005428d8669003e00240038005002a146c334852f0642033414680291ea204fc009804512e10056003800500523d443318013003e04fc00a8971019a0a34022c007000a00a42448017005e000408a80450dae16540464045822a12241e982a500da254c364820906ce027442181aa805f0a6417e401f805225dc01b88971316014c07480011d12271200ac007000a004c0148f51007a04fc4b88489002a23fc12481c2802b001c00280290cc6005400b82da802b001c00280290cc60054352826d002f00341278050802b14fc2958007000a00a424485e50cc619c433f8d77017612844bc85a3002a165414c85bb000215bc0a3809d0212023200ac6d707a615b42bc81ef0139004e4be813f13ad002600a8623001237b4009835d00661aac4da852f190a3ca41034013801237b400a8623000e245400989f30c6a26d429c81b5009200b435589db190a279433c851f014608f42e980c507a611a404e85ab03ca0cdc1ce894e802718a44f94009802a00240088009002a004c28f80170c6618c43ae80491209005e3118271122214e47534013801200547398623000e004c17389110dae3a9c1e98539036a0124016823d0ba61aac76b80c513c202742d585c903ca11a419b839d1295004e00480151ce6188c00386330c62241429c81b5009200b411e85d30eba0314486809d0b5617240f2866901461aac1e98469073a0cdc47d40118c4a18b44884009802a188c00b8207003e19a46538447002600240088483090a0aa431887fd032a185429c80911d563974268809d009e009e1278365021e0df45288254803f005c103835d002a188c01986ab0a5e3b5c3188e90802f0054315862505ce00cc4d84015802e083c000801f002a027402283ef041e01a40004015802e083c000801f008a061c1f783d3000e00143318015043a081c15e8049004e14fc19f804b005e0002025c93f11f60c6419a402f97ea0e043ca87ad04061d3a013c207008a061c331804902da08741f783d30a3a1a9c234834d00f20aec2bc802f06322fd45cb4015842e005c1078001003e01140c383ef07a6198c2768007000a012c2bc805f0a721f8400a86790d4e19fc05d8987004e026a02fc001007a01ac02f844f127e177c18c833500c501b608a81611435017e32188971316257c4d58367128a10644eb85e5001610f432f87950f361eb450f8e3700bd01ae1d38149028605cc6f981228097005c1078001003e01140c383ef07a6012c001806d00e201ac4d584c312bd01ae00b820f0002007c025804507de061c001806b00d901c61d38003042e083c00385390afa015405a8145045605cc6f98b37016501b60038005041e000448588fd022a0d9c0638910809701140c383ef07a6083c0008007000a011c0258945022a0c64031c0c71295012e0038005041e000402283d307de061c023804b022a0c641e4404b8cc6242c01989ab0142275a023c0470096257c5f9898d18dd012e0428115016e090456187950dc212ca023c28d0632378c5cb4045841e000433180070dae16540258075008a) (ReplayFast.packedGroup 6 0x9ec15a40298c7e1504099894b0102021c3ca879d00e21fcc3f780bb1af22dec0398460804f274c0998944803f196c00a80010006027400484e9001a0b94010801f051e06d400883e717ea28dc5a9401f800e0014001809d001213a400682e50cb6008425880150002160c2d5801f07de00944518997002e278448889650232107420d808304121e5419d80110fe632346bc4025804a18cc02040258d82215c52a80808043012c4eb401f8012164400184e9001a0ec413085610cf216ac32d80150002001c002809d05ca160c00f801712ca10041048475002206d200fc003013a00242748591001a0ec413085610cf216ac29c8015023e0004172801f093e00843e081b500e20092010c25b09ee11d417a868d072a0e4c07a823109e6019c07280a701ae188c05c8e5300b9005600380050006027400484e9001a0b94225858309d60fec10880210dae196c00985390b9a174c2bb85ab0ac2164433c8015037206ec23a80a7035a10046138181002e007c24f80d70c4602e4012cbf51b55007e127801f0c6634ac208401f91fa24341ed847d1a0d005e04e89971cee27842a089650d920f6c1b38d0717ea1e543ce8b970f5a1fcc3f7801102ea2c645908cf7057e0b0c098823880270024274800d07f6084400f86d700060b94275800703e614fc34f801508ea16440c78189031a1a341478449029e0ec41a7857480070024274800d05ca112c10b823d002e15e42558003033a0fec01086d707b20b2400f865b075605ac0dc85910312167c33c852b0d361a4423a804d0802004c7a886c1109621345178a8b004a307c48840259ca629c4482401393e627944da84a100ad000e00b8579001213a4006823d05ca000400980030001007e006800909d21b5c23c86790d3e046a00dc00d07de008a001c00909d2003411e82e5000e00141f38003049e006c0ad8367172e3a9c31889ab022a031a00dc24f07ce0fbc0fb86d70cb60b2c7398ea70081000e00484e9001a0b941f38007002e15e411e8583000a275c4d889e1000625941f781f707b224444a583650669000e2a08115132e0f9c1b3810506f60cd42cc87950f3a282448887ef109a000c5428b770d82088c4a54017801213a4006823d042e0b942758007000a02fc2e685d1095614fc2b085910cf202ec00a80010026006c36b80250a4a11d434d833d065201647a883e7002e011c488401b801213a400682e5042e08f405f85d10ac213ac2e6853f0b2200540008013017616ac25583d307de005c4eb89b112ca27841b38541066a1c4c488819b04fe101a00bc001049e0e04504884d002e30c44d54017822a128c015401393e627944da801313b500561fd81bb0e42025a009c115149e0202007c96513c21cbc4a5400d801e00242748007000a00a4009801512ee24e400b800d055200bc36b806b00020f4c4b88a05062a28da00bc00f000e00140048029002a24e44bb88870026005c04e83af021e129447f801f12f204cc00d897100d618fc154824f004e3814658401f800e001400484e90052003c00a893906ca25dc2da805f0b263bfc17e817b12a61b241ed8d0701ba31aa00ac70300a604fc02d8153128a103c22b83b9000208842da8efe801f00240038005005200d400f8013001e014c09f805b142a054c44b898b10ae16040748a5500d6000415483f500fe03dc263400f800e00140098035005225dc4bc8541001e0aa4017806b000225c408a8036801f00d44bb8007000a00242748013003e00a400b84eb001a02742c080150a72196c043862300e2189431988ff026e00e42b085910b9602ec11b877d0062097c04d800f0da204841814039800e001400484e9002600a44bb800d013a00d44bc80150cb6021c3198625002e007c2c0853900e2188c258810f049e1504443896d051e07a4022804300020f9c0408b9d0f2a1e745048a55009e1fcc3ad87ef109a03e454280c90d7e121c24884d1093e35e401c86db03b21ae405d8369017a03ca01cc1a709dd007e0288007000a00a400484e90026007c15486d700d601b200fc05102a600d400380050052002427480150cb600e429c85cf0b9a16ac2b080750002086c00f87c912ed007e32d8039002604fc4bc8081010e1e5431187f31b220d1200ac035000e0014014800909d21b5c03580630956007c30a813f002901d60048561000e00140098051006a00a400b80390a720154021808700e3188c31285d68073004c01c89ab0c62021a01cc013027e00e44b84051800e0014014800909d20274038805105f901c604e8035000e0014014800100e201ac154805180a20012035c539002e002427486d700d602e43554071800a00a4009805312ee25e44b881150a8200de18a8489092d00d600485b5006a02740a485790ae100d600484e90b6a164c00380050052017c17e818f00e215dc01a8013006e0f4c17c86d712e2196c01c4071801213a42da85930ba2173c2b68043035214e401e819b05021b5c34d809280bf054c00484e90b6a164c03885d103aa017a038c007000a00242748013000200a42bb807105521b5c036c01f07a601b2038c3e7006b15dc0028013005200d432d801f00db04fc0f7897080bf1744070821a806b0014009824f0bde00d44b840498aea389c0a68196808b37e42c94017800e0014014800909d2011400980170552))) (q (q (ReplayFast.packedGroup 5 0xac1e98026805f3d4401f402b88ea077c224832901a6024a014c3ef0459009600a800909d613a400682e5003a14fc04c85b50b26002c24c8003023e00941f781930ca60bdc05d82cf04b601ec01d86de804b0074006801f0d3e196c00484e900060274005801500020b940888797074a006c7538e730082244200fc01d0a7e002427485b50b26002c00a80010006027400682e50dae0f4c1f7801f007a009401481110d1a15a41d1839d04f609dc23486a4805301a47538bf5063224441b98904804b002c0018015001216d42748593001a1b5c1f7801f007a0f4c00e853f02f600040038005013a0094533827b051202ec65981dd0746009e034811906321e543d6802712ca252c3648afe804f056c31886c914b60efa00fc01f0ae90096076803d089a007e0248864803b007c00e800d00160024274800303e607a42da801500020274172801b01da041c36088570e56055c093844c803f0074006800b001213a400181f30f8216d42c9809d002a000417285d9007a006c71788650ae90076005800909d2000c0f9800d0c463d442ec401b820e1b0442b8a55003602dc485401b87ce091a00bc6ab0d4e03340cd400b801213a429c800b002316d43e2400b801213a40068003013a0054000800b00661b5c1f780110a72003400484e9017208ea005c65b002e009c00540178cb6007429c80150002001c0028003013a0024274800d05ca160c00f801b002206d42e985ab0ac2009433c8b99002d00460088068804f14e4001800909d20034172800706ba18fc2af80c10c32008613e8076803b000c04e800909d2003417289d70042021c312855f00170024274800d0006027400a8001020e0b9400587571412007407f894a803b0024274800d0006027400a8001020e28c41724019928a019450d400b89620024274800d000e0014001809d002a000408382e5003a275c4e9894500ca009c1b2800b01fe04bc00c848116b61e540f886e3083e1fcc209401d8056013c006835d051a14e4258800909d2001c0028003013a0054000810705ca00bc00e894b0102021c3128795036a1fcc2e985ab0ac200a4590401d99a604cc097815703d207c42e985ab18ee1fec3fa87ab142e33c4542801d00c21ce4398841f1e8d00be31f800d0a7229941ae800909d2000c04e80150002041c17284eb128e27841f38c1d140a093c00580710f3a1e6c0da87ef143e174c06485610c0202ec243823709a2026c13d80310ef900ae31f800d0a7229941ae800909d2000c04e80150002041c17284eb02ba05640f485d30b5615840138029128e27841f38c1d001601c405d823700e6029c04d84d10062) (ReplayFast.packedGroup 4 0xbc414785cf0cf20e8c0f4869b0d220ec40268f510d82215c52a872b0032057402783e718462d4a007c00b003a12ac00a80010006027400484e9001a0b9400787c1003e0a240cd804d0c46006a00fc00b002a0004001802e801f00242748017001e1b5c005801d0956000c2c080150002173434d8691005e013200bc00b000600742c0800d000e02ac29f821900a9003e00e8017001612ac001809d002a000400484e9001a003c233828f0ac202ec08c832d0652282442686c10c463d4405440178006003400484e90cf211b42b0828e801f0074001809d00160054000800909d2007c007828f0ac202ec08c8a09109a1b043118f5103361a92007c3d3001a07a43e0846b001e00343e0800909d200740058003073a0e6c022827d0b6e005a00fc3d3003a002c00a80010006027400484e9001a0b9427b801f03d208143e0846b001e00947a88021003500960b1819b05020adc197400f803a001c0028003013a002c00a8001020e00bc08c83190f2a28245da8a2f109a013c00786c1094618c4311815f1209007e005801d0956000c2c0801500020024274800d0b9a0a3c23b869b0d22158405d802f015209fc14083b0803b002c00a8001000e0014001809d001213a400685b50b2605ec00e853f003e1a7c34d8691004a21942b885b90052)) (q (ReplayFast.packedGroup 3 0x16ac4f28541150a2c840968cf7159a03bc3a64001801213a40068003001619cc17289f3049e276c0098081155200044b7894e80270024274800d07de1b5c32d800f0a720b9400589f3049e001c3ca879b0fe6287c0098b2b07de188c314891506ba16b45328619064e1ed2009c00909d200341f786d70cb6003c29c800b13b6000c04e81b5005a174c4f285ab0b2231dc130894e801f0024274800d0006002c33982e513e6093c4ed8013136a000424480ff01621e743cd87ef143e0324300400b8006027400484e9001a0b9427b80150002041c005801d0b0212ac00b800f07de008c19e86d7079a1ed42c88df90326) (q (ReplayFast.packedGroup 2 0xc04e800b133e27cc4ed824f000225a41ed8d070f2a1e6c3d6885f143e00444da800f1b1a0a9c07d806f10d21c240b74011800e0014001809d0016276c00484e9001a0b94000896907b6341c3ce87ef0f2a1b2433989f30b0614e400981b50bca138c2a0801113c9004e25887f306ce22ac2e685d30aee) (ReplayFast.packedGroup 0 0x1c00280090b0613a4006844b05ca)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1862845 : (runProg 6 (evenMask 217) (s1862845,get4 s1862845 0) p1862845).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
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
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3215 := (m.upC 62 0 [63, 60, 30] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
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
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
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
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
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
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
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
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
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
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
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
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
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
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h26 h28 h44 h48 h59 h120 h122 h126 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u90 := (R u26 Z1288 26)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u124 := (R u126 (R u122 (R u121 Z2973 121) 122) 126)
  have u114 := (R u126 (R u122 (R u121 Z2977 121) 122) 126)
  have u106 := (R u126 (R u122 (R u121 Z2978 121) 122) 126)
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1862845 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3743,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z790,Z1553,(R Z2566 u58 58)⟩,⟨⟨Z264,Z3906,Z264,Z264⟩,Z952,(R u37 (R u1 Z1678 1) 37),(R u120 Z2837 120)⟩,⟨⟨Z447,Z3985,Z447,Z447⟩,Z1127,(R u37 Z1910 37),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z609,(R Z4076 u124 124),Z609,Z609⟩,(R (R (R u26 Z1314 26) u28 28) u58 58),(R (R Z2273 u106 106) u124 124),Z3512⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3783,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u1 Z814 1),Z1572,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u7 Z314 7),(R Z3926 u48 48),(R u7 Z314 7),(R u7 Z314 7)⟩,Z999,Z1773,(R u120 Z2904 120)⟩,⟨⟨(R (R Z490 u90 90) u106 106),Z4004,(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,(R u71 Z1165 71),(R u37 (R u7 Z1974 7) 37),Z3331⟩,⟨⟨Z667,(R Z4098 u124 124),Z667,Z667⟩,(R Z1392 u123 123),(R u126 Z2365 126),Z3572⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3830,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u26 Z875 26),Z1597,(R (R Z2697 u114 114) u124 124)⟩,⟨⟨(R u7 Z336 7),Z3947,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1028,Z1849,(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59)⟩,⟨⟨Z522,Z4039,Z522,Z522⟩,(R Z1205 u56 56),(R u57 Z2067 57),Z3388⟩,⟨⟨Z705,(R Z4119 u48 48),Z705,Z705⟩,Z1471,Z2420,Z3620⟩⟩,⟨⟨⟨Z164,Z3881,Z164,Z164⟩,(R (R Z916 u90 90) u114 114),(R Z1631 u28 28),(R (R Z2777 u56 56) u62 62)⟩,⟨⟨(R u71 Z369 71),Z3966,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1086,(R u37 Z1883 37),Z3220⟩,⟨⟨Z577,Z4057,Z577,Z577⟩,(R u120 Z1228 120),(R (R Z2191 u44 44) u59 59),Z3445⟩,⟨⟨(R u71 Z746 71),(R Z4141 u114 114),(R u71 Z746 71),(R u71 Z746 71)⟩,(R u26 Z1511 26),(R Z2486 u128 128),Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3752,(R u65 Z23 65),(R u65 Z23 65)⟩,Z796,Z1557,(R Z2615 u59 59)⟩,⟨⟨Z285,Z3910,Z285,Z285⟩,Z966,Z1726,Z2847⟩,⟨⟨Z453,Z3989,Z453,Z453⟩,(R u7 Z1135 7),(R u101 Z1933 101),(R (R (R Z3290 u48 48) u56 56) u62 62)⟩,⟨⟨Z629,Z4083,Z629,Z629⟩,Z1358,(R u37 Z2291 37),Z3530⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3791,(R u65 Z63 65),(R u65 Z63 65)⟩,Z833,Z1582,Z2651⟩,⟨⟨(R u71 Z319 71),Z3930,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1003,Z1799,(R (R u120 Z2910 120) u128 128)⟩,⟨⟨Z494,(R Z4008 u106 106),Z494,Z494⟩,(R u71 Z1172 71),(R u101 (R u71 Z2000 71) 101),Z3338⟩,⟨⟨Z681,Z4104,Z681,Z681⟩,Z1428,(R u126 Z2375 126),Z3578⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3854,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u26 Z879 26),Z1605,(R u37 Z2710 37)⟩,⟨⟨(R u7 Z341 7),(R Z3951 u106 106),(R u7 Z341 7),(R u7 Z341 7)⟩,Z1053,Z1862,(R u57 Z3118 57)⟩,⟨⟨Z529,(R Z4043 u48 48),Z529,Z529⟩,Z1213,(R u57 Z2080 57),Z3408⟩,⟨⟨(R u7 Z714 7),Z4123,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1487,Z2434,Z3645⟩⟩,⟨⟨⟨Z181,Z3888,Z181,Z181⟩,Z922,Z1643,(R u126 (R u120 Z2793 120) 126)⟩,⟨⟨(R u1 Z398 1),Z3970,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1103,(R u101 Z1890 101),Z3227⟩,⟨⟨Z587,(R Z4062 u124 124),Z587,Z587⟩,(R u57 (R u26 Z1244 26) 57),Z2205,Z3469⟩,⟨⟨Z758,(R (R Z4147 u48 48) u114 114),Z758,Z758⟩,(R Z1524 u62 62),(R u57 Z2497 57),Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3757,(R u65 Z32 65),(R u65 Z32 65)⟩,Z800,Z1562,(R Z2620 u59 59)⟩,⟨⟨Z290,Z3916,Z290,Z290⟩,Z973,Z1732,(R u120 Z2888 120)⟩,⟨⟨(R u26 Z457 26),(R Z3993 u114 114),(R u26 Z457 26),(R u26 Z457 26)⟩,(R u7 Z1143 7),(R u101 Z1938 101),Z3320⟩,⟨⟨Z637,Z4088,Z637,Z637⟩,(R (R Z1366 u28 28) u59 59),(R u101 Z2317 101),Z3547⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3813,(R u65 Z67 65),(R u65 Z67 65)⟩,(R (R Z859 u89 89) u113 113),Z1586,Z2661⟩,⟨⟨(R u71 Z327 71),Z3938,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1017,Z1818,(R u57 Z2925 57)⟩,⟨⟨Z500,Z4012,Z500,Z500⟩,Z1182,(R u120 Z2049 120),Z3352⟩,⟨⟨Z695,(R Z4108 u114 114),Z695,Z695⟩,(R (R Z1444 u90 90) u124 124),(R Z2404 u48 48),Z3603⟩⟩,⟨⟨⟨Z156,Z3861,Z156,Z156⟩,Z883,Z1615,Z2722⟩,⟨⟨(R u71 Z361 71),Z3955,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1064,Z1867,(R u126 (R u122 Z3202 122) 126)⟩,⟨⟨Z541,Z4049,Z541,Z541⟩,Z1220,(R (R Z2140 u44 44) u58 58),Z3427⟩,⟨⟨(R u7 Z723 7),Z4131,(R u7 Z723 7),(R u7 Z723 7)⟩,(R (R Z1499 u89 89) u125 125),Z2468,Z3653⟩⟩,⟨⟨⟨Z185,Z3896,Z185,Z185⟩,Z935,(R Z1654 u128 128),Z2806⟩,⟨⟨(R u65 Z418 65),(R Z3974 u114 114),(R u65 Z418 65),(R u65 Z418 65)⟩,Z1118,(R u101 Z1896 101),(R Z3234 u59 59)⟩,⟨⟨Z594,Z4067,Z594,Z594⟩,(R u57 Z1251 57),(R (R Z2219 u105 105) u123 123),Z3488⟩,⟨⟨Z769,(R Z4153 u114 114),Z769,Z769⟩,Z1534,Z2511,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3775,(R u1 Z36 1),(R u1 Z36 1)⟩,Z804,Z1566,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R Z297 u69 69),(R Z3922 u106 106),(R Z297 u69 69),(R Z297 u69 69)⟩,(R Z994 u28 28),(R (R Z1759 u106 106) u114 114),(R u120 Z2895 120)⟩,⟨⟨Z462,Z4000,Z462,Z462⟩,(R u7 Z1149 7),Z1957,Z3324⟩,⟨⟨(R Z647 u69 69),(R Z4092 u114 114),(R Z647 u69 69),(R Z647 u69 69)⟩,(R Z1388 u89 89),Z2347,Z3566⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3822,(R u65 Z71 65),(R u65 Z71 65)⟩,Z868,Z1591,(R u120 Z2679 120)⟩,⟨⟨(R u71 Z332 71),Z3943,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1021,Z1841,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z512,Z4035,Z512,Z512⟩,Z1193,(R u120 Z2054 120),Z3382⟩,⟨⟨Z701,(R Z4114 u106 106),Z701,Z701⟩,Z1462,Z2412,Z3614⟩⟩,⟨⟨⟨Z160,Z3866,Z160,Z160⟩,Z902,Z1626,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u71 Z365 71),Z3961,(R u71 Z365 71),(R u71 Z365 71)⟩,(R Z1073 u69 69),(R u37 Z1873 37),Z3211⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4053,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,(R u120 Z1224 120),Z2170,Z3434⟩,⟨⟨(R u71 Z739 71),(R Z4135 u106 106),(R u71 Z739 71),(R u71 Z739 71)⟩,Z1503,Z2479,Z3663⟩⟩,⟨⟨⟨Z190,Z3900,Z190,Z190⟩,Z945,(R Z1658 u128 128),(R Z2830 u56 56)⟩,⟨⟨Z441,Z3980,Z441,Z441⟩,Z1123,(R u101 (R Z1904 u69 69) 101),(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨⟨Z598,Z4071,Z598,Z598⟩,(R (R (R u26 Z1310 26) u28 28) u58 58),Z2256,Z3505⟩,⟨⟨(R Z780 u48 48),Z4161,(R Z780 u48 48),(R Z780 u48 48)⟩,(R u126 Z1541 126),Z2560,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3745,(R u65 Z19 65),(R u65 Z19 65)⟩,Z791,Z1554,(R Z2567 u58 58)⟩,⟨⟨Z267,Z3907,Z267,Z267⟩,Z958,(R u101 (R u65 Z1692 65) 101),(R u120 Z2839 120)⟩,⟨⟨(R u26 Z450 26),Z3986,(R u26 Z450 26),(R u26 Z450 26)⟩,Z1128,(R u37 Z1911 37),Z3271⟩,⟨⟨(R Z621 u5 5),Z4078,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1341,Z2276,Z3515⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3784,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u1 Z823 1),Z1579,Z2647⟩,⟨⟨(R u7 Z315 7),(R Z3927 u114 114),(R u7 Z315 7),(R u7 Z315 7)⟩,Z1000,Z1787,(R (R u120 Z2906 120) u128 128)⟩,⟨⟨(R (R Z491 u90 90) u106 106),Z4005,(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,(R u71 Z1167 71),(R u101 (R u71 Z1988 71) 101),Z3333⟩,⟨⟨Z673,Z4101,Z673,Z673⟩,(R (R Z1393 u89 89) u123 123),(R u126 Z2369 126),Z3574⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3833,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z876,Z1598,Z2700⟩,⟨⟨(R u7 Z337 7),Z3948,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1032,Z1852,(R (R (R Z3078 u28 28) u44 44) u58 58)⟩,⟨⟨Z523,Z4040,Z523,Z523⟩,Z1209,(R u57 Z2070 57),Z3390⟩,⟨⟨(R u7 Z707 7),(R Z4120 u114 114),(R u7 Z707 7),(R u7 Z707 7)⟩,Z1472,Z2427,Z3632⟩⟩,⟨⟨⟨Z178,Z3882,Z178,Z178⟩,Z917,(R Z1632 u28 28),(R u126 (R u120 Z2781 120) 126)⟩,⟨⟨(R u71 Z370 71),Z3967,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1097,(R u37 Z1885 37),Z3221⟩,⟨⟨Z578,(R Z4058 u48 48),Z578,Z578⟩,Z1229,(R (R Z2193 u44 44) u59 59),Z3446⟩,⟨⟨(R u71 Z748 71),Z4142,(R u71 Z748 71),(R u71 Z748 71)⟩,(R u26 Z1512 26),(R Z2487 u128 128),Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3753,(R u65 Z25 65),(R u65 Z25 65)⟩,Z797,Z1558,(R Z2616 u59 59)⟩,⟨⟨Z287,Z3913,Z287,Z287⟩,Z969,Z1727,Z2850⟩,⟨⟨(R u26 Z454 26),(R Z3990 u106 106),(R u26 Z454 26),(R u26 Z454 26)⟩,(R u7 Z1137 7),(R u101 Z1934 101),Z3317⟩,⟨⟨Z631,(R Z4085 u106 106),Z631,Z631⟩,(R (R Z1363 u28 28) u59 59),Z2299,Z3531⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3792,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u65 Z840 65),Z1583,Z2655⟩,⟨⟨(R u71 Z320 71),(R Z3933 u124 124),(R u71 Z320 71),(R u71 Z320 71)⟩,Z1005,Z1813,(R (R u120 Z2911 120) u128 128)⟩,⟨⟨Z496,Z4009,Z496,Z496⟩,(R u71 Z1174 71),Z2011,Z3339⟩,⟨⟨Z682,(R Z4105 u106 106),Z682,Z682⟩,Z1437,Z2382,Z3579⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3858,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z880,Z1606,(R u37 Z2712 37)⟩,⟨⟨(R u7 Z342 7),Z3952,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1054,Z1864,(R u57 Z3123 57)⟩,⟨⟨Z535,(R Z4044 u114 114),Z535,Z535⟩,(R u120 Z1215 120),Z2122,Z3412⟩,⟨⟨(R u7 Z716 7),(R Z4126 u124 124),(R u7 Z716 7),(R u7 Z716 7)⟩,(R (R Z1495 u89 89) u125 125),Z2462,Z3649⟩⟩,⟨⟨⟨Z182,Z3889,Z182,Z182⟩,Z924,Z1644,(R u126 (R u120 Z2794 120) 126)⟩,⟨⟨(R u1 Z401 1),(R Z3971 u106 106),(R u1 Z401 1),(R u1 Z401 1)⟩,Z1104,(R u101 Z1891 101),Z3231⟩,⟨⟨Z588,Z4064,Z588,Z588⟩,(R u57 (R u26 Z1245 26) 57),Z2214,Z3472⟩,⟨⟨Z759,(R Z4148 u48 48),Z759,Z759⟩,Z1528,(R u57 Z2499 57),Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3763,(R u65 Z33 65),(R u65 Z33 65)⟩,Z801,Z1563,Z2630⟩,⟨⟨Z293,Z3919,Z293,Z293⟩,Z976,Z1734,(R u120 Z2889 120)⟩,⟨⟨Z458,Z3994,Z458,Z458⟩,(R u7 Z1145 7),(R u101 Z1939 101),Z3321⟩,⟨⟨Z641,(R Z4089 u48 48),Z641,Z641⟩,Z1372,(R (R Z2325 u105 105) u125 125),Z3548⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3816,(R u65 Z68 65),(R u65 Z68 65)⟩,Z864,Z1588,Z2662⟩,⟨⟨(R u71 Z328 71),Z3939,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1018,Z1822,(R u57 Z2926 57)⟩,⟨⟨Z503,(R Z4014 u124 124),Z503,Z503⟩,Z1183,Z2050,Z3353⟩,⟨⟨Z697,Z4109,Z697,Z697⟩,(R (R Z1446 u90 90) u124 124),(R Z2406 u48 48),Z3609⟩⟩,⟨⟨⟨Z157,Z3862,Z157,Z157⟩,(R u26 Z884 26),Z1616,(R u101 Z2729 101)⟩,⟨⟨(R u71 Z362 71),(R Z3957 u124 124),(R u71 Z362 71),(R u71 Z362 71)⟩,Z1067,Z1868,(R u126 (R u122 Z3203 122) 126)⟩,⟨⟨Z546,Z4050,Z546,Z546⟩,(R u120 Z1221 120),(R (R Z2141 u44 44) u58 58),Z3430⟩,⟨⟨(R u7 Z725 7),(R Z4132 u106 106),(R u7 Z725 7),(R u7 Z725 7)⟩,Z1500,Z2470,Z3656⟩⟩,⟨⟨⟨Z186,Z3897,Z186,Z186⟩,Z938,(R Z1655 u128 128),Z2817⟩,⟨⟨(R u65 Z424 65),Z3975,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1119,(R u101 Z1898 101),(R Z3236 u59 59)⟩,⟨⟨Z595,Z4068,Z595,Z595⟩,(R u57 Z1253 57),(R (R Z2220 u105 105) u123 123),Z3500⟩,⟨⟨Z770,(R (R Z4155 u114 114) u124 124),Z770,Z770⟩,(R u126 Z1535 126),Z2544,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3776,(R u1 Z38 1),(R u1 Z38 1)⟩,Z805,Z1568,(R Z2643 u113 113)⟩,⟨⟨(R Z298 u69 69),Z3923,(R Z298 u69 69),(R Z298 u69 69)⟩,(R Z995 u28 28),(R (R Z1762 u106 106) u114 114),(R u120 Z2897 120)⟩,⟨⟨Z467,Z4001,Z467,Z467⟩,(R u71 Z1158 71),(R u37 (R u7 Z1962 7) 37),Z3325⟩,⟨⟨(R Z651 u69 69),Z4093,(R Z651 u69 69),(R Z651 u69 69)⟩,(R (R Z1389 u89 89) u123 123),(R (R Z2353 u48 48) u62 62),Z3568⟩⟩,⟨⟨⟨Z87,Z3823,Z87,Z87⟩,(R u26 Z869 26),Z1592,(R u120 Z2680 120)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3944,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1022,(R Z1842 u44 44),(R (R (R Z3073 u44 44) u58 58) u59 59)⟩,⟨⟨Z514,Z4036,Z514,Z514⟩,Z1194,Z2055,Z3384⟩,⟨⟨Z702,(R Z4115 u106 106),Z702,Z702⟩,Z1468,Z2414,Z3615⟩⟩,⟨⟨⟨Z161,Z3868,Z161,Z161⟩,(R (R Z912 u90 90) u114 114),(R Z1627 u28 28),Z2753⟩,⟨⟨(R u71 Z366 71),Z3963,(R u71 Z366 71),(R u71 Z366 71)⟩,(R Z1074 u69 69),(R u37 Z1874 37),Z3214⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4054,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,Z1225,Z2183,Z3437⟩,⟨⟨(R u71 Z740 71),(R (R Z4137 u106 106) u124 124),(R u71 Z740 71),(R u71 Z740 71)⟩,(R u26 Z1505 26),(R Z2482 u128 128),Z3665⟩⟩,⟨⟨⟨Z192,Z3901,Z192,Z192⟩,Z947,(R u37 (R u1 Z1666 1) 37),(R u120 Z2833 120)⟩,⟨⟨(R u26 Z443 26),Z3982,(R u26 Z443 26),(R u26 Z443 26)⟩,Z1124,Z1905,(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨Z599,(R Z4072 u48 48),Z599,Z599⟩,(R (R (R u26 Z1311 26) u28 28) u58 58),Z2258,Z3506⟩,⟨⟨Z785,(R Z4166 u124 124),Z785,Z785⟩,(R u126 Z1542 126),(R Z2562 u58 58),Z3724⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3746,(R u65 Z21 65),(R u65 Z21 65)⟩,Z794,Z1555,Z2594⟩,⟨⟨(R Z269 u5 5),Z3908,(R Z269 u5 5),(R Z269 u5 5)⟩,Z961,(R u101 (R u65 Z1698 65) 101),(R u120 Z2841 120)⟩,⟨⟨Z451,Z3987,Z451,Z451⟩,Z1129,(R u37 Z1913 37),(R (R (R Z3285 u48 48) u56 56) u62 62)⟩,⟨⟨(R Z625 u5 5),Z4079,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1353,(R u37 Z2278 37),Z3519⟩⟩,⟨⟨⟨Z61,Z3786,Z61,Z61⟩,(R u1 Z827 1),Z1580,Z2649⟩,⟨⟨(R u7 Z316 7),(R Z3928 u114 114),(R u7 Z316 7),(R u7 Z316 7)⟩,Z1001,Z1788,(R (R u120 Z2907 120) u128 128)⟩,⟨⟨(R (R Z492 u90 90) u106 106),Z4006,(R (R Z492 u90 90) u106 106),(R (R Z492 u90 90) u106 106)⟩,(R u71 Z1169 71),(R u101 (R u71 Z1997 71) 101),Z3335⟩,⟨⟨Z675,Z4102,Z675,Z675⟩,Z1425,Z2370,Z3575⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3835,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z877,Z1600,(R u37 Z2703 37)⟩,⟨⟨(R u7 Z339 7),Z3949,(R u7 Z339 7),(R u7 Z339 7)⟩,(R Z1046 u5 5),Z1858,(R u57 Z3116 57)⟩,⟨⟨Z525,(R Z4041 u106 106),Z525,Z525⟩,Z1210,(R u57 Z2074 57),Z3401⟩,⟨⟨(R u7 Z710 7),(R Z4121 u114 114),(R u7 Z710 7),(R u7 Z710 7)⟩,Z1473,Z2430,Z3641⟩⟩,⟨⟨⟨Z179,Z3883,Z179,Z179⟩,Z919,Z1634,(R u120 Z2783 120)⟩,⟨⟨Z386,Z3968,Z386,Z386⟩,Z1098,(R u37 (R Z1888 u5 5) 37),Z3225⟩,⟨⟨Z579,(R Z4059 u114 114),Z579,Z579⟩,(R u57 (R u26 Z1239 26) 57),(R (R Z2194 u44 44) u59 59),Z3456⟩,⟨⟨(R u71 Z749 71),(R Z4144 u124 124),(R u71 Z749 71),(R u71 Z749 71)⟩,Z1514,(R u57 Z2490 57),Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3754,(R u65 Z26 65),(R u65 Z26 65)⟩,Z798,Z1559,(R Z2618 u59 59)⟩,⟨⟨Z288,Z3914,Z288,Z288⟩,Z970,Z1728,Z2858⟩,⟨⟨Z455,Z3991,Z455,Z455⟩,(R u7 Z1139 7),(R u101 Z1936 101),Z3318⟩,⟨⟨Z632,(R Z4086 u106 106),Z632,Z632⟩,(R (R Z1364 u28 28) u59 59),(R u101 Z2304 101),Z3534⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3801,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u65 Z843 65),Z1584,Z2656⟩,⟨⟨(R u71 Z321 71),(R Z3934 u124 124),(R u71 Z321 71),(R u71 Z321 71)⟩,Z1008,Z1814,(R u57 Z2923 57)⟩,⟨⟨Z497,(R Z4010 u48 48),Z497,Z497⟩,(R u71 Z1175 71),(R (R Z2035 u48 48) u56 56),Z3341⟩,⟨⟨Z683,Z4106,Z683,Z683⟩,(R (R Z1442 u90 90) u124 124),Z2394,Z3589⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3859,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u26 Z881 26),Z1609,(R u37 Z2716 37)⟩,⟨⟨(R u7 Z343 7),(R Z3953 u48 48),(R u7 Z343 7),(R u7 Z343 7)⟩,Z1058,Z1865,(R u57 Z3124 57)⟩,⟨⟨Z538,Z4045,Z538,Z538⟩,(R u120 Z1217 120),Z2126,Z3424⟩,⟨⟨(R u7 Z720 7),(R Z4127 u124 124),(R u7 Z720 7),(R u7 Z720 7)⟩,(R (R Z1496 u89 89) u125 125),Z2463,Z3651⟩⟩,⟨⟨⟨Z183,Z3890,Z183,Z183⟩,Z926,Z1646,(R u120 Z2795 120)⟩,⟨⟨Z410,Z3972,Z410,Z410⟩,Z1107,(R u101 Z1892 101),(R Z3232 u59 59)⟩,⟨⟨Z591,Z4065,Z591,Z591⟩,(R u57 Z1248 57),(R (R Z2217 u105 105) u123 123),Z3477⟩,⟨⟨Z761,(R (R Z4150 u48 48) u124 124),Z761,Z761⟩,Z1529,(R u57 Z2503 57),Z3712⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3767,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z802,Z1564,Z2639⟩,⟨⟨(R Z295 u69 69),Z3920,(R Z295 u69 69),(R Z295 u69 69)⟩,(R Z991 u28 28),Z1735,(R u120 Z2891 120)⟩,⟨⟨(R u26 Z459 26),(R Z3996 u124 124),(R u26 Z459 26),(R u26 Z459 26)⟩,(R u7 Z1146 7),(R u101 Z1940 101),Z3322⟩,⟨⟨Z644,(R Z4090 u48 48),Z644,Z644⟩,Z1373,Z2329,Z3563⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3820,(R u65 Z69 65),(R u65 Z69 65)⟩,Z865,Z1589,Z2663⟩,⟨⟨(R u71 Z330 71),Z3940,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1019,Z1828,(R u57 Z2927 57)⟩,⟨⟨Z505,Z4016,Z505,Z505⟩,Z1184,(R u120 Z2051 120),Z3359⟩,⟨⟨Z699,(R Z4111 u124 124),Z699,Z699⟩,Z1447,Z2409,Z3610⟩⟩,⟨⟨⟨Z158,Z3863,Z158,Z158⟩,Z887,Z1620,(R u101 Z2736 101)⟩,⟨⟨(R u71 Z363 71),Z3959,(R u71 Z363 71),(R u71 Z363 71)⟩,(R Z1070 u69 69),Z1869,(R u126 Z3204 126)⟩,⟨⟨(R Z568 u44 44),Z4051,(R Z568 u44 44),(R Z568 u44 44)⟩,Z1222,(R Z2142 u58 58),Z3432⟩,⟨⟨(R u71 Z733 71),(R (R Z4133 u48 48) u106 106),(R u71 Z733 71),(R u71 Z733 71)⟩,(R u26 Z1501 26),Z2472,Z3658⟩⟩,⟨⟨⟨Z187,Z3898,Z187,Z187⟩,Z940,(R Z1656 u128 128),Z2824⟩,⟨⟨(R (R Z436 u89 89) u105 105),(R Z3977 u124 124),(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,Z1120,(R u101 Z1899 101),(R Z3237 u59 59)⟩,⟨⟨Z596,Z4069,Z596,Z596⟩,(R u26 Z1305 26),(R (R Z2222 u105 105) u123 123),Z3501⟩,⟨⟨Z772,(R Z4157 u114 114),Z772,Z772⟩,(R u126 Z1536 126),Z2553,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3780,(R u1 Z39 1),(R u1 Z39 1)⟩,Z806,Z1569,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u7 Z304 7),Z3924,(R u7 Z304 7),(R u7 Z304 7)⟩,(R Z996 u28 28),(R (R Z1763 u106 106) u114 114),(R u120 Z2898 120)⟩,⟨⟨Z477,Z4002,Z477,Z477⟩,(R u71 Z1161 71),(R u37 (R u7 Z1971 7) 37),Z3327⟩,⟨⟨Z652,Z4094,Z652,Z652⟩,(R (R Z1390 u89 89) u123 123),(R u126 Z2358 126),Z3569⟩⟩,⟨⟨⟨Z88,Z3824,Z88,Z88⟩,Z871,Z1594,Z2683⟩,⟨⟨Z334,Z3945,Z334,Z334⟩,Z1023,(R Z1843 u44 44),(R (R (R Z3074 u28 28) u58 58) u59 59)⟩,⟨⟨Z515,Z4037,Z515,Z515⟩,Z1196,(R u120 Z2056 120),Z3385⟩,⟨⟨Z703,Z4116,Z703,Z703⟩,Z1469,Z2415,Z3616⟩⟩,⟨⟨⟨Z162,Z3875,Z162,Z162⟩,(R (R Z914 u90 90) u114 114),(R Z1628 u28 28),Z2760⟩,⟨⟨(R u71 Z367 71),Z3964,(R u71 Z367 71),(R u71 Z367 71)⟩,(R Z1075 u69 69),(R u37 Z1879 37),Z3215⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4055,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,(R u120 Z1226 120),Z2185,Z3439⟩,⟨⟨(R u71 Z742 71),(R Z4139 u106 106),(R u71 Z742 71),(R u71 Z742 71)⟩,(R u26 Z1506 26),(R Z2484 u128 128),Z3666⟩⟩,⟨⟨⟨Z247,Z3902,Z247,Z247⟩,Z948,(R u37 (R u1 Z1672 1) 37),(R u120 Z2834 120)⟩,⟨⟨Z444,Z3983,Z444,Z444⟩,Z1125,(R u37 Z1907 37),(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨⟨Z602,(R Z4073 u114 114),Z602,Z602⟩,(R (R (R u26 Z1312 26) u28 28) u58 58),Z2267,Z3508⟩,⟨Z787,(R u126 Z1546 126),(R Z2563 u58 58),Z3733⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3750,(R u65 Z22 65),(R u65 Z22 65)⟩,Z795,Z1556,Z2604⟩,⟨⟨Z284,Z3909,Z284,Z284⟩,Z964,Z1712,Z2843⟩,⟨⟨(R u26 Z452 26),Z3988,(R u26 Z452 26),(R u26 Z452 26)⟩,(R u7 Z1132 7),(R u101 Z1932 101),(R (R (R Z3288 u48 48) u56 56) u62 62)⟩,⟨⟨Z628,Z4080,Z628,Z628⟩,Z1355,(R u37 Z2285 37),Z3524⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3789,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u1 Z830 1),Z1581,Z2650⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3929,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1002,Z1791,(R (R u120 Z2909 120) u128 128)⟩,⟨⟨Z493,Z4007,Z493,Z493⟩,(R u71 Z1171 71),(R u101 (R u71 Z1999 71) 101),Z3337⟩,⟨⟨Z678,Z4103,Z678,Z678⟩,Z1426,(R u126 Z2371 126),Z3577⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3841,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u26 Z878 26),Z1604,(R u37 Z2708 37)⟩,⟨⟨(R u7 Z340 7),Z3950,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1051,Z1861,(R u57 Z3117 57)⟩,⟨⟨Z526,Z4042,Z526,Z526⟩,(R u120 Z1212 120),(R u57 Z2076 57),Z3403⟩,⟨⟨(R u7 Z713 7),Z4122,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1475,Z2432,Z3644⟩⟩,⟨⟨⟨Z180,Z3886,Z180,Z180⟩,Z921,Z1635,(R u126 Z2788 126)⟩,⟨⟨(R u1 Z389 1),Z3969,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1102,(R u101 Z1889 101),Z3226⟩,⟨⟨Z581,Z4060,Z581,Z581⟩,(R u57 (R u26 Z1242 26) 57),(R (R Z2195 u44 44) u59 59),Z3458⟩,⟨⟨(R u71 Z751 71),Z4146,(R u71 Z751 71),(R u71 Z751 71)⟩,(R u26 Z1517 26),(R u57 Z2493 57),Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3756,(R u65 Z31 65),(R u65 Z31 65)⟩,Z799,Z1560,(R Z2619 u59 59)⟩,⟨⟨Z289,Z3915,Z289,Z289⟩,Z971,Z1729,(R u120 Z2886 120)⟩,⟨⟨(R u26 Z456 26),(R Z3992 u48 48),(R u26 Z456 26),(R u26 Z456 26)⟩,(R u7 Z1141 7),(R u101 Z1937 101),Z3319⟩,⟨⟨Z635,Z4087,Z635,Z635⟩,(R (R Z1365 u28 28) u59 59),(R u101 Z2311 101),Z3545⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3810,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u65 Z849 65),Z1585,Z2657⟩,⟨⟨(R u71 Z322 71),Z3937,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1011,Z1817,(R u57 Z2924 57)⟩,⟨⟨Z499,(R Z4011 u114 114),Z499,Z499⟩,Z1177,Z2048,Z3351⟩,⟨⟨Z685,(R Z4107 u48 48),Z685,Z685⟩,(R (R Z1443 u90 90) u124 124),Z2401,Z3601⟩⟩,⟨⟨⟨Z141,Z3860,Z141,Z141⟩,(R u26 Z882 26),Z1610,(R u37 Z2719 37)⟩,⟨⟨(R u7 Z344 7),(R Z3954 u114 114),(R u7 Z344 7),(R u7 Z344 7)⟩,Z1060,Z1866,(R u126 (R u122 Z3201 122) 126)⟩,⟨⟨Z540,(R Z4047 u124 124),Z540,Z540⟩,Z1219,(R (R Z2138 u44 44) u58 58),Z3425⟩,⟨⟨(R u7 Z722 7),Z4130,(R u7 Z722 7),(R u7 Z722 7)⟩,(R (R Z1498 u89 89) u125 125),Z2466,Z3652⟩⟩,⟨⟨⟨Z184,Z3895,Z184,Z184⟩,Z932,Z1653,(R u126 Z2799 126)⟩,⟨⟨(R u65 Z415 65),(R Z3973 u48 48),(R u65 Z415 65),(R u65 Z415 65)⟩,Z1109,(R u101 Z1895 101),(R Z3233 u59 59)⟩,⟨⟨Z593,Z4066,Z593,Z593⟩,(R u57 Z1250 57),(R Z2218 u105 105),Z3483⟩,⟨⟨Z764,(R Z4152 u48 48),Z764,Z764⟩,(R u126 Z1530 126),(R u57 Z2506 57),Z3713⟩⟩⟩,⟨⟨⟨⟨Z35,Z3769,Z35,Z35⟩,Z803,Z1565,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R Z296 u69 69),(R Z3921 u106 106),(R Z296 u69 69),(R Z296 u69 69)⟩,(R Z992 u28 28),Z1751,(R u120 Z2892 120)⟩,⟨⟨(R u26 Z460 26),Z3998,(R u26 Z460 26),(R u26 Z460 26)⟩,(R u7 Z1148 7),(R u101 Z1941 101),Z3323⟩,⟨⟨(R Z646 u69 69),(R Z4091 u114 114),(R Z646 u69 69),(R Z646 u69 69)⟩,Z1384,Z2336,Z3564⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3821,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u26 Z866 26),Z1590,Z2667⟩,⟨⟨(R u71 Z331 71),Z3941,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1020,(R Z1839 u44 44),(R u57 Z2928 57)⟩,⟨⟨Z509,Z4034,Z509,Z509⟩,Z1187,(R u120 Z2053 120),Z3372⟩,⟨⟨Z700,Z4113,Z700,Z700⟩,Z1456,Z2411,Z3613⟩⟩,⟨⟨⟨Z159,Z3864,Z159,Z159⟩,Z891,Z1621,(R u101 Z2742 101)⟩,⟨⟨(R u71 Z364 71),Z3960,(R u71 Z364 71),(R u71 Z364 71)⟩,(R Z1072 u69 69),Z1870,(R (R u126 (R Z3208 u125 125) 126) u128 128)⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4052,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,(R u120 Z1223 120),(R (R Z2143 u44 44) u58 58),Z3433⟩,⟨⟨(R u71 Z736 71),(R (R Z4134 u106 106) u114 114),(R u71 Z736 71),(R u71 Z736 71)⟩,Z1502,Z2476,Z3661⟩⟩,⟨⟨⟨Z189,Z3899,Z189,Z189⟩,Z943,(R Z1657 u128 128),(R Z2829 u56 56)⟩,⟨⟨Z440,Z3979,Z440,Z440⟩,Z1121,(R u101 Z1901 101),Z3257⟩,⟨⟨Z597,(R Z4070 u106 106),Z597,Z597⟩,(R (R u26 Z1309 26) u28 28),Z2254,Z3503⟩,⟨⟨Z775,(R Z4159 u124 124),Z775,Z775⟩,Z1540,Z2557,Z3721⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3782,(R u1 Z43 1),(R u1 Z43 1)⟩,Z811,Z1571,(R Z2645 u123 123)⟩,⟨⟨(R u7 Z306 7),(R Z3925 u48 48),(R u7 Z306 7),(R u7 Z306 7)⟩,Z997,Z1765,(R u120 Z2901 120)⟩,⟨⟨(R (R Z489 u90 90) u106 106),Z4003,(R (R Z489 u90 90) u106 106),(R (R Z489 u90 90) u106 106)⟩,(R u71 Z1163 71),(R u37 (R u7 Z1973 7) 37),Z3328⟩,⟨⟨Z662,(R Z4097 u124 124),Z662,Z662⟩,(R (R Z1391 u89 89) u123 123),Z2359,Z3570⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3825,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u26 Z873 26),Z1595,(R u120 Z2692 120)⟩,⟨⟨(R u7 Z335 7),Z3946,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1025,(R Z1844 u44 44),(R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59)⟩,⟨⟨Z519,Z4038,Z519,Z519⟩,Z1199,(R u120 Z2057 120),Z3386⟩,⟨⟨Z704,(R Z4118 u48 48),Z704,Z704⟩,Z1470,Z2418,Z3619⟩⟩,⟨⟨⟨Z163,Z3880,Z163,Z163⟩,(R (R Z915 u90 90) u114 114),(R Z1629 u28 28),Z2772⟩,⟨⟨(R u71 Z368 71),Z3965,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1076,(R u37 Z1880 37),Z3219⟩,⟨⟨Z574,(R Z4056 u106 106),Z574,Z574⟩,(R u120 Z1227 120),Z2188,Z3443⟩,⟨⟨(R u71 Z745 71),(R Z4140 u48 48),(R u71 Z745 71),(R u71 Z745 71)⟩,Z1508,(R Z2485 u128 128),Z3668⟩⟩,⟨⟨⟨Z261,Z3905,Z261,Z261⟩,Z950,(R u37 (R u1 Z1677 1) 37),(R u120 Z2836 120)⟩,⟨⟨(R u26 Z446 26),Z3984,(R u26 Z446 26),(R u26 Z446 26)⟩,Z1126,(R u37 Z1908 37),(R (R Z3262 u123 123) u128 128)⟩,⟨⟨Z605,Z4074,Z605,Z605⟩,(R (R u26 Z1313 26) u58 58),(R (R Z2270 u106 106) u124 124),Z3509⟩,⟨Z788,(R Z1547 u90 90),(R Z2565 u58 58),Z3742⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1862845 ok1862845)
