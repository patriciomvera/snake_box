import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2482595 : Store4 := (node (node (node (node (node (node (lf 1204357) (lf 139650460008506) (lf 1204357) (lf 1204357)) (lf 106114751783081) (lf 68725987057693) (lf 7986667575)) (node (lf 117108525703317) (lf 101716973658265) (lf 1594332549051351139) (lf 1157564759124345056)) (node (lf 14966579355) (lf 175926222913568) (lf 15638241449) (lf 3359079)) (node (lf 127005875298467) (lf 1080987069898653840) (lf 62129856946281) (lf 98966515908636))) (node (node (node (lf 9731907717) (lf 123159664394326) (lf 9731907717) (lf 9731907717)) (lf 1466419) (lf 139103322218653) (lf 17114833147)) (node (lf 118209782210711) (lf 12550774941) (lf 13134568226422339960868) (lf 3408169)) (node (lf 123705863938193) (lf 14295801989) (lf 68727060930661) (lf 3449251)) (node (lf 97318121824393) (lf 121510330785989) (lf 141303419347121) (lf 105564391079976))) (node (node (node (lf 1302673) (lf 139653412798566) (lf 1302673) (lf 1302673)) (lf 169328347856916) (lf 140202833862871) (lf 16980599005)) (node (lf 6789122479188201341064) (lf 1135012671294636188) (lf 128108608413863) (lf 3473719)) (node (lf 1351717) (lf 1044949476048404616) (lf 139104396091597) (lf 1277980)) (node (lf 1053944579064430763) (lf 999917328870719638) (lf 13651140118577370775602) (lf 126455380754476))) (node (node (lf 10403111059) (lf 105015642841255) (lf 123710025212113) (lf 9445881521099734106334)) (node (lf 1286173) (lf 105015911309471) (lf 57731273498665) (lf 3244363)) (node (lf 125905424130181) (lf 13758931085) (lf 1648379043718709350) (lf 92369177608216)) (node (lf 11745452199) (lf 14967087323) (lf 9224480056518695862450) (lf 116560447045686)))) (node (node (node (node (lf 9463472261) (lf 125357211287616) (lf 9463472261) (lf 9463472261)) (lf 97318390276241) (lf 105180088500219139439820828) (lf 16577781975)) (node (lf 117108525670533) (lf 1531963) (lf 15772475619) (lf 3285391)) (node (lf 8191210140627843104918) (lf 141300197744825) (lf 16040960235) (lf 3285391)) (node (lf 1035927981128999074) (lf 14295916691) (lf 13577312605488510992464) (lf 116558702215196))) (node (node (node (lf 92919001391241) (lf 138552827412566) (lf 92919001391241) (lf 92919001391241)) (lf 12282405043) (lf 9298167940976811344076) (lf 17114816747)) (node (lf 963870386419851410) (lf 12953493661) (lf 9003074085041039229124) (lf 3522861)) (node (lf 123708011454617) (lf 125908377182341) (lf 68726792429645) (lf 3375485)) (node (lf 6789194545579406164104) (lf 1098999269653364932) (lf 8892402629997261095088) (lf 125355600674856))) (node (node (lf 10805715085) (lf 12148170901) (lf 122610245099679) (lf 16980484317)) (node (lf 828750302635278472) (lf 69823350956087) (lf 135805726941383) (lf 3440955)) (node (lf 55528894341157) (lf 181426532859980) (lf 139104127590573) (lf 1490998)) (node (lf 59926403964965) (lf 9076798001593970114710) (lf 2007251) (lf 100067638165556))) (node (node (lf 1220629) (lf 9076653869361651925142) (lf 141302345490593) (lf 9445881518900173848766)) (node (lf 10537361557) (lf 140200551833775) (lf 7584161893) (lf 3424597)) (node (lf 125906229436549) (lf 8707854109071898083468) (lf 140203907735783) (lf 102264782405656)) (node (lf 16040452263) (lf 14967070931) (lf 16443547861) (lf 126456051843126)))) (node (node (node (node (lf 10000375941) (lf 139650862661696) (lf 10000375941) (lf 10000375941)) (lf 132503030833297) (lf 139103053766869) (lf 974953)) (node (lf 7822230220957683957892) (lf 9224227823600260169882) (lf 1876069) (lf 3514795)) (node (lf 1297089471455658008) (lf 12953460897) (lf 16846282987) (lf 3457393)) (node (lf 162730942472228) (lf 981902380739747986) (lf 13577312604388730732592) (lf 126454307012636))) (node (node (node (lf 756688309946753156) (lf 131956428636256) (lf 756688309946753156) (lf 756688309946753156)) (lf 12550856883) (lf 9298154428528259072156) (lf 16846119099)) (node (lf 88520954929301) (lf 16980123805) (lf 9003074083391570215076) (lf 3391797)) (node (lf 11208532131) (lf 14027382981) (lf 139104396091627) (lf 3473789)) (node (lf 8560118009301034123400) (lf 9003002017000365523092) (lf 1007735) (lf 139649252048936))) (node (node (lf 11879587985) (lf 9002839869819446395028) (lf 1144037465621446814) (lf 14093884496544902529086)) (node (lf 102814874558611) (lf 106115691405471) (lf 9076870068535266394278) (lf 3440961)) (node (lf 99517413499043) (lf 15705260236) (lf 8855504637150434525356) (lf 1753174)) (node (lf 11611234445) (lf 712729) (lf 2023635) (lf 117659824472116))) (node (node (lf 46732801187861) (lf 106115288719541) (lf 1153045214564942032) (lf 141304359002305)) (node (lf 14832345229) (lf 9371810785588483047582) (lf 132506789404901) (lf 3211615)) (node (lf 96218610196643) (lf 14027432081) (lf 131407411994799) (lf 123155503644696)) (node (lf 35737416605737) (lf 16846119067) (lf 1040503) (lf 105565599039546)))) (node (node (node (node (lf 13221798021) (lf 126458065109076) (lf 13221798021) (lf 13221798021)) (lf 132504104607889) (lf 139103322218709) (lf 8389615723)) (node (lf 100615985504407) (lf 16980123835) (lf 13134568226422340206660) (lf 3326229)) (node (lf 123708011454623) (lf 14295867589) (lf 1941613) (lf 3252619)) (node (lf 1333122667527872548) (lf 6241820693) (lf 132507192107185) (lf 94569274638376))) (node (node (node (lf 95118293082253) (lf 138553766936676) (lf 95118293082253) (lf 95118293082253)) (lf 12550824083) (lf 1576312652513886294) (lf 208915598884956)) (node (lf 101715631349911) (lf 16979959965) (lf 13208400242012188368994) (lf 3522869)) (node (lf 12013854883) (lf 14027366537) (lf 139104127639725) (lf 3408255)) (node (lf 129204361715875) (lf 135804653068487) (lf 1007699) (lf 116559775957036))) (node (node (lf 10134659219) (lf 1396180759832092722) (lf 53332690051105) (lf 141304358985951)) (node (lf 981871590655615122) (lf 140200686117047) (lf 9076870067985174806694) (lf 3178821)) (node (lf 95119098552453) (lf 14832771277) (lf 1957999) (lf 1966192)) (node (lf 11879702699) (lf 794649) (lf 2056371) (lf 138550545711156))) (node (node (lf 117108257235091) (lf 106115288719513) (lf 1153045214564843680) (lf 141304224686305)) (node (lf 12819112095) (lf 175926223028272) (lf 132506789404841) (lf 3391845)) (node (lf 127005338443943) (lf 16175079633) (lf 1080995317913796782) (lf 138548666662936)) (node (lf 1369155862660481064) (lf 68725718605909) (lf 8523800679) (lf 125356808634426))))) (node (node (node (node (node (lf 1335429) (lf 116561118134336) (lf 1335429) (lf 1335429)) (lf 132503030849705) (lf 68725718556749) (lf 17114783975)) (node (lf 99516071190661) (lf 106115288604825) (lf 15504023779) (lf 1157564759124213952)) (node (lf 12819095703) (lf 12953575609) (lf 16175145129) (lf 3457383)) (node (lf 127005875364007) (lf 1728595) (lf 62129856946225) (lf 100066027552796))) (node (node (node (lf 92919001325701) (lf 125358687682646) (lf 92919001325701) (lf 92919001325701)) (lf 3691421747) (lf 139103053717709) (lf 16980599019)) (node (lf 819742003801809042) (lf 16980074669) (lf 125909316706469) (lf 3424553)) (node (lf 123708011454621) (lf 15369543813) (lf 62129722662957) (lf 3473785)) (node (lf 128105521160359) (lf 121510330785941) (lf 132507057660081) (lf 116559507521576))) (node (node (node (lf 1433745) (lf 138554572243056) (lf 1433745) (lf 1433745)) (lf 1387137825643986964) (lf 123710025162911) (lf 17249050845)) (node (lf 720660063086346376) (lf 1564735) (lf 131407143526599) (lf 3522871)) (node (lf 29140078370853) (lf 127556637982856) (lf 139104396091565) (lf 1376296)) (node (lf 1053944578930204834) (lf 1108007568553951382) (lf 2023669) (lf 131952938975276))) (node (node (lf 12013723795) (lf 105015642742935) (lf 141302345490653) (lf 9445881521099734106302)) (node (lf 18143888236565) (lf 140200551866551) (lf 7584161895) (lf 3260747)) (node (lf 99517413499013) (lf 15906611405) (lf 132507192090855) (lf 94568200896536)) (node (lf 12819226795) (lf 14832853203) (lf 16980549861) (lf 117659958689846)))) (node (node (node (node (lf 10000343173) (lf 126456722931776) (lf 10000343173) (lf 10000343173)) (lf 132503030833321) (lf 123709890978005) (lf 16577781943)) (node (lf 117110136348821) (lf 11585104751532957909034) (lf 15504007331) (lf 3416479)) (node (lf 1318945) (lf 141300197744817) (lf 15906726115) (lf 3375473)) (node (lf 1035927981531660455) (lf 14698602707) (lf 13577312605488510992432) (lf 117658213859356))) (node (node (node (lf 10268844169) (lf 139652339056726) (lf 10268844169) (lf 10268844169)) (lf 12550840499) (lf 8265136760400524181660) (lf 17114816731)) (node (lf 1253401) (lf 16980123829) (lf 9003074085041039229092) (lf 3260721)) (node (lf 123708011454609) (lf 1026937276964839556) (lf 68726792429613) (lf 3391869)) (node (lf 8560118009301034123428) (lf 990909030104334484) (lf 9445818464107209818288) (lf 126455112319016))) (node (node (lf 10805715081) (lf 12416622757) (lf 140202699579551) (lf 9445872513900345131228)) (node (lf 828750302635262088) (lf 69823216705591) (lf 131407143297191) (lf 3350935)) (node (lf 95119098552483) (lf 1794253) (lf 130307497500845) (lf 1523770)) (node (lf 11068532859376786243596) (lf 712789) (lf 2007219) (lf 102266661453876))) (node (node (lf 29139004497941) (lf 9076626847213796245654) (lf 141302345474257) (lf 9408965512754617893054)) (node (lf 10805813397) (lf 140200551833759) (lf 62129454227497) (lf 3490133)) (node (lf 6641602578041397330052) (lf 1712209) (lf 132507192058031) (lf 105563317338136)) (node (lf 16040583343) (lf 16846151899) (lf 16443547829) (lf 131953610063926)))) (node (node (node (node (lf 13221601413) (lf 117661971955796) (lf 13221601413) (lf 13221601413)) (lf 106114751733905) (lf 121510733455517) (lf 25233899624)) (node (lf 87421443301523) (lf 12953542837) (lf 59930162520101) (lf 3547567)) (node (lf 123705863954589) (lf 9445602264933327044768) (lf 16040943787) (lf 3482023)) (node (lf 1333122667527872548) (lf 1744981) (lf 132507192107241) (lf 131951865233436))) (node (node (node (lf 42334217805837) (lf 138553498501216) (lf 42334217805837) (lf 42334217805837)) (lf 12282388643) (lf 9298167940976408625308) (lf 2072701)) (node (lf 84122774184073) (lf 12148121757) (lf 9003074085041038983332) (lf 3424565)) (node (lf 11476967587) (lf 15637995717) (lf 132507057873069) (lf 3539325)) (node (lf 8560118009301034107016) (lf 1098999269653250196) (lf 974947) (lf 98967589650476))) (node (node (lf 14027071633) (lf 1499191) (lf 1144036915530088606) (lf 14093884496544902398014)) (node (lf 120407194820755) (lf 140200686117051) (lf 8781695141208057757862) (lf 3473729)) (node (lf 125905692565667) (lf 6241755205) (lf 9298240007368015970476) (lf 1835104)) (node (lf 15906218155) (lf 794709) (lf 2023603) (lf 125356405981236))) (node (node (lf 1243039678521868309) (lf 101717107974313) (lf 1013431976714698912) (lf 141304358904033)) (node (lf 8117288054694580748428) (lf 9371806279240076607646) (lf 15638257893) (lf 3318163)) (node (lf 100616656707747) (lf 132506252353741) (lf 140203773485231) (lf 125354526933016)) (node (lf 62125695672361) (lf 9224371956933029675162) (lf 974951) (lf 116560715481146)))) (node (node (node (node (lf 7231862348606289805445) (lf 131955623329876) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 7084346957107568115856) (lf 123709890928797) (lf 8389615707)) (node (lf 118208171548823) (lf 12550840493) (lf 13134568226422340206628) (lf 3522841)) (node (lf 88521223381137) (lf 15369609413) (lf 68727060930667) (lf 3375481)) (node (lf 97318121824421) (lf 5704818709) (lf 141303419363505) (lf 98967321215016))) (node (node (node (lf 112710479093893) (lf 139653278580836) (lf 112710479093893) (lf 112710479093893)) (lf 6863008549520194945170) (lf 123710025195735) (lf 1711436586065690716)) (node (lf 88520954912905) (lf 864793395117523100) (lf 1612353544764842082) (lf 3359031)) (node (lf 15235080355) (lf 15637979273) (lf 139104396091621) (lf 3441023)) (node (lf 129205167022243) (lf 122609976533143) (lf 1007667) (lf 117659287601196))) (node (node (lf 10403094675) (lf 170432221601842) (lf 6510338081) (lf 141304358756543)) (node (lf 981886983952629915) (lf 140200686117039) (lf 1908841) (lf 3227973)) (node (lf 125905692598437) (lf 15906513101) (lf 62129856929895) (lf 2064508)) (node (lf 11879702695) (lf 6376104027) (lf 1859795) (lf 139650057355316))) (node (node (lf 117110136283283) (lf 101717107875993) (lf 1153045214430625952) (lf 141304224686273)) (node (lf 14966595743) (lf 175926223028256) (lf 15638257833) (lf 3424613)) (node (lf 127005875314855) (lf 15101206673) (lf 1144046262788374702) (lf 139648178307096)) (node (lf 97318524526761) (lf 68725718605853) (lf 8523800663) (lf 126456320278586))))) (node (node (node (node (node (lf 1335443) (lf 117660629778496) (lf 1335443) (lf 1335443)) (lf 132504104607919) (lf 68725718556701) (lf 17114783959)) (node (lf 117108257235077) (lf 864792845495992488) (lf 15772459235) (lf 1157563658807279808)) (node (lf 14966579351) (lf 12953575601) (lf 1925227) (lf 3309933)) (node (lf 819750800968704162) (lf 14430150867) (lf 62129856913457) (lf 102265050841116))) (node (node (node (lf 10268778629) (lf 126458199326806) (lf 10268778629) (lf 10268778629)) (lf 3959857203) (lf 139103053717661) (lf 16980599003)) (node (lf 963857191877664914) (lf 16980074653) (lf 134706081079493) (lf 3457321)) (node (lf 106113677861009) (lf 125908377247941) (lf 68727060930637) (lf 3539321)) (node (lf 101716705222821) (lf 121510330671253) (lf 9445818464107210014928) (lf 117659019165736))) (node (node (node (lf 1433759) (lf 139654083887216) (lf 1433759) (lf 1433759)) (lf 1387137825643986964) (lf 140202833862815) (lf 16980549869)) (node (lf 828750302635278484) (lf 35738356244535) (lf 131407143526567) (lf 3359035)) (node (lf 55528357437477) (lf 127557309087880) (lf 132507057627309) (lf 1409068)) (node (lf 1417261) (lf 1108003719927611542) (lf 2056437) (lf 138550008840236))) (node (node (lf 12013756563) (lf 7010591510958326464662) (lf 123710025212065) (lf 9445881521099733975230)) (node (lf 15944730714125) (lf 140200551866543) (lf 62129454243881) (lf 3293515)) (node (lf 125906229502117) (lf 14832738445) (lf 140203907735787) (lf 98966247473176)) (node (lf 16040452267) (lf 16846135515) (lf 16980549845) (lf 123157516910646)))) (node (node (node (node (lf 11074084997) (lf 131954281152576) (lf 11074084997) (lf 11074084997)) (lf 106114751766673) (lf 139103322218715) (lf 16577650871)) (node (lf 117110136283269) (lf 11585104751532957909018) (lf 15772442787) (lf 3449251)) (node (lf 35736342732825) (lf 12953526449) (lf 16846266603) (lf 3408241)) (node (lf 1035927981531652258) (lf 14430134419) (lf 13577312605488510795824) (lf 123155772080156))) (node (node (node (lf 11342585993) (lf 125359358771296) (lf 11342585993) (lf 11342585993)) (lf 12148170915) (lf 9298167940976811344028) (lf 17114816699)) (node (lf 2214797333) (lf 12953428125) (lf 8707908163813707907236) (lf 3326257)) (node (lf 7084274890716363292816) (lf 15503909063) (lf 110016382146554406048989228) (lf 3416479)) (node (lf 8560081976655523119240) (lf 1098999269653364884) (lf 9445818464106941382832) (lf 131952670539816))) (node (node (lf 11879456905) (lf 12416622741) (lf 1008928926708973726) (lf 2089087)) (node (lf 1269787) (lf 106115691405495) (lf 135805189808295) (lf 3375425)) (node (lf 99517145063587) (lf 1925325) (lf 139104127393965) (lf 1572928)) (node (lf 11879686315) (lf 5839167513) (lf 2056439) (lf 105565196386356))) (node (node (lf 46731190542357) (lf 9076653869361651826838) (lf 123709890896033) (lf 141304359002353)) (node (lf 14832378013) (lf 7084410014100092207262) (lf 7047258153) (lf 3359067)) (node (lf 8412490009117514285188) (lf 15101206733) (lf 140203907735727) (lf 116558433779736)) (node (lf 8781505959783715651750) (lf 14967070875) (lf 16443416757) (lf 138550679928886)))) (node (node (node (node (lf 11074183301) (lf 123159530176596) (lf 11074183301) (lf 11074183301)) (lf 132504104607913) (lf 139103053766813) (lf 2056315)) (node (lf 100615582834835) (lf 12953542829) (lf 59930430971941) (lf 3383707)) (node (lf 106113677910169) (lf 1613893) (lf 15772442795) (lf 3359091)) (node (lf 162734700568612) (lf 5704933397) (lf 141303419363565) (lf 138548935098396))) (node (node (node (lf 86321394720901) (lf 126459138850916) (lf 86321394720901) (lf 86321394720901)) (lf 12282388627) (lf 1826911) (lf 1711436586065690716)) (node (lf 101715094462613) (lf 16980025517) (lf 1892455) (lf 3473717)) (node (lf 12013838499) (lf 13356277897) (lf 139104127639781) (lf 3359103)) (node (lf 1400875) (lf 1761367) (lf 974899) (lf 100067101294636))) (node (node (lf 14027202705) (lf 170428463505458) (lf 1843297) (lf 14093884496544365527102)) (node (lf 120409073868947) (lf 106115691372719) (lf 9076843046387410583718) (lf 3522881)) (node (lf 125906229436579) (lf 7315628109) (lf 9298226494919463764140) (lf 1867876)) (node (lf 11879686309) (lf 6510256153) (lf 2056419) (lf 126455917625396))) (node (node (lf 86321931657363) (lf 101717107974297) (lf 1153045214564941984) (lf 141304358904001)) (node (lf 10805829787) (lf 1581121) (lf 128108608659625) (lf 3309923)) (node (lf 127004935774371) (lf 123709085556881) (lf 140203773452463) (lf 126454038577176)) (node (lf 62126769446957) (lf 1810525) (lf 974935) (lf 117660227125306)))) (node (node (node (node (lf 84122371432581) (lf 138552693194836) (lf 84122371432581) (lf 84122371432581)) (lf 8855234388183685070992) (lf 139103322218701) (lf 8389615675)) (node (lf 118209782161559) (lf 12550840477) (lf 13134550210374361710628) (lf 3293467)) (node (lf 106113677893785) (lf 13758931077) (lf 68726792478821) (lf 3408249)) (node (lf 128104447402149) (lf 51132995510293) (lf 132507191877809) (lf 100066832859176))) (node (node (node (lf 774704907479523460) (lf 131956831289446) (lf 774704907479523460) (lf 774704907479523460)) (lf 1482805) (lf 140202833862875) (lf 208915598770268)) (node (lf 101715631349909) (lf 1135012671697289372) (lf 1612353545167503463) (lf 3408183)) (node (lf 15235113123) (lf 127557309087940) (lf 132507057823949) (lf 3539327)) (node (lf 837765199746654370) (lf 135804116066455) (lf 811059) (lf 123156845821996))) (node (node (lf 12013707411) (lf 170432221659191) (lf 6510321745) (lf 140204578693311)) (node (lf 981886983818403986) (lf 140200686117023) (lf 62129454243941) (lf 3162443)) (node (lf 99517145063557) (lf 14832738501) (lf 69826572574827) (lf 2080894)) (node (lf 12819243183) (lf 6376087579) (lf 1859763) (lf 102266795671606))) (node (node (lf 86321931657349) (lf 106115288703145) (lf 1859683) (lf 141304224555201)) (node (lf 10671579287) (lf 1441187619047604256) (lf 16175145189) (lf 3457381)) (node (lf 100617059360931) (lf 16174948497) (lf 1144045712696983726) (lf 92369446043676)) (node (lf 106114751783085) (lf 68725987057749) (lf 8523800631) (lf 131953878499386))))) (node (node (node (node (node (lf 10872832132) (lf 123158187999296) (lf 10872832132) (lf 10872832132)) (lf 106114751766697) (lf 68725718491165) (lf 17114783927)) (node (lf 117110136316053) (lf 833265998702641304) (lf 15369789603) (lf 3187075)) (node (lf 14966841503) (lf 12953575585) (lf 7449976939) (lf 3211631)) (node (lf 1035923583082487970) (lf 14698586323) (lf 62129722695729) (lf 105563585773596))) (node (node (node (lf 11342520453) (lf 131955757547606) (lf 11342520453) (lf 11342520453)) (lf 3959873587) (lf 139103053652125) (lf 16980598971)) (node (lf 963870386419859607) (lf 12953493677) (lf 130307497435301) (lf 3522857)) (node (lf 123705863905425) (lf 117111747289221) (lf 68727060930605) (lf 3219847)) (node (lf 128104984289445) (lf 134704470204565) (lf 9445818464107210014896) (lf 123156577386536))) (node (node (node (lf 11678236816) (lf 139654889193596) (lf 11678236816) (lf 11678236816)) (lf 169328347742228) (lf 140202699612375) (lf 16980549853)) (node (lf 828746454143238280) (lf 69823350956091) (lf 127008828350631) (lf 3391803)) (node (lf 55528894308389) (lf 127557309071496) (lf 139104127590605) (lf 1474612)) (node (lf 59926672416811) (lf 1108007568553853078) (lf 2007267) (lf 139649520484396))) (node (node (lf 7748434236364146507923) (lf 9076653869361651925158) (lf 123710025113761) (lf 9445881521099197104318)) (node (lf 10805813403) (lf 140200551866527) (lf 7047274537) (lf 3342667)) (node (lf 125905692565637) (lf 15906480269) (lf 132507192090799) (lf 100065759117336)) (node (lf 12819226791) (lf 14832853147) (lf 16980549813) (lf 125356540198966)))) (node (node (node (node (lf 13221568645) (lf 138551351017536) (lf 13221568645) (lf 13221568645)) (lf 132504104607917) (lf 123709890977949) (lf 1144050110474928310)) (node (lf 6641530511650192507012) (lf 12819325107) (lf 1053968771944571042) (lf 3482023)) (node (lf 53330676293661) (lf 12953526433) (lf 15906726059) (lf 3441009)) (node (lf 1384489) (lf 14698569875) (lf 13577312605488242360368) (lf 125354795368476))) (node (node (node (lf 11342651529) (lf 126458870415456) (lf 11342651529) (lf 11342651529)) (lf 12148170899) (lf 9298167940976811278492) (lf 16846250171)) (node (lf 153933775577108) (lf 16980123821) (lf 9003056068993060733092) (lf 3375413)) (node (lf 8265006124671624773776) (lf 15436792007) (lf 132507057873125) (lf 3441021)) (node (lf 8560118005452542083208) (lf 1098995421161226388) (lf 9445818463007429755056) (lf 138549740404776))) (node (node (lf 14026940553) (lf 12148056213) (lf 1144037465621479582) (lf 14093884496544902529118)) (node (lf 155037179543579) (lf 106115691405487) (lf 9076870068535266394310) (lf 3408193)) (node (lf 125905424130211) (lf 1925339) (lf 9298240007368016167084) (lf 1736788)) (node (lf 11611234469) (lf 794711) (lf 2023651) (lf 116560312827956))) (node (node (lf 46732801155093) (lf 9076653868811560468630) (lf 141302345474209) (lf 141304359002337)) (node (lf 14832345237) (lf 9371810785588751483038) (lf 7584161833) (lf 3277149)) (node (lf 8412526040113556504708) (lf 16174948557) (lf 140203773485287) (lf 117657945423896)) (node (lf 1450033) (lf 14698569883) (lf 2023543) (lf 139650191573046)))) (node (node (node (node (lf 13221666949) (lf 125358553464916) (lf 13221666949) (lf 13221666949)) (lf 132503030800529) (lf 123709890928845) (lf 8523849851)) (node (lf 118207768879251) (lf 12953542813) (lf 57731139018789) (lf 3227925)) (node (lf 123705863954585) (lf 178126521466949) (lf 9224444023324234498218) (lf 3424627)) (node (lf 162734700625961) (lf 6241820741) (lf 132507192107217) (lf 139648446742556))) (node (node (node (lf 95117487743109) (lf 131956697071716) (lf 95117487743109) (lf 95117487743109)) (lf 12550824099) (lf 69825498701911) (lf 208915598884972)) (node (lf 88520954929289) (lf 16980025501) (lf 13208400242012188368994) (lf 3506485)) (node (lf 11476983971) (lf 15638077637) (lf 130307900350637) (lf 3383707)) (node (lf 129205167038635) (lf 122609976631495) (lf 1007715) (lf 102266124582956))) (node (node (lf 7674638256168252833928) (lf 1396180759832092722) (lf 6510338141) (lf 14093884494345342271550)) (node (lf 837756402579759250) (lf 106115691372703) (lf 9076870068535266164902) (lf 3547567)) (node (lf 99517413531813) (lf 14027432133) (lf 9298240007367613317292) (lf 1884262)) (node (lf 15906218149) (lf 696345) (lf 2056403) (lf 131953475846196))) (node (node (lf 99516071190675) (lf 106115288719529) (lf 9445746397716005126304) (lf 141304358772929)) (node (lf 10805829783) (lf 1441187619047604256) (lf 16175145191) (lf 3375461)) (node (lf 100617059377319) (lf 132505178579089) (lf 1144046262788374758) (lf 131951596797976)) (node (lf 62126769446953) (lf 68725987057755) (lf 974903) (lf 123157785346106)))) (node (node (node (node (lf 92918464454789) (lf 139652204838996) (lf 92918464454789) (lf 92918464454789)) (lf 8855301943827497320592) (lf 123709890863261) (lf 8523833403)) (node (lf 118209782145171) (lf 16980074677) (lf 13134568224772871192612) (lf 3277089)) (node (lf 123705863938201) (lf 15369674949) (lf 68726792478765) (lf 3424633)) (node (lf 101716705222823) (lf 12544200348022960848916) (lf 132507057856689) (lf 102265856147496))) (node (node (node (lf 918828892453707908) (lf 138553901154406) (lf 918828892453707908) (lf 918828892453707908)) (lf 169328347856932) (lf 123710025195679) (lf 16980599021)) (node (lf 101715094446217) (lf 1135009372759752860) (lf 131407277777063) (lf 3424567)) (node (lf 8338730055520019054755) (lf 114362498449544) (lf 132507057823917) (lf 1245208)) (node (lf 1053937981860438178) (lf 1108007568553951430) (lf 679987) (lf 125355869110316))) (node (node (lf 14161191059) (lf 101717107859607) (lf 6510321697) (lf 140203773386943)) (node (lf 981886983952621714) (lf 105015911309487) (lf 7047274597) (lf 3195211)) (node (lf 125906229469349) (lf 15906480325) (lf 69826572574823) (lf 85772107743256)) (node (lf 16040468655) (lf 104576584825608357357961242) (lf 1728691) (lf 105565330604086))) (node (node (lf 99516339658901) (lf 106115288703129) (lf 6913040483) (lf 141303419248833)) (node (lf 12819095707) (lf 1441187619047604256) (lf 132506789388457) (lf 3539301)) (node (lf 127005338427555) (lf 132506252353681) (lf 1974385) (lf 94568469331996)) (node (lf 132503030849709) (lf 68725987057741) (lf 7986798647) (lf 138550948364346))))))
set_option maxRecDepth 524288 in
private def p2482595 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x25643c884e709be1df43c78987144b17a418f8a23810a0eba4acc38509b60cb4304898b012e286c003848b09aa05d4098877d12b213b43c74a1b804a0c841a14a0d910e286a504ca0d14121e324cac621132928365068612944300140484a1f8022004c06183bb067d28762e285d710ca105c50dc3190751286610c8205008d285e2988a10942b0df40234a1386a2266c1d44a118a820d42506ca0b0f2e17bc2f985f50bee1e443c58783088228343af809d141f0cb41e34a0d87ae1e2419688e4941717c430946dd80a2077c02346878d0e1b741a44a0994120f643af4a098c2617bc2f985f50bee0f4c3c8878b0f061e241c28a07813a0cb41e24a05844a08fa501c47f0935280627d832e93ff19e433987950c2e1e5a4fec6170c6d27ee112824513f322f431b49f78e421cba32bc32d1316176c26a46558cae16c432a49f58c3e0a2a4f9c5b50b76194a4f8c49d13df223c11f49ed8ada080c2d6497983d2077c0d846eb8d2209142dd85bf0c720e7c39786e98e421ba2348c6b30d6e1a34348872f0dd625e24f5c5fd059609624f4c5bb0c71279e221804693cb079c0d849e3863e12a24f0c55f0b11277e19683c893bb121c25549db8dbe0d224ecc60704d1275e17282e7008d275622086050cc923de11988f693a7020421285e505a30e141d642cf859e0b424e8c4370ca5273e26d8612939b26dc06441fb83f6011a4e5c6950e6a194a4e4c5db0759271e311862506a1261e2808986938b108408f8934936f1e543c68379022e26844a489b7008d270e16d82dd008d27060d88131036526fe1668268937b05cc13549bb82ee011a4dcc203036126de101894e936b08e411b80069367053c0d749b1927e0c024b8c5f712e126be4348612935b120c25449718c2621a44b849ab8a9212aa4d4c5f30bea1eac19687a4934f0c0449f8246934b14642d449a38a7612aa4d0c20b0a8616ba4cfc157041606ca4cec60705d609a24cdc35f06ba192a4ccc17b035d265e310864a932b15a433149938c0619924c8c343068a0c6c1c04949808e080c0d881b303d225224c7c6fd0c262636347872293170cb430483c49313185c2958636930f0c7c2f48959029e2616003898380f226061c483ae92b317a44ac48a7914e12ea4bfc4e312fb1b54180494986f216a42538346843f17ac0af890304a201dc064892303b6087c2f5815f1206252400384af095604dc18d853b0a5e0af4023835101f218c4148497b8c3a18e24bcc39f0b7218e24bbc7130e6125d62f4831f095d25ce0b9823304d525c6111824292df11fc26f849c92db0b64303866292d7090c4b4c88f0939259e0b8804685a30b44023496582ee25764ae82d512c7174c136496183ba257e07c804692bb0b54132495b840205dc0d8486f8d1e1ad237cc86f0df1256618f8947095d255e100804692ab1c344a9c72d0df125460a78006929f06cc0d8813102dd25361c383ac92970d141a18357065525262ed85dd090e001c03b8066928f17a42ed848712660eba4a2c53f041e0de433f85ae92870cb41a248c38c0a0f0a36ac6d51186184a4a0c32d09a924c603d8930927f219c367493d80f2031a49dc4df0c2524e61bc8344926f138c309493586f211ea499c079000d24c61c480668df71c8437d492f901204a4416492d82520322495c7a102521e9a494c087018d249e13f82810f4124962f385ed1039248e280828102be06ba490c2150b59247e29a88ee91470b14451491d8596194a48dc26704d6040c052491988320eb248bc8b1060124561c283c492270b2417d4911915e1c32385c90b0e15243e03d800691db23b439a46c38d261b0a486c8fd04a1242e39b873492130b2412c49078e421c7a450c8a105f5241624184f509a1240e1178901845a001a47fc10d060123f60aa8169000d23ee03d808d000d23e621a864e91ef08d400348f5870a0f0a479c73b11e31c8435f48ef8a8e0d42476c7370d9923ae20f840f06a123a612088e78d261ae2472c385077d238e39b872891c301e41c483ac91bf0eb41d48079002e001a46ec4050c71236e093804691b31a5438084bc91af085408a831291ab089c162825891a717fc25c85bd04b5234608a8125008d233e0a1823e919b00e402b48cb829208fa464c1190256011a463c47f09712316111825691871a4c39248c18a7e059425548bf828e08fa45ec87d0e5d22ee34886ea9173089412048b7881622d620b835091670bec458c6cf115f1cb439548ad913a1c6a455c38f0bc122a625c88a78dee229639b8700914717fc0f882f71143095c44fc6cd113b1cdc35d489b800200140b648998e0212e244bc2fb112b1c7c449c7210da1224624d888f8d6a223638986fc9117088c12048898d261b52443c41108460d42436c86d0d5d2216206841d06a1220e20c864a91031c6c436c69510d921fe1a7843090fb1a34359487b8c3a18da43cc37f042e16b243bc22704b121d631b88738c2621c6395886f8e5a1c72436c6bb04b121ae206835090d31c74433c72d0d612196314862b06a1218e0908113008d21860a6815d000d217e03b800690bb0f3c1ec876e90b7204c1e7881490b31fa427187ea90af20bc271883090ab0f3c4098853863e0ea2428c7e3079e1f92427c84f106a138c41b484f89d2137c41e484d8fce13a43f5484b83ea0be2424c14d000d) (ReplayFast.packedGroup 6 0xd42437c223047d1a9643786a494ef18dc4888590923705cc48d46018c0209624bbc20d03fa011a37ec9770df929d629086368d3701ec47e46938d261a6a539c12914dd29c6447824494df175c2e2847b06ae0ea2536c6210eb926364c686a48d1f1a3c3524a6b82f6099a351c6a30331224e27884aa8d47224c3514a69813e09aa533c5f70fdd1b86370834894cb043417d4a63894229864a986a094bf02741e240df80c2037a52ec09d04d1296e1618266908317cc4204a59813a09ec1344a5789ea12aa52ac2150b5d02de05b81a894a7140c2d74a51812a001a506c9c70c46175c2e28a0c8ddf0c7400883688dc705cc13346898dde0d2434486e281bf03f406f4a4f8bc6175424288850c95293619184ae8d1b1acc35a868d0d1e1cbc37e8a4b8c7616dc24d4a49844a233a523c16112a1236e08b88da948b02741358a43818a032400588f6948302741354a3f8906182419684f309a928f62ff8256947721a41204a398c16183440c83cb104928de24d8a358b6e18da519c4e1032528c62228a18945f087c516c869047d25662088958945701bc1234a1d86c6143c1a84a0980b60f9c06c49ff824a084c1418312939b21c431b49b782c206ba4c3c0fb00a2011a471c5d711c50c9619283a892b30e1c1d8494989060c7c27984ae91c70ea43118625116f0c941a8478d8bd2058419484ae8d1715a430185ad14320b7422286688b37232423b421f941225640b7419f8a6216920b7c78d09b6087c0b7878b065a18240cf879306f20cf41a284a50b360d442b18489099d166e18c831b0f121e3c1eb84ed0ebe00bc3be44a5887611a61c583be833f182419684db09d213bc3c7877d090613540ba8179033e1e241eb875f005e0d141a1837b0646011c0038443071a0efa0cfc38511ca17a418f83a908c20cf20b7c21f09b60f441e5875f0f1205bc3c984e909de1e3c3be84830bd20c7c4c38161095d05be1e5878907a21d7c10f86110f1a136c1bc84690f1e13b43be802f068e0c6419084a502de171c244848b116e001c03c83ac82df0f2c3c4878d06f20f443af802f068e0c6419084a5068a11a40b788b706a2067c34587970b361e0c305827b11ee13440d8826b0ad6085c34ac099008d1a2e3018569143a19cc21e86608b371e341e8875f06f20f2c3c48469005e0d141a38321063212940b788b711c61e1c0cf86950592166c39b868a91c719fc094847a8d2b1e341bc802f068e0c844ff86170c3e11ec3ca8785024e179414f83ad017a26da2cdc6af0d9a166c23d810b05f51a2e35d87350ca2156426882590b86088c1d680870f01166e2cd83ad00d2021c44587808b37170c2f684d10f02166c11181ad0377050411f419f82f605d40bc84cb0f06001c03c83ad033e17942d685a90f2a19cc33f85190f2e1e1c164868b11c627f20b7c78f0ac606ec03c816f09a205ec0bc8783033e16b4339867f13fe1e5c3c382c90d1616a433c86950a321e5439486368d171aec12e419f842e067c0238117019505be03c80050ac6170c301860b099a0eb43cb878307ea10643ca86171292146429986350e561a2c367816f03de08543c3896785920be20b7c1b1035a0a040b749498b4a16a423782170406030c04980468377158c003817509a217342e986030c161e5c3c189490b4a16a428b86790cfe082c0da81bb0f2a1e1c3bf87850a560b2411389f513fa238c36249498a32143c2988533027e1e543bf88610f02088c4658691917a27f2252c5d10bb60e241c3800706a205d42b184d088d3120c2f4831f095214f429788b706a20ef61c383a8843f1e3426d879109c6137c3c9878f06f2087c3c5832f07960cf418f8788843f1e34271879306f2137c3c784e70efa184426d8a2b0f120f5c3af802f068e0c6c191821f0b92176c1c5838d06a2001c297814f0955087e26d878d06f200bc1a3832306360d1451583bd043e170c2f185eb094a1e543c08691086a1104221843b07761e5c23484310c2e11ec06480c30cfe09ec03487870f060b2411186530482244e39a87370d5d1a461bc83c3013a026c3c182230d2211e423986730cfe27fc1fa87970f0e0b2431c88a184b222743944691805e049c05c8948877b173c2438485000e0d4404b843b0785087e26d878d06f200bc1a3832306360d1410f83bd000e025c348844308760ee41a8852f095611a406480c3034a01742d485110bc111a623481270b5e1bae10180468d2300bc1bc84db08e211cc1e186730cfe042c08b81270c1a1e5c3c389490f060a041648781094f088c45043bd829e12ac2978351087611c423985a1022e049c4b381ac843f1e341bc802f068e0c8c18d8315068a28ac3c483f50dd6146429d853f094e1e5421883e107ca0f9c3488007043e0ef42f08139035a06bc2d080b908f1087e1bc802f068e0c8c5158789062a1a4400383c30c1a18143c187970c2e18d4395868b0d9e244c14089c1125a085c10f49138122030c085812912261e1a348c0970786174c30680670f0601a403b878104461a4412046eb87ea1e341bc802f068e0c8c18d831514561e242558141029e057c0038781012e27343ca843107c20f9c37583c300d2174c03349cd805e1e341bc86330cf216bc10b81a5139928ae1c285e9063e0ea445b8a298a5e289e24284a892b328241e983d9079e1e243af878b070a)) (q (ReplayFast.packedGroup 6 0xf2c3d2892f8cee1814220847906b20dec4328ade8d171e7457087ea8cd31afc50486771286068c1eb83790cd21a2c1118767025211e422086b187961f8a334c3790cee11540a18ae50ec224ac27e8a3108f216b42d783e10cd11a2e35f8a0907ae068c4a1868b06f22b3c33b845507ea08f411f86af0d621cdc39686bb0d422ba427e8aed0ee624bc23c84410796208a574c67706f22bcc2d6856d15d20a1c3b3877511922bc41894af386f207bc51881930ec12bc61618a3c8d1713dc3454aef95021a3411f4aed8a561a32572c14902861ea2345c5690cee2b943454aeb8446233a54bc5f7152d2b3e26d8aeb159e2ba62b281290cee2ba2575c4db0cee1d84273877506f21a2a574c379146211e42d783e115cf0d8c1a84acf8cee2b3c572c37f08c2270c3334acf89b619dc2d682191432270c2228666946304a433b8a3108f128264a181a30d7e0f5c3b587a10fbe2b3c0a185f710de1ac4396871d0d9228244064a1d87c20d42504c673079620141bc86050882199423c866103d6236a4a1c1a30d7e0fd450e8a090f42250c339880d15c3149c277863d0e561ccc39686d70e3a1ae430985b5119d250e0d186bf143a28243d083f515c20b8c3f8861d12852b8635f8a1d14122b3c303866508822b561e58804959f068c3d083f50c2a18b44a187f0941307141c98633047a28240e28633047a2b52504c2d904f219dc09483130c0e19943318461088a077c56c804d019603240778059057e21fc504809104620a4400181be943b181c0d186bf07ae0fd43b587610cee0b6450e86650c2a18b43b48943958629220d1c6bf07ae0714319823d0346181c4a18acf0ed60b6413b8ae115aa1992570c465088a0c4c4abc21312ad2b3e13d8acf02520b644ff8313042a0804570846115b12b8630386670cca1764288826702f615e256dc2e905d6011a56bc37b08f12b3e13d8607079620140178441013a03241e181270bbe257a4a1c67708de1dac13d83cb100a00bc236c09d0191068e35f83d707ea068c236867708d6250c3b54ab3808200a4559446d95ae0d6435f846108da068c1eb81c5072618cc11e83cb15c22b944028283005e0dec0658acf138608040778ada95cb0d64230846d038a0fd4319823d0c0a2b9440687df10ca149c111802f06f61994330863d03d61ccc02386d701361ae4061806904812b96236828315ca00a44ff80cb05a603bc15f4ae5850611b45678201005e24b4571c09b008d2b863b5876f10ca0dec3028adf9386199256bc1a30d7e0f5c1fa8ad70ed61ddc3b38527044618f4395873307961cb436b876f0e3a1ae4220824108f201c4091821e95af068c35f81c507ea250c0948ad70426080456c4add8ade0d4256dc667057e21fc3168993932615e256cc479088a011a4a1c80d0fbe149c2fb863d0e561cb438e86130796136c2718805101600bc4a14ad78c6608f456b4acd90e225ea0d1c6bf07ae0714319823d0ce62b3410a837903462b5e094828306260b4c15f80f1159e2b4e014805683470de43398a1d03460b6c56841a38ce6068c0958478943b11041e5876e8cd30d8c2b2835083470854339866908ca0f842228313008e15b44f685ab034628740f646698ce62b4c333c6690b9a199a569c56d15a52b563168865083e0afa569c67315a3232423c4acf8506270c1894acd8d7e0f5c3b583790ce60f2c4028503088227b446d847890ff0d3443f46bf87a61afa530c72f14c112ce4e08006895b12cc2e384ac959714ac2938836959300a402346bf87ae201c35f87708d9313bc30946bf8d7e1e9c36482790fca215e111814310de1abc39b86bb0bee096a364c6bf0f4e1b240a18633072610b408e8857062607bc14b87f714921ac439689b78d420642436c4fd09511b2616182d305b21fdc3f28227149217dc43646bf8c66215c0e283f5047a26dc3f285f704462b2416182d30fee187412c86bf0d761c8439b86c90e5e1abc145863b039221ba564c2830c660e4c216811d13fe0c4c10080ef008e031404d843387962082216c433069610b24dbc28305b2181c4ff89b702ee011c04c811504d20c4c11881a1057e03bc06049b78c0e099c13685d9013a026433283e10899215e33a88569323009c4db485787ea20c4293863d0e661b5c35c872b0e5a1c741c9863307962084564861309b6215c27784e9065a1e9c4168283005e0d144c8835904262a142194ac98b6a17dc2f988cf11961f9441787a7105a05ec51f4ac795860902562c4e70f492b0e35989f70c712b0639b86bb04b52afe30685e0957b170c2e381790ad6134255dc217157300b40d84ab784c606c255ac6170ca51b6e38c86da95670324558c0cb00b202a2557c17b155b00bc0d84aab8e3e1c843874aa9867e28041a34aa78c0615a42674aa58c06122c2f04aa38b9a170c550c5410c95259613b8964953f12ec4528728953b187454dc4010c711b9e3738348953314242d64a618a3218f2519c47f09c228cc530849a952f088c12d4a958ba20ea2549c42507592a4620883f2951f106c1d5495f84d609a40f3895e951b0b5c0234a8b858609ba544c5ed04a20ece2ef83ae87570eac2e483b2950f17341334a85805e047406589c1150701f403a8006950316ec2de863b14ff1bf424d4a7d805e0d0a53dc2c5044e0bdc44f860094f30cb425284cf0912) (ReplayFast.packedGroup 6 0xd9410682ad114218cc1c9887f07ea10a4418820703fa1e4c0b787ee8f2719dc3168ad908c2264c333416f84460f2c3c98a3b0c2e1c04023878b08aa110c0b7470180e22b1a0b7c21f02de1e2c38d809b0e6e0f043808a0e948b026c22183c086cb18cc1c9883108520fd41b282ad052a0f2c5228945078e1aec53cc97b0e561ccc39686d70e3a1ae410f8a6780e222e235dc92f0fe90f1e11188810d760f1a522c633106208f4141802f0626032c496867700b22204048872b02b21cb40d9871d139d1fbe3f587ef0f3a185c36488710c7128ee3cb87b100e228ec36447938f2621140388617158d283e1968791097b157c25e49458fd61f74522879c8d771ca439587370e5a1aec38e86c90f3e27ac3d843c78ffa283c165884487830f042e883c686cb18cc1c9823d006e0d94450c9c3059e220439587330e5a1b5c38e86b9043e01c412088b904461f72440c3f512f6251239ac6170c710d9620f8429079608f43198393006e0b0c1fa836511021f8c3ee89c30c3a25ec3f787290e561cdc39687350e3a1944309855909b621643048a7891030b0c21483f50446283c4508223058625ec4e188010c2e18d429087f914ce1e7c44086c894cf0a0c2808a84941f088c1fa87fd114225ea36cc609141d0d9611e8633059e00de418837b0056015c1b28039006e0f8423c8309125a032c02c80908d0f1a1c36c49e783461d14319839313ce1d32522cacd0d9127de2f88a6691d70f4c1eb87708f7b051c3df4429885223ac1e987bc91d710a4319839313cd10ce1e98432919b27dc4bd48998bea17dc3f144378fee200421b87f48e2b0df4466442987260de444c871511d610a41fa83930c6608f41438a4502462bc43bdc3d70ef61d9c30b8223158d2916107867f062611e408382ad052a0f84179843103d61c7e2a285aa8853083c1bc867f07ea18cc0558831085211e41f08aed09b6184c38f87210e5e25ec14a89458c72185c400436580ae0d9401c843091d719fc10783790a0616bc2998945005e23ac1bc867f0b5e14641fa863d07ae1ccc3b386d704461ae412049458cfe0de410785030b5a2514522815915da06b41f081e915a129161bc85030b5e0d8c1c98a4491d723ac578c07100de1d7a522c32b068d1c5644c83790cfe0e4c31987c70f6a185c2f8822307960f5c3dd8763106211e41f0844314322bb426d850309ee13f430987990f821efc38d814708fe1cdc4b88715072a170244cc67f11322bc449783cb0f7522661bc867f072618cc1078a4515ee17dc57c83cb11322bd457884df08f211044124af989ee15a42d64af78cfe2bc449786b095e70384218489995ea083c1bc8af311d6088c578892f08f21e2c1f0807115da0d4412084f70a8a1abc41285ab0e6e11fc2ac889895eb208c578892e95e7159429985aa95e3119409588c9138615b43334ae195821c6a522c4fd128a279e156842c92f30cb41df468b8d4a064a0ddc0970785068e0d183d70d1606ec3a64571813a0f0a0f2c26904ce02644dd41bb8c660e4c21481bb03c910a62f785f10bea17dc420877b10561fbc27b883108520cb404e857104f229141e3802b0306279a0ddc3f50e3e1c9439086d70e5e1ae44f486390c7a185c295877b107613f446787b1050600bc10a81bb036520be04a80c083cb07141fa882f0ef6185c31c87330dae1ae457881e50ec2050c309824715c201c4091875e83cb0de433f83f50c2e18e439986d70d721ca439b87350c6608f428182150b5a2bb42ac840f07ca0f9c328875f058601c40f282770482088c3b341e58626232415f81e512f20a4401389b495e320bc1e98770905f0e4c31988310c26136c1e983cb15c22084214882f09ce2bc414187a695c30f2c26d867f06f211e41f08aed15c2050c27684e707c20de433f83cb09b62bb457a8af706a2158c2d2852f15e6208a57bc3cb07a6136c1fa841f128605bc19680711056091c561c61715852bd64128af388862862578c42d0f4e140c10a8a8495db16b42d78ae986c62b8e284835095c30854102821913ce1e92418c11d025210b2406c01501211a2e0d183d707ea1a2c4068777108a185c2f886390e561ccc39686d70e3a1ae4570883d07a60f2c41888270252184c27387ad050600bc06480cb013a01a4445885895c30e4c1e983cb1062209c3098609065a129431984db0ae2250c01784310f5a292414b87fc959f23dc1354a9785861564328468b8d162822214c609065a250c2148a7787c60f841df4a3182f628fc3b94a0987a61d4a420c5f110811a2e1eb873f0d161d322b8c609065a12944a1834514f20d44230837b0ae22b8c1e3494386ba0d6419e492b8c120cb424184cf078e23e62ac88f88d17068c1c9868b07960fd4293863d0e561cb438e8129038a18cc11e882b0c2e17c436487a5005e0a0c06580c900b224ac43f8091002e0054554836b08d60d641bd8553057e0b3c18981ef14ee136c27484ad104524ae0178129050603bc065468b82520fd4293863d0e661b5c35c868b005e0a0c065806911160a0c017892d013a1d2242bc2d705aa011a345c12907ea149c31e87330dae1ae442b868b0c1a09e404e80c9018a009403488f71172091c1348143059a1e7a42bc3f50a4e18f435fc7290cd31cdc35d8a9683470f5c1fa86bf08aa068c4a18a090cd21a2c42b87611256))) (q (q (ReplayFast.packedGroup 6 0x1f7430e87ec974b0a4414b80d8974717043974ba18dda1b4a5cfc1e1026e06fa375c2170dd52426111890892ab255424c49bf846226fa5cec379068d2e6e4d78240973311d423d844510012e5e205843d08e92e56388835d10a52e4e0358240972309e442b826704d2060c34a4b8f845209d41354b8d8c1a027448a4a3390ae0c4a38fc14503e6148c519437784220ddc38f4b8b8bd20c7c5c384ae971311044724b878b8e176c1d74b85922e18f25c1c2a90f092e064fe89119222162a5bfcb770a562234398863696fb18dc488858896f714840a38b798c6e22f411f4b778a562c4a5bac1e903092dce0b286ba9183121c4604b71813e0e344c548ff83ee23fa5b7c53d16db14bc1a84b6b871e08bc2f04b698b9212a25b3c5590c9d2d9624188c096c728fc3fc4b618c3a23725afc1f1032d2d7627b8b5b8c16122c0c084d08e0b02840234689858e2ad233fc2cb0ca114b633f8752869314b41a4870488131a2420449d985b227625acc4030a4a18d25abc25b0e912d5624184f309552d4e1eb874e962f2c5c3924b5185b227525a7c89505f12d361c585e093bf18244ef4b4b890e12c25a4ca850e9d2d1e0fb82f8968b16cc3094b438bc614ec3254a1191de284441b4b41856e1d0259fc5f70f912cf6112828c9677043c17d4b39858e2a3259bc6710eb92cd60a08192960718242798b02966707bc0c94b318a921d12597c2c70ca52cb61638afe91db23b417d4b2b890e001a594c6ed0d692c9e2af85f90c9d21b618d886c964b0c6c27984a8819b033421a83f2964724fc11f4b21858e299258ec8b9058e2c723dec1430f792c7e1ab8350936326c445c4b1d927e0bea587cb0f07891b9637286b49637050c4d34b1988fe138424d4b178d4e065a58ac61f058e17ea589c14509352c46284857892ab25542c54b0f8142113c1df4b0d80b2001a585c1e7030d2c2630f85fa960f208c0a287ba95ff187c57f4b05899e13540f4857a96070cb42418a3f099e07a42bd81850a1204c42554b0183be15e24e8c61f058e0be44768afe8bf717ec4e84aff8bf2157c3284afd8bfe2bee2708af788fe12ea2c8c36b0b212bd607f810707e51f0e50887c295e3188c31288ee95c3153429c8350959b1b3c43388ce957b0f0c1c58350886f10dc4f94abb865a133c548c5db077d2a360f882f893f7051451949e783e616424edc04104392726301856f099d228e41684ed0f4d214e2e285d707591e3e2e389c8841308240fd477190ba20841e887708e6f088c46282410e5b219c35e47278bd212142f0472180560df402b47198bd2214a38bc5e909611c4e31e863707f6101c30c86e08e2317142eb83ae89af1df40a3878e89a7134c2e784d681ab035400347038a660d4237ac61d13f51bce11388a28d9718944f346ad8d961ab234cc6cb0d310d2637983488d3b1bcc34e46978e321a5a36bc72713b51a9e36b86a68d531b5c35445c18e421702363c72d0d8d1bb638987108dcb1c4c38143df8e6e0f7a2e0c7170b81120637a848087bf1bb41ef43498dca0d22495c4f31255079613d81e4943f002450f485587a62152539c41714e529be20b8a6e8caf182432b4a798be624da49dc5f31275235e14188d69407140c55d49e7870e2a424adc4df1405256611389ea929309dc4ad4923805e248a460c5eb1181228627c8abc90b717a44a4477b8bca2562219c43310b51ae63a680370ef62b3435c480186f6011a3fbc2d90cea0c4a395c55f118d1ae61e983cb0d72101453c88a10fee1fd45468ad91002185c2f887010c720884111872b0fba1cb43068279013a1c7413480c913ce00a442b4ad98cee2b4622084748d73087c3c2872514f21b5c1cc86b911712b3614a874c9553182419684ce94fb0cb453e4701880a1c02546c67f12692a161eb873e940313b427788369397156425c46c58e6e1b124b0c05112c1264e2de849a9103027c134483190ca0d4421e86648e2b10d44e54709842207fc023409381260e3c033470780561c5236fc54b0a6e0d422b0c3490ac21b7c39387068d570de4239469f92161c6a0d1c6ab0e121a7a01bc1a3006e1d120b7c35915d900de0b783f50ef61d3401b8a0088c70f2c1eb876e87cf18340508268806f00dc10681fd0c660e4c216883104f22a340238099052a220423180c502120f9c02d80dc91030e4c319842d006e081c0fe820f041a2a3413c8047052a026454283f51102264c39585f10e5a1c744f34a858c0e11144ce85d90cc928ee1f283e10cc9283e45e8246806f00dc1fa8a01852a228653c88a0925b176413340378c660e4c21683f5106209e401b8313052a19dc33f846b11021cac396871d125a264c2f889e794f2184c3fe84ef0f3d264e53c8800925b09e411e8393005e24b4065809d012a2aa400b8090806f08f41c98633085a00dc42b49458ada16aa497c09d078123362778a0a91430f5c3b4487f805e032a3f7ca0109a11ace46686b28f27185c50588710c691dee156874c8ebf00ac42b46bb8a7e12b2214c1390bc10f1e11183658bee2b820acc159000d05be0d1874d13ce05bc1b283d70ec50d961fa82ad14f20f5c3b382230ed20f2c1eb876f0ebe01c4380877b0c2a19dc16989d482df1d143198393106205bc44c892f13ed05be3198393106210a41fa8365040e0ab453c816f128a0f2c35d83c682df) (ReplayFast.packedGroup 6 0x2fc63028bf093d707c44f54195828e0652662c4df198932d665a86b494f7043453d42f18c9a0bc24f5c967116227f2456c22713d622b43094cdf828e27bc58c49cd939a2ffa4c7c4e30be6263c63f4c8398f2320c02347ad94021eb266ec7d309da1e6a66dc71b04bb227412ac25d0b6a095266cc6b510fa22343978a3699af00dc40140b98c1606040028bcf04ce02e40524cd58c1606045e780b504cd334e3d180370f3533463d184ed102d0f5639f83d50e9d333e02680308e5722943954909913a2422666c1df0af5332e44a8a0a97fb2ff43094cc988ee1d4a516cc9d044628b2617cc2f1415331e43482468dab1b5417c4cc58c261be44ad4cc387b21de2660c7d703ee1e6a2fdc6170bf532fe2d88636997b219c45789e9048132ee27786fb120e126c2d986c899731a7c2fd4cb78b5a0d6c2d34cb5911a256a659c52f095506ee1c681ba996314a41ff863c995f31e4133813f03c60bba656c60309a6133c2ea848b12da2f9c0c24cab84f209a25ebc15117ad2cce27081470d1e223458c8519166616ba654c6c30dfd24262fe89088e0715143814ca7836e14cc2b18516994b18bc287829096d3176c5b44ca38bd22e1c2544ca193c60c7c5c34c9f8bca10443254b0d850600a40604a078b8e2c3248cc60d140d155e1c289188a9f153c1a6855691f3182447c4c2189f2308262cc16118b1250613b8940961b176c5864c4d8bda31325d7c005175d2c3e3068b0e993b17dc3094c0989e630225c9c2251725289e2f48a2698bb140462e49198bca2462625c675189531ae3038c6a980718146014a5f8c1a297a449c4831125268e2f189a2964b120c592486d8a7a21b23e1cae10f85258e3068962981f13dc6074c178a76305a4e4c489139117362e685cf03c607ac28b4c9b826e061a64cc3e108a51a960c986a5047d325e3538192992b020c649c15d04a1324661180a8991f0c7c1d746fd8dfa18ea5e8cbd10751323645e863c98cb02a40644c598a020c8c6328c590959321e10980f298bf0b341188266928313ec305817b065a250426a82130402321a4a0c17b09f6317c4a049918a02264262fc5dd0b9e05ec27d8c5e991714042544a27863e14045134c898a42148c640cc810fb1321e2ee8c8590ae0f9c0234c83846205dc16f8266961b0ea41d680171619320615787b298ff05242918c48803f084c00f81b298fb000c0058bdb002e06cc25781db0906063263dc48b02ea134248dc00512352f9661a8be498f309ac081826694e3148c0a48a71189131de11a80a498eb1e2c15687ba98e70e2443085df04a131c6209835098df0ebc1d6831507ea1264636c6fd0c7931ae0bb82e904cd31a60d5800d0361246e119891a8dc708cc3714c678a260a42632c02706460d02631c17b04d5318629389fc98bf099c0d8802d10ad23e61968aa911f20efa62ec02718b705840d94c5986b60e0262bc35f0655315640281f50f75314e40581f50f8131461968342989f0b2c57f4c4d921e0eb2625c2db0ada198a624c47f09ba126a623c02f036503ce01681b2807701f401d80f2988b10f4315866498872efc0034c41846606041354c3f818a002c0644c3d801e0caa61dc1ab009a06ba61cc07100d61db2534c6171535258e11a8a6884cb258c13245b98b72193a61bc1e303ce04fa5a6c62b0c0a2d3202dc38f00b60fca61ac6190a3a18da136c2830426080442b8047013209b2619c095127930a653f898897cf180c61443fb87f62f9a5c8c60b17212eae5d5871a98630f3c3fa4c2f90e227f24c6c98d033130b64f4823e98571be424d4c298aea0b6c331499984f626625c4c32d1711309e0428006984b09ec04c80c89847032c07b80c6984309ec0bd81b10196031c07b86ea92d30eb41d48069062a25a412348838bca220a4cac66d0c06265260fc5b30b7a13b40a38a2d0c2530760178344934319e44d04c1b847e16f424e4c198a860aea60bc4f1182b120c609c5e3095130460a384a096cb13c45b24c0f8ac612245544c0d842a09f40d54c0b8ac612242684b6389de2d8c0bd879e96c713a45b14c09890628fc5ba8aa8942b2be46008a14980f2f8c31b4c05865a2e32601c4410ce619824f1c5e913c530062b486030cc2041c3314bff8be6139c30944b98b7a12e25fec71b113a09725fdc1ef03612fe610585a68a3f186428f863697ef1edc29587f897eb04140514bf3862a0ea25f8c441077e0f042eb838d0146040c3324bef92a612624aac52112a9095e11186c304ad2fb604083aa97d717441d74be987ee2f9e30d863897cb18e431b835507ee1b825f1c5b709312f8628d86190c6d2f7e1d583ad06422f761c4800697b7002c00a81ae97b30f0c13581e7020e0bba395c4dd0bf21caa5ebc163000d2f562ed85cf14bd2f4e4fe82c911652f4618a8498979f08cc305818104dd2f361e283bf020a2f2e02c80a297930cd40614bc786ba0caa5e2c14303312e8604180068b1b021c1d642ff85fe2e842c64bc3870a0ea25e0c4890bc12efe04283af001e031a5dec4110759288e1908a2285ef0b0c17b4bbb8b5e16940ef857c9633051c58c4bb9927e09025dbc5230b151cb611188be84b71cb412d4bb583e227ea5d9c08512652ec6194801509592ebe116827312352eb61ae84ac9757229425d46a38d460c025d4c5df0759268e27f89a2974f)) (q (ReplayFast.packedGroup 6 0xb6444c87e90fc211042058847916a18a42b786608b370bd401b85f30cee16c42da85ef188a12fc22089d50cce18a445a8817103215a45bd881a814718446958d210cee028c16c82db0b362262051c6111a56028c690472787ae20622cdc8c915a1028e33b85ef188a12fc4ea862901460d4225fc5f50ea1028e2208677014511de3148cce80c701bc695861105ea348433b85f700c618a431584bf0cba0b6416e82db06a2011c4648a6f06ea1f8401b8476897f3484031862b0c5217142ec85f70be601bc695861105ea17bc393859b006e22d41a888190fc219dc22086670aea232425f84788b3718446958d210e4e018c31586290b8a17642fb85f30bde0f5c42386770882199c40c87e106a215d425f859a908f22dc5e147279a42018c31586290bea01bc695861105ea0d4442380370e4d211e2fa8d2100c618ac31485d70b8a211c461c3d71025211e45b83a88e4f105c40940638c2234ac69083d70bee02ac2f7872705b222643f0838500c51c9e2fa85f30cee17bc4ea86650cc6209456e8813088a15d4464883081470db423840638882230c33b89d505b20b7416d80a31192018c56c8b970e4e22d2418c41708f60dd402342438306011a037cd2b0c2217bc41888470cee17cc2fa85f700de1fb441f882905b211044ea85d712f101be33b862100de11044ea82dd05b6232456b804680df18842fa85f30b6a20944118d37028e13b45f8881300de090c35a888d1a160abc3dd4bf18c4219dc2d985b50562220c3c5851900d6126c447824092d70cb45f848478c2234ac41885f1108e20ec2fa814709da20ac67f84190bca0e144b54831815608f469d83d7106112fe1ba835b06ae011c4d680a1097e09ba680c6770bee17cc2f785e305622d4456e844113aa198416c82dd05a61fa4241856f06a210341c58b4d07e6019406b4add8cee17d42f985ef1132209416c896d188a2b725a8c5e3083a3402418c8310b8a175c31086290c5620741a888b7082e0ea2418c6770bee17d441887ed16a220a2418c6770bee20c42ab89d505b21f82418c6770bea17bc40988991a3a220c16c8535106134ee2fa85f10bde27dc420882b108e120c53685e3145e33fe1eb881e945f10641c285e119fe2f0a26bc4d7145d34e619684f309060e2c1c6800706a20c8c592835b095e00341a04d378bea22644138d358cea15a44b64d1d8bd2108c680c547132d333e2b7896c995b0c7c24184f3182e278c413891f070a104438c4c03890e17825dcc675065a15a427b8cac95f30864405c37d15d91846308880b07ae1e8a4d4c5691805218e2fa87a50bde26a41df480b8c2234ac69085f50f4a11042f789a911c918462fa85f31a5634842f783d70c22202c4028b89100518466908d2b0c220f5c2fb85f50be602ac2d885b50bde218c2208bb91a6e19cc1bc847108f20fd408586390e661cbc44488e7120e0c0412081ef00d62be410f841b10312ee62f78cfd1772333c40c8d351069333e220832d0db223941df84a50fc2205c1c680a109e628fc4e48183030200861a880470042001a431c5f50be6204c4128ccf1a5233f441146118c220f5c2fa85f3015608f42f78d1d177234e468088630aae2062680c78b057234022abc66f0aad333e2f785f30bea34dc1bc8673047a16d44128ccf1a4a208c28c814709da336666c823e9a6f209c40d8b891079340668087ba9a3b34742fa85f30bde34dc69cc81d107e2e244144d378be617bc3108d390882198469b85578bca155a69cc5f50be6204c44c8825104e10644ca8379126a0ba457c898708e134de40c85691035155e22083850832155c4618d0f08ea0164075808e999f204c66788269a3b19bc339884290c719bc31089d50882115419688e517e20ba43c48d1d10c534d66898790999f17a418f837909fa0d1c19e8ccf065e0e142208d13075e230c0058d3380b2023a667c85b15f200346674d258ad213dc2d2442787b20f5c40a441590261e241968427082a3492698c2c313292a9e27b8aa69a5f136c5538a009a5b0c841d54d2b87b21d4a563c3af07ea01a45634d298b6216d4279848310b6278c0a0851916f11e9e1ec87a69a4f15041b785a49a4b27241a8477181561dc2691c31906a134862f8875c9a3f1cbc5ccc5b114e9218e4318b989a3b205421087889a3714645be4d1982620612680c14303e2340268bc56909a1345615787b491d331bc399806911d11ef657287bd0f312fd65fa83be953716c454d4d13883634461c2871898a3120c29f89e29123224411f4371804e0c74628402180420c741b883469a1f0ea400b83ac994f0c8419e43eb87d617824b5c5b30b6a0ea44b583ac95872b0c11f4b0f891218bc653496b80d20c544b5425f961e0cb448a825f09a9342e2d98d0a9a1b13ac24d4d0b8a4613ac5894d09809600c2683c323000d341627b83790679340e51f825f0db134062da86a4977316d40358bb911fd33fe1d6801711ed2c8e2da8b23060133f62d885b516f533ee18f83aa99f30b1c17d4cf7846209aa587c48b0bb60cb44c588e5161e0f845034cf583ea33ce16282f894b318341188a588b0f161c17c4cf189d23272677c5f310e9149629284070c7933b6293863699d70fd439a4ce9826e0612673c90b15693396114827504a1338e04a826a99c3050c1234a5d8c1a29722e7c5cf027d) (q (ReplayFast.packedGroup 6 0x16c42da8659082a201c40484ed028e135c407823f108221f418a872f0c720fd41fe840110062fb43c344d78cb21054404814709da201c2fb87df0bea20145488d2110820c5426b8621070a17941d7808500f2001c47b8aa489af0f4c401441594121c1c32c8a91031e17dc2d885b5082a1a943f387e10fca1fb42768147047e210443e83150e5e2a6c31c887909ad1a96690832d171a2f5440b881d19fa2a9c40d44158e0e1964548818f1a4217dc2da84150fce1f843f2814713a608fc26b87a710fa043c0fb86d105f634c43f544159a4218840c785b30bde027420a88a3105a20540a383850bca21041e18969062a111c21183af06a2021424486ac882b34842d985b5065a24645c68bd51a5e17241c58817028e08fc35a888d093614643528997082a03843d3842b03ee0d64692881a882b16d440b8147047e1ad4446818f1a4217d426b82b9082a1ee427b8d0b10351a96690866d0d4a206a383c659152217d44118433028e13b42fa88210b6216d43838829047e210443e83150e5e2a6c31c878b10f30fd45f64707828e13b469085f50b6a08fc420887d062a1b44383878b021e1e9c17d81f70586265441341398bc6120c1968c0909e628fc4e4813902622d344778b548cb3282432c4021813a0cb448c8b7109e628fc36c89c90716060c0c0844b0041197648c8b7109e628fc1c58181123e001c1918b688cb32a4469085f70bea17bc32e88050fbe1964401465d952217dc564865d0fc221e42e4891890f317dc3f08d21065a24642798a3f1392060469c465d952217dc2f78d210cb217a432e88790fd919762fb85ef1a4219643f289d30f0619743f58569136519760fb87a70282216a32cc385144a17a4241809d078623dc2f086290cb2197451d8bcf12652b262fa8813159232b45674ac98bea2a445648acf9a5220a2564c1f70bea20842fa885b063e050438387a70f152b1e29b87169523018c39f495d84f223440c1895c8ee309ec0bd8771159d2a3e13d817b04c92a2e69a8a190bb2267604c899c947717a41d783ad147622da53fc88f1a1528be10c85ae84db05ec13681b0942b29fc31b43298652059c38b4a138056032a4f8c4f917f127b631584470cc126ce24184f1155126ae16182fa92f3178c0ad89aa92d70c6c2574941818a032c04d8ac88d4b16d40a381f709d61a92496c5d90bae09a432e83c28e0f10945f642118422046c38348e9830213520f2cadb03c9230e0b989b28037058401a801a9107010c09748798b6216d41c28719063e2b1a420c5b30b6a27c200ec01d019520f601580468fef244431b47a7821e2c8a3b8c02304f605ec132826b0f622f6c4b080c08e4f008c61f80c712c200540d445578ab2132c5458654884f141c2b042ff915e1cd2031c5ef00c6109c17f85f30bee1e9c33b855710c61fa422082d904ee199433385d90c521dc22abc5ef00c60bfc3d384270cee02ac39384410aae25aa393c6770bde1c9c44c47a78bea0bfc03185f113ee21044a0882a8ee331ac64285791192084c3fb472782f60b6413b855704ca099c2228c768aaf05ec16c8277125a199217fc2ff0be61c9c17f85f30bee1fa4213884110c6110403185ef070a0f0c05085570ce6140c1bc86eb08e2102c576455785fe109c42088630be608f40558557107e1dc441a85b30b6a20f44278b990a421ccc39788e70df6090424c806900d60c5454787908ee30bfc2f985f70fd2109c42088630882018c055823d0bde1c9c1c285e90786027c18f8d130a021c641d784170816023c1a884850f190bfe17f87710bee0f5c3f0477b8c4219bc330477185fe27dc21385ef1712226217fc77105fe018c0bd84270bde1dea1b8c46310250bfe3d385e90b8e1dc417f806302f617bc1b885f5084e018c2d985b50bde20a441187ef0ad2209c2748b990a421ccc39788e70df6241c120849900d201ac18a8a8f043d1fbe3f784d88f4f1dc417f806302f6109c2f783710bea20a42fa8d29104616d43d3856f0ad2209c5cc88790e660e1c47383510482105c18c806907551e9e27d85f51a52208c2f784d10baa176c43c88270ce61e9a43cc5b30b6a13a45cc852111d11e9e1bc8c0110f227b402347718be233fc2f885f50f4e20aa17fc06302f6109c2f7877112f20bac17f877b8ef6110427d832d152213523bdc5f511850bfe4bc85f5084e18cc03180ab047a17bc2ab877b104e19bc31088830a32106440282c309f6284c2ac865f08ea11c4085836b06f60bfc09682b918a9284e2f284190cde188433084d1087a176c2448a1292f317d4213866f0c4217bc4ca89d50cc6311441385590ade0d445a8882309d225e444188c292f316d428c854d0f7631540a4858b165208fa3b8c5f114da17c467f85f10bea20ac21385ef083217941c28a2f1a1e122c5b88006884f1dc421348b58a6a12c2431c5f30bea20923d8c17b18d223da3b8c5f30eae17dc3a487710f4f348403185ef06e305ec1c28b71065a13ec1df84d51392111c245800706e20d423bdc5f5113220a4310866d132a300417486eb14291ab647b85e08c23348c19e459b89060c7c4f1877b123d028e37386ad03f1018e2f8861100c61ec42fa85f70f4a1e7416c80a30cee11044ea85d710c5028e03187a680df2e4c3a540638c220bd42f78d2b00de018c6908677014617cc2fb80370b36) (ReplayFast.packedGroup 6 0x183404e838511ee2f6413443a7827626f41c9869f0d161a0c4b6870713da0f3c27387f50c260e9c39282b311122ce43dd47078e8e1c1c4f6496d9266172c4dd468b827626f41c985e512661a2c15b82b513da1d8c1e787f50f760b1c59d81f10da2274448388271276208c29d87148d171a2c435c3cf0fa104ee4de8a5b01021a7c25a8aa502760f3c1d3c7a514de21c45ff413b810208c4306809d070a33dc134886b078604ec0be82c305c210d42278047107a18c406485e100a60e9c1a3896d139d2a9652d8069137a021c040808500f21a7c54883cf0f4a1f443c5810f082a0a8c3dd4a918462183404e838519ee001c09d89a8951711fc2708b7694ff0c7c27e833c94e71ccc444881494df20a4534878a94b71a7c11889bb12b9290e1e7881294770f4c3e74a09804a23da4dec3d30e9d26ee306809d0097031c062804b12bd1a7e34f874c926702744dd471589fa328234fc3d304ea24cc34f80b5137a1f3c3e580810c3e0b1c1e787810fa22cec30683850d9a1c541e149bd80d226f43cf87a3163a0204087877c937b01a45ff872511ce24b234fc93307a609d44de879b0f9e1f2c16383cf0fa2183404e838513760f0c2f2843517fe1f6434f8ab4937b24cc1e989bd0d061d0c383cbff0e9e282404e870694131c74457872511121c6c48588c98db21c4439a470797fe1c74457872511ce222438d890b0e46139c3068915137617a446489f90e6a0fd438383ab0ff21ff41998331166527e63ff883913ab051c50249bd92660f4c4ea809d0d1727b42738bff0e361c943a7890b11121a9c4de868b136527561e989d50f4617944dd89ed879e1e924eac93307a6139c5ff871b0e4a242c44486a70d161d3c2f289b3137626f63bd87629377183448a838507860eb41d783e1066a113c07d80c29367274c15c86a4926709d43a389330e8526a631385e50bc126562f48c8e92d30a8c3bf493397fe1c74457893312d21d044c8ca690eb525b639288890e36242c55a82fb021e1e524b4c4e717fe1c94353868b127d25761e787508f13221c3c4493f85461d12499c2a117fe1c9435388e90e8924b645c874a91df1c6c392890b1112194c22dc45b05f523ae23f84df097523a60f88143032123262af88d89147052c10481a8910703e444182ee80370c8c00d8c590dd63172442c9bb04c921e630f8b2e8ec7087c34f876290d708c467b8b0b04d1211e0f08c9a90831e2c3dd810f102920c629d84fd095520b6163874a8a9315245a548218c1605ec5c78095045209d42f3886104a120560f88300900f01dc5d045fb8bf60f4c40947e58e361c7448588af0db21a944c48823162a1fe23d3c27b02f6182c01784fb133206c40a081ef047e0be41108a5a8ef7043c67c874a8ec71e2c58a87848e231d2c383c2c719f2116455a46d990522c543ff46ad8d2e01ca352c7bb162a1eda345c1f1178919c660f849a8b6b001c25fc60b188111de26a84d309123332234c5610c9d10560f88b1a87fb050c502893f16710d5e305818305be09ba135c27302f608a4245814d195d037e3118bc081a3122c4744021804217cc3ab4067927a031c04288f7137a001a031c0d100cd00862fb80df0bde348444c80630ece00843ce832d005e13ec53e89c9068a0d5c1a8844708d1037e54885ef097e027406f827b02f609ac2ef8918864f0274621413982f6264447b40df80421d0a01dc3d30f45008609c80df0042348401d867705ea17dc03185ef11321d9c3f6844102522b6401b87e1172e211a09cc0211a4200ec33b85f500c617bc16c8c45027209e4193809d125a2752193c0211a420b6403185f50076037c33b85ef188a04e413c812906262a2c23b85b10b6a20a41a88827064e204c3808c750a4e27e44674327825219dc16c8a7317ce19942228830827319dc23b82d90ede0d4422089d50cce15d44648a6f1691037e0108d21007619dc2fb80630bde037c44c8767088204a43bd847908ea15bc1ac886a81bf008401d8d210c42340433b85f50b6a0b6469a89d5104e208c0a382af047e29fc3dd403b807617dc3a4403b87fa008469085ef05b209e420a8d2100420b641fe827902720bd42fa85ef105219c42ec862d0c5218ac6558b9104ce0d4404a80df024a0604003803b10260c9c0428710807717d42d885b5006e1c0401d878a8ce310cc2fa8139105216c42da80211a4234dc5bd8d291045105604e8cab12ba027452143fd827200840c78d210bea018c3b7877907fa1dcc67e8bb90eed0ff60318d29082904e6010818f1a4217dc2da83fd0d1619c409c87e7028e08fc35a888d17721fac6858d14827334840c781388ce3348401086710c4217bc16c809d04f225b465582650bbe132c52f468b9a42188401085f700c616d43b38d35055e1ddc3b184ef0cb3050c0f9868b119d1056475876c87fb348401086710c422f9c0c785f500c616d42f788991a6e1dbc41082d904f234d433288d1055e0c4c3dd821d119e010435a844d111a0f841f48d0b1046178c42a402187fa2a4469085f70b6216d42f78415097e110401086590fda1f9c0a38cfd047e1fac43e85690ce626a439789ed0c5218e41a883f506e611c232ccd21097e110426bc09d0db100862fb8a910e92348401084be882b0ff45488d210bde188433784bf088219842b7857511b6221456843fd9522))))) (q (q (q (ReplayFast.packedGroup 6 0x6c4de89d30e92087c484871a95071af446248f381360f02455c61f12b223cc3294239847222aa539c2c904ae1cf455a47c38a621f0a537c1f11669296e42486129413178c5044a4790922ffa504c32d0c1213cc2418b03126620c2031c07500c5129e08784a693f301c444549f391661cd24d9c01b0e9125b62db8c2a80c708e404b80629297088412c493d959a2a32499c4d5099e04c45ba48a3913a2d5a424c2c919b5210616487488db30b2416387dc80c70e340314159829605622a4c149048d006e00d875c874f178c2a4413b845209ec01786d90fc9006e09d802f003608a409d827b0db20e9c3f2c0870bda094464a8848874f21041d3443384f61b641a1894b04f61f921d3c13b04f6006c36c843304f602741d389731741210630684328db301dc04a80c6896705cc451401b8ea604ec36c801b0276210419784b308660f3c4128a6f005e22443978823120e24ea259c01b10820cbc09d827b079e10cc4148825010200bc44886170f12308c41184b309be209c48ac52110e9210609d827b0c1a02741d38973005e26f449e8c268aaf17942ab401b9082006a476c4f5148e2662420c13b0db325740bd860b04f602744b18a8f12e61c9c003401b8036178c2f286d9094512ce01784b280370f3c00d44b38a061bac50d84b28037210400d48c9805e224618f85010685220e37581b0908318343a847e59186341a2abc0811525006e00d895c864f140c2ab401b827609ec04e802f003625cc19386d98db21dee23f805f89be2eac309401b8276006c02f832f0eaa00bc13d850111860d141a18323000e23dc04a80c900a6257a02fc02f04f602741d3897300be0c9c251c3d3102d0c9e04e8385127a0c9a02fc27b005e027406484a31106258402f8c5d127a2a42251c27b005e0274064826904ca177c47b81770786261c62e405f8a0209ec017809d019208c43138a5912be25840298c5d03660d1c04884a300be178200dc13b0eaa09ec01787890a02230c003877b00fa0cbc611801a8f13025403a80c68ef72a0c1d34711879e208a344c5bb0b6e224232ec4850a2d17ee15187b28b6b0bec36686cf1216219c4f9823e8aaf0df41a244c780d2091a09dc75302761d3212fc09d137612fc403413b8e86097c09d84c704ea01dc04180870db210cc04e85b4898f097c09d84c70cba0f4c1e7861309b613b427785fb0102021410f88f70aad19764c883d30e8202043a74557821e02043ab85570f12208c62888268aaf01e4042860d013a24541c28007078610d45ad8cd50aae0b0c47645fb8866206404e865c898f04ec2fd8711098e17ec12f80690e361c9448588e7125a1a22263c5fb0276131c388c4330e221d8e1e7861309da13bc65688228e230f3c41244c78bf6097c09d87250e2202041e784c70f151c462fd84328db30f4c40c46a58ab219522fdc25f00d204ec1da860d013a26f4040808500f20e1447b8007078610d42fd86a50db2087c59d86cd0d9e242c433865313e6187c12087ca8db31c943a0888916751a9616182c719aa1fea2fdc9a90916121c3c88835098e13b4392861284bf1d0c2fd825f045209d44dd84330bda094434fc5ed079e184c276869f10451a2e0b481550d15166e1e786130b36209212fc5fb04be04ec3528433079e184c3fa89330fa2136c27684ef07fa208c4138c510f75166e26d84ed0b351a962fd83d302760ed404e89330c2613bc602865d89b61834668881b13160cb460785c901a234e22fdc25f0e361c9438e890b111222bc32e822904ea26ec35286d90bf629a43b145fb8e36242c36c82290e3a22bc1e9873507ea17ec2f683ab04a20eb4159801907121f94383c155000d17ee2fd82c70fe51a9615b8763056a043c40a86a48cbb1c94444825f0ef61c74457872511121c6c485825f0e821974464825f0e36242c32e86890e4a10cc38389b28d131f2c58a87d08cbb1c6c485825f0c1a027432e83d30e9e0e141e184350e221f2c34487d88e230e14392888911ce1c6c485884107ea0eb42f4871113f1210638e88af0e6a1d6a32ec9d31379097e118825f04ea0a7c4dd865d053a0a6c10f810f079e1e265378a730f751976118827513760a7c38e88af0cba0f3c3c447c585361f123c4c0e114dd1976118827513760f3c14e878a84bf04ec3c48a0901c208c41e983cf0c2624cc26d84ed09de19743a7825f14de208c413873318a22224420425f8c16136c12f89ba8cbb13b426d896d0c16136c11889bb04be19746684a0993220f3c50449918e3a22bc4c84a098e4a131e444810f07a60bec16187570e9e1d443058231013a09bc48a8385098e26a23c4c3cf0f1208c409d89330c1628243e889bb0c260f4c26d825f0f9d282609d87891266087c30984ed09de0f4c1528a090866208c41384830bd21c5418f886d0a5e31c41d54a0984620a844dd84db0c16097c04e87b9103a334438386170e7a24aa4b6c4330b37166c4114933904a184c27683d3106a20642f489328f130f3c4b6874081bf0e4c1c285e501be1e241d6496d8e8e04ec3a887250c1a02743ab870707a625b41968914939f307c24e496d85421ee2474c2a10f891c1e35388e8827704ec3a9469f82d2055418f868b9302001a1d3c09d13762824063413b8e9a04ec4de869f074e01a40438081010a1a2c3b1810f079e1fd458e87d08d17) (ReplayFast.packedGroup 6 0x24aa420c4ef0ec120b621c85810c261c9444482f903ea24fa2fdc29f0bf51b560fa86d48b030b243a4882d0b020b0c5ac873e8b030b1c3a5858108722104426c8010c25210627782a50ef916062c08840897b27cc30983cb09b6213442c84bd0fc5160616385810e952d8e30983cb09c61fd45b187fa8b031cfc161858116b32964593c3cb0ea1160607082c30b02200639286f18d4e1b5e5e087428b0308c421c862713e619341c986130796136c27784e309d21e943d58a390f52297448c84831a060cb45b88aa90716110c58280d918cd12f60178a3f065a0d140bc8a45100110e63ad87590c2e16041eb82c9097a2f543a482c705862ee44fe852108721b5c3b487fb0ff209ec09c8a6a8daf0b0c1638bb913fa14845f684398e6a0fe45f0861716b227cc22a84e30c261c6c4858b270dae1bc41e5843897731ccc397888911ce241c30984e309d22fb43ba87a70ff52e8638d889d1741055e0ab8744897b0f5c25e45878c16099a25ec617097a16065dc8bfb0c6e16042c34bfb8e521ccc48588890ca2161417c4bf18f020a843d94bb98c2e184c38d890b0ca2184c3928889177221d25c0c5850c2512f65ea89f305860b1c1648bf1097a138c2748b810fba2fe63c1829d0f912e065f687750f961e1413d802f171112f6309871d115e31845c08bf90c261c7445789fd0a421c6c45284bd17d92fe63e5878505661eda5c0cb810f912fc65ea82c9058e0b0c30b88dd07961ca4397890b120e184c27184e917e21fec36c8b630fe92fc61e58bed0fd21f9c3b387c90fc617ac51f892b04560a0404b8c9502ea001a5f6c3cb072608c451c877504f629641338a3182f620923bac7751462118a2c0c6cd0da2242c48386510b02184a5f3c09d12552f565ea875897b30f2c4134bd597aa1d0a5e0c4ef17812f560fb86c909de2c5a5e0c1f7032d29063068a40977b1b7c2554b198a322c625ddc29b0f751e4615987909773160c17c4ba184aa1d225cbc39d048d066e0bb819b0b5a16bc298857c81e7140c37580f3008d2e4e0b981aa9347057c4d14b8f805e30825c6c02f1272031c04e832e85fb042c46d82fd02f22fea5c4c11f00fe032a55dc60915752e0630b8c6111ba1ed4159878296f70cbc49c49a38cf2268a0aec02f0a060de449c8679173a0cbc5bb815d18ae0cac1a68bba96ef140c01781af0366076c5a8c6eb11b6026c0644b4d8052032a59ac1f5176d2cce064817711b52ca646d80c50196026441e4b238452183404e89bb12e6201a49cc5031271268e29d8a4f13452c6e00a8006962b149c2af8b8096171ebc52c8b03879620a256ec79f053a1df256cc47f09c22c4a568c269013a1e94567c6e3000d29ae3058a6a954b002c00b8b9c8f8b1f143ff8a93856a1eda3e2c29f0f8927760aa89dc94e71fb413987ae93e7193417a89f2813f0e3404f83c2934b15644d24a47865a1f8a4f9c3d711df006c39f48b5880a27ca36dc6db062d214624284aa8f17232c2958c8c8ec70c7c345885a8037006c3ae45b5810a251a22dc6af0e52222c22bc3990e6906b60a581750359006e00d8752886f08bc03b825084b3121445a40df8bca0e1c5de401b8e9a26f406f801b04b210dc22b88510eb60b2414085ed010e116c39a83f5075a129e2f68c7288af17b43b1443784b226f400d845710d61d2416483cf1052185c4e98a9308b610dc3c5861313fa208c04084db0a32328222bcaa50e8d10de30b88ef08b6184c4fe8735092a117c22b85b484b3129c4de808701be0a0414f8a47003629cc164802f0196042c17d86cd113a242c12c8959086d1d8e1c287630fca2b361168a23000d1f9614087e495930a04043887e94e72144523c2810bca0e1401789291446025c48187e49413043c17d89b384ba1b32253c747094e257222dc7290e66242c444845b156926a644e8958927b137c4634763850201dc04b802f018d1a7e15a87c881bf037c3a942578c2e0b2412b822314e61c94399873d127a18e44fe83db0c261b2432884030a0e13b41a440df81be1d322cdc48b046e26a206fc9bd00361d8c06f859b13da214443583cf148e021c41288290d3e208c2768a930c251a7e549869f10b5166e2cd87428f17087c65c878a8b3726cc16480df0ec626f45238747010e336c2cd48498032001a06fc763137a006c1c280df10921e743d7879b0592021c2f683ad07ea1cd4484c25d0e51212606f89bd0ec6006c48482c910921d6c4e9c10f080227ca424c2c913a6212466d821e9093021c1c285ed075a0ebc1ae8a4708262824424861309da28041a88c0f1069282604383850bda323a4e9c2c90f02274c66e8bfc93a702044a5c385132924261c287ed0f92021c2f683ad07ea265439a87e70e5e13b4483861281bf1d0c00d89bd0bca0e143b18ac90592291c06f89091296184c2768cdd106a021c304898b065a0eb404d88e50822113a484cac9148e17941c2890914121f524a5c10f112d037e4e98781043e1e44043871b0c12037c44e894a9593274c1c287c90f06043c56487e709da184c3928889102a0ad43da4ac98bca24260438c8e8ec7006c4848aa513da26f455289b30592291c12b83cf0e4a1d8c4124aa7879e1eea552c01b094e2422549c617059223ba484c74912121d6a548c4ed0c2524261648a7304ae1ccc22b8734894f006c3a482c9094e)) (q (ReplayFast.packedGroup 6 0x209641f85810f5d1dd616382c317da17c421c876f1052209413a87750c1612f25f6c7690fea2f9e114827514b92cb626e8b2c978316f424f4bbb88762af25c7c50706912e2618f85e90a02057c2578b8b090e23ea5c0c3f908060d225bdcd2307512dce15087b496c70c7c1a1833d009e00c4006800b17152d1e2ed848b15a12cb62af8b348c031df41598798884f089c300435593fa1cd41aa83db084d2ade0a48ab695bb051456e4b298a7a12a2591c6310bc12c76086806b16392bee5dd87d095ef0a843e04add83e21a8a568cd0f1899274e16489d29507219c5414ab78a5630a2552c485196516d618f850112ea16d45c54a938a061bac4e04a6f822e3092533c17d04c929660428d2c946319e45a1499984f60b8416f86eb11b6011c0148ab70191224e24184f1112612a4068884892f300bc49c827b13322ddc197485f84f600bc52c8a6b16f520d627e802506462e72263c8e7098d0076042801c8f6f0bd432687b704521d0c28a8c21004609ac528482185ea19343db828915ba182c0bd8c2100522fb23dbc60b00fe01dc041877d000e13e40bd826b029a30ec5f647918c2e08a42f8839311ba1ca439783cb1472242c483861309b61d5c3c889bb171e1e923c8c22900ee020c56882c30ca215645ad80068e0f1d0c5918750832306443ad425f810605a412841918e7e17c421c822913e6097c3c885eb0e0e1c943ab874116ca01fc3a2825102820642383c5eb0452087c03f811f171203141288025012a1c1a3c8c5f108721cfc12f87550be213b4309871d115e26243bfc74505661d020c8c6a703e206423bac25f0bf70a743a045858f221f0212fc617045217c44f9839311ba1ccc39783cb14722224483861309b613b42c285eb04be05945b988c104a20c8c42f425f845217ec12f82290f762a34161826904ce02540c08183000e020c59445fb904a1f0452e82c315191616114883504be208a219c73f0b0a17c44f98439096a1d0c591832f171a140c55284328b0b2ffc27385fb0b0a17ac39288890d4e1dd43bf874105662a343a2477f84520b1c3c2807f0566094453787b68eeb0a6c14e8b5f0efd1a7e2db84ba8d3b1c6c4528af68bf71d542f88bff0e36229457d45858b0a185c3ad458597fe1c7445788dd0eb5033e1eb80ce8b0309cc535451584e6182c631413d8a2a04f424740cf8be2033a2aec83d067d12f61188a5d04ce28c43d240cf8afe160434e80cf0afe160453342b985721d12067c57f0b02033c4d984bd0bf615fc2c0843905f207d42c2879f0f6e2a4c5e0855d0f951616067857f0b02187c12e871b0c261614328873d0d86256225ec0cf0afe160427783dc819f17ec067857f0b0210e425e87dd0e361c9430f890b1112194417c81f50b0a1ed42ae869e8bf715fc2c085fb0d3b1b34368889d120e095425ec61309de033c2bf84bc8bf7033c2bf85810bf601c417c8b470d3a1cf439d88e7120e222c25ec767097a1e7234ec071019e15fc2c0855d0b0a19442dd82410b83228c357455d80e2033c50587250903239c445874887bb336c5054395853e1f22067c57f0b021cfc3ba882117021b3436786d10d8a242c433890712f2241c5b186130c3e089459688b9072a13a43298651051a17042ae83dd019e1a7424049798afe10e410f8b6307960adc30f8b2d0ca610d449644f589ea25e25e0c4db09c613a43fd89790ff12e062bf85810eea299e425843912d31d1415c874090431dd42bf843910421b4448382a5043d20862bf84390b021dd442582a512d117ee2bf84390b02212c2fd47b389de21323bac73f0afe16043ba8b810f661b3436786d11216219c4838a0b07962d8c27184e90c3e194c21a882114ce24b63e884d70fa920865918757104605ec49147b38e7e2e0413d857f0eea160417a82f903de1ecc26d84e3155e2f040ad8c468f67282c39288e70f6601c449647b394161c6c48581f50afe10e43d982b50e8d1ece32682f50f6e1ecc59682290bce1f045dc826b10be20825c0c57f0e7e1dd42c08b8105f21b34368890b120e184c1e58b6309de138c27487a50c3e1eac5f387a8970315fc21c81f718021e7c35788670c3e242c38e8b810ca130062bf81f703ea1e7c3cc82b514ce3302541c5fd1505066e0ce819a886700bc219426d8c1609b25fdc521197522ae2fe88aa8ee3182c3b84bed8462320a270c5ff09c1079630381e494fb13ec53e43a782a60e9a0cdc17b033510ce09d843284db09dc13648ad8bfa22b2591c275164522ae16588aa8ec717a43b1426b8c1609aa3b8c4f50ee12f860b08c7c8e6f008439b44e189c2231a05cc23301712f562f98cc495af049c56b4327805a0c9a418c5e310612ee61408c94961b13c462849dd824a2c32462c021118924ae01086c8813f183404f48598bd6277212cc5e304b10d5e118835681a3182c068482d83c233a23bac82d09b6160421c89f305ea21643ba827b09c613a4495807117aa0be43678bed10ce0b8416f8247008e236c0a08029177230ea5eac4e309b60a8c5e04aaf84f6136c557884e978307bc13d8aaf18a52ee613180c892f3120c4bc492b84f627cc1e58bed05c20b7c02388db0052032404e829f0fa11dd627184e90ee9216642084ef09c613a43d587a9053e1e6c038885905461e6242cc84b0d9a1b3c1e5890b10ce1e94120809d0b76) (ReplayFast.packedGroup 6 0x3a43ce87c90fc62ffc2f587e9090618241968c0f10da12941a840e98be210e43de879b0fa22ffc06887d480c70b245fc82c30e7e1dd401a85f1087220d427e8617048608c412e81910f021f44068811f00c6027430687d5000e09bc4e684870262146407442e184860b840cd80710e66239c12381430e850b86164874907960b0c2f88439006a090c39f877504ba050c1708867115e115c12342e1828607c44db425d846220d427e877d0f4a047c04e860d01a2018c1378007090e04c4074853d0a5e2eec1a840e98462183404e826f108e12ac25685c50b920a4452f80e91791090e3ad87750be21cfc21c8243079600d4170825d0ea20f743a342e185c21d221eec28102be2dda170c73f006a1dd413d84ff106a00bc53788c30dd6001c0d880951665097612e845a84871cfc16382c905861d245ac874a845718942068a308423185c399873d13fa269432841f9892a27f20aec5f109d21b52088c2810a06267a01ac74f0eaa00d4088821104561cfc3ba8c0119b6271410f403582220844115803503f21cfc2f887751802057466d861309b6137c1e5824306f200bc4d083450f820cb43dd42438f56090c3d2415d98020444108822b006a07e439f87750e860f741bc8503005e0d140ae82e10d9e219c1e582fd06af052413542fd8faa0cb43e842e186f219e41ab415d8c9a0a040ae89b30a060de4017867905f20bf40f782e087bb17c426f8bfc86af0be417d81ef02160b8649a840d15d9090e1bc86790c12303c1968a45094a0d141a8883d0a8215ac2d24111842208ac01a81f90e7e17c43ba843904860442151c5f10d3a184a088c5f108721d6c2f8845519b6087c08f81110d9a1b3c48588af156a1cd421a83f50d55044606782f905f60444484898884870f7426f82430f5e20fc1e5802f054620a2121c9090335084601a874883f317c42768ba10c25066e30b88dc806b1d5439f80350be2033c11587750c9a066c38d8725121622244738c010486084406781f90292091c034874304f61e9c5c64211951a0842135c071048d090e121874707961c1a121c72511122a3438d890b0423033c0fcc3790cf20be417d81ef021624d423c840d086a19542ac87c30b55066e30984db09be13b41e58a3903f2066c3d580d10f49066e33c84db04f60de4017897914de066c44141f989b61eb44278827155e05ec19684768347140c2d64035806a1d52068cc0f12322dc4196838b1a0a0344003831d06a100d6135873f0be210e4115877508aa00d40fc82110e4a1c7444488e712a622bc12181a30eb5090e4ea84bd0ffd08462f88613043e136c26f84ed0796090c3d78c210421090e26d827b005e25e45378b9d0f122a4c42442118f561e643d28211013a0cb432b8a45048507e62f884390e8e09d40c8843304ea1edc3ab403584d61cfc2f8843904561dd422a849706ae1c9438e888911ce254c457851503461e5417c81ef0f5e09ec08f823d0be210e458582df05c2011c1bf802915a600e401a8503129d068e0678c2105f20bec088c1f90346044228aca8d097a23a43ca44bd89da2e5c39a43578c26136c26f84ed079628e41ab827b09790d5e3d587a5065a0de41ab892e892f125c3a344bd933212f224bc26b0e7e09d421981910be210e413a881884d71cfc2f8843904561dd4070826b1072185c45a88dd02160f2c39487330e5e208c4858889120e183404e83790ca2194c17c86130ab210d40f784db0d560f0c2d4838b06c610c2135c939092e17c413587d90f96185c42f8b6084d717c421c864d05ea08a413a819108661e4441f87af0a2a16041358099012a0bbc00388a1177124e649c8497892e1d6a49cc5f10f7a1f6430b88dd10bf0f2c394872f1216241c3298613086a137c49647bd846217c421c8275032210cc3c887af107e13e44cc858084571d3c164822b0e910a8e196893884570b1c3a5875504621dd416182c704561cfc52387bd17da300442f82a3138a1df42768bf0938b19e44e24bf18be2184c392871d11ce254c5f84c01819e1d623dec2310be2033c1618c0100e21d641bc885f0546091c433871d0c26136c26f84ed07961eac3d284d786ae135a151c2a30f7930061638a470e8d2fc6123839b18352fb61528780948f0a7c3a549f385fe1c72410c2c7058608a413a819108662fb2115c22b0ee9206641087568eeb17c432682f5003627cc3b6422b84561d521abc09d08860cb41ab883d0689064613a8433032108ae115873f0e9e0b242f884390eea1f2436c87ed148e1ed424b82a185421e0a3bac5f108721dd43ad82c70e960b0c118885f1032125c4124b97828e2e5c4e748258e8a0a843a044978c2e17c446e840500e2125a40cc6170be22fc466e887311b91dd62f88439058e0b0c3ad85f10c2e14ac61088750f963374118885e8457209430b873f05920b1c16185f10eea1fcc3f0822b103221d42958c009033137c668858110311dd616485f108721dd436c8a4705361ed24cfc02f133d291e30b85f10a5621d426f84ed0fd21e7401783cb148e24e23bac2c304ea2f9c2198774892f1c04399872f0b7e239c3748907048e0e7c24b8612984314ac4c481490e661cbc47386fb1196091c2de839b093d273e0a389ce904b0b241618779103a1fb413a8229086606444124c0185361ee25f6c7fb0b021e7a3bac3cb0ee9))) (q (q (ReplayFast.packedGroup 6 0x163e274858e925f088c3d5491d8c3a21d248dc4e319dd1f5649588690fa91cae0a4872a8d1b14ac3468a81119d2376392871d11ce254c46e49098c3a33b2474c02f013a11b44b288d091bb232c0a485231325236e1d280ca918b059c25848c38c1a15c245dc02f050606ca0fcc0210e3607e430948b78046316a45ac5e900d20214123894710fa298425448b38cda265a458c22f1261227e29389e69107187c48e488193521ca44c4485f8082013463248598bee21d2060c96511a20302428c52b10e9213e2958c06905f01dc4174847923623ea41fc4db12e920d61c9806387ae018a419c6df169520c64578953028a1952410c4ed028a20543678953115e195240cc953115e292a3fdc8710c791fa636f87168fab13bc01081430a4e08fc2dd88748f8700bc27d81ae894b120c52b4067805e09ec306809d00cd006e010838b077e1294223801a86c3004c1b0832a803f058400f47b189f21ec453547c1871a025c1e247bd85b22f9a3dbc4010f011bf6545852b0df91ed619d83ae8f5b08943d5c02117351e9e2e18a948f330b8411f47958b6a14043c689508f2300842fa87d08f13247c35dc31f0042278c25884db02821aea344cc7f111e1cda2deccd90d1216f450a467f8c3e19fa0f1c1e30a2d1e1e4528afc853b0a743c34783870a31ba3c0c5270c791dd61be85ac8b070b1c1aac6170be21c6c392871d121622244578ab50ca20be44fe858306a91cf630483850bc208b456841f98d5e1ca40fc823e8b0f08c42c34737844a232a395c52b13121ccc39788e70df62f0411f470798fe1cac37b47018c06345a374c38716d221b45b646d580421b0e27486128d77331c30946b786960d3c2a846ab89d61bec4838d0b0c25195e1a5834f0aa907460e882908023000400880a913b919562958a36818f3244063465384a208845ab46418ef218b61e888288c031da42dcc3d10fe916164b688748b031d8428ac3d10f49144e1e888048a0f08a41398c9289af18e431e861d17ed12f647e885a892f03dc0524477826204d4133445b824e234400d4457845209c413340ad877202b439b443987a21d42219c53d0b5d100e29b885083f708d444041ab987607ec0d543f9916e2ca21eec97b117a22e21ddc3630aa50ee617d889f11890ede0868740873f22c431e43998a422e121a4c37d14a50b8611182250fb90ace48f8a110a6220da142c0f905d9097629e84fd0b49095e4598636849707d43ac42439336151c60a422b8e1e2cd210fc2c50fd9086e3ca841f1065075638485aa834b325c37f419b845216043ab41918c5a1d72074c6070dc503462898b9e818713b43aa406381a2063c031873f019e00d43ba864d05ea1d642f1853b0cf208ac1bc84fd106a293c2d785a5106207540ef821b0082049c0158ad7126a0d142298641076e0eec1dc80c30192178412788f70509034606880630e7e033c01a87750eb203842f182f50a7619e41bc84fd149e16942d784ab095215640ef81d5062a03a415d89a30496093c10d88db142503a60a081ef06f219e4313829f0c960fd41e580e90f361f4401781a516a103a62f8807104d6269c35786b70216242c45d8479073e10d42dc40d1819e1d64031873f0eea27143a040638eb6185c12185f1087200d43ba837909fa018c07483cb01a2066c39487330e5e242c4448907156a194417c84350ab207bc2d4853f0f321eec5ff8abb0f8103463ba85f10e7e10e407483cb00c600d427e83790c2e090c068825705c206441298cdb043e2ffc159825d06922ad432884350ab22aec2c2434984a61cf439c86c3115e27f428c895910b230243fd425d8faa0bf412e8a3e85671eec15987d083231cfc0c882ff8f6a1e0c15987c8832306443a342e1806a1cfc2f88439048613f403180d104ae1dd407483cb06f22bec17f825319b60d2451f832d04bb3024522834502fe20f212bc6010f3503463ba85f10e7e10e407483cb00c600d427e82430e86095c1cc825d0e6a1cbc48387490ea22ffc068875684bb1dd439f83cb006a13f4170821f17fe047c12e87f50fba03443fd439984861d0c12b83cb05fe1d4212bc5f104ad0bfe3ba85f10e7e10e40748063006a13f41bc83990e3a0b8417f4399843e0d2426b8b7285c3100c1fc86170be2033c01a84910e361c7448588af0ca22e3c4fe425d8be20fd41cc86ab117210d467386ae81d3018c2f88439006a13f4121873f0eea0b2417083dd04ba066c1e5872f120e03a43da879d0f922d945ff87e887bb0b1c36c88210f950b8603185f1087200d427e861704ba10140cd870100e21ccc39785bf11ce1ba41cf826b062a0504150c6bb0e89097616482c70586018c39f8775006a17c421c84fd0c2e090c06784910796097415086d90fea027430680d10ff62ffc4e6871b0e3a242c45782e117021cd2150c2c909fa1d44150821f069203445b942a18e361c7445789fd0e6a0fe420182a08693087c5ff8af68543242c1648617019e1d441a482a10f690d262f88491013a18341a482e18a321414283864f086a0f0c55e831b16d109763ce825d0f3d018e2f8843904861cfc3ba806307ba0b843a143dd83361ccc4448a8d0e850b8654686cd0d9e1b4448588af120e2ad439a821f086a0fd408f86aa80c70b1c3a582c90be210e401a84fd0eea1cfc12183cb05c2018c0cd872f120e) (ReplayFast.packedGroup 6 0x1e163f980710f09276e02289da981f238c5368c0d80c61d3a605c5e3138e151c2ea831b09613026031874c980f038404748e38bc6188c44388e2980b0dcc5884c0180d21eaa5fec37b067d0fc621f847287d70fa41f543ef87de0fc42f048c189fe23025fcc37b025611e25fbc32d06792fd60af843697e7110c023883d06f60d125f8c5c7148a2fb6304832d134629dc6914beb864217441c48387000e348c2b18a388c230de421d832d134618425e7c12901892f361bc808704fe04a4062847b020a102c5e4ca1915d92f161f083e907512f061b9841708e12eee279848313c52ee619683be80a711d40298470957b2af450685310c952c7e1bc85ae86870d1458f8342975b11043304ba188e211ec07d812b173f011c50c856b0b592c46094847a8db7148436d468d82861a32428c61710a126de17a86b887f30d2c1fc40b7850602da477c503136d23a61418b1084270494109467f8bfa19fa441c5fd11051d4e13c88e884bb0dbc12e445b8086116a340c67b11dd115622a86808d071154341412f88aa04ba217c455085d10ae22a842a8d0b1154342438188aa0e02227c455089d113622a844c88a31154228442d88aa10b223cc4790ea511ce239875288eb11d43a9447188e21d4a23dc47b0ea5049e0938752825704ac3a9411382261d4a08bc1170ea5046608c8752887710ec3a9440f881e1d4a206c40d0ea511be23787528817102c3a9412982521d4a235c46b0ea50dd61ba875286ff0dfc3a9446788ce1d4a1bdc37b0ea50de61bc875288cb11943a9446188c21d4a221c4430ea511162228752887f10fc3a9443d887a1d4a220c4410ea50dce1b98752882f105c3a9441f883e1d4a20ec41d0ea50db61b687528ce719cc3a9441b88361d4a08fc11f0ea504860908752884310843a9441988321d4a33cc6790ea519be33787528cef19dc3a9412382461d4a33ec67d0ea52e761b18bac833f158c0cf4671804213b4309871d12a6051c33848ef8cda19e4477458f83ee163a5cdc53513c519c632585190ce12e5e2f1854713311b96304832d09a9138639686e509c126de10a8aac935b133c4db8509135923be3a983d9004223ba5c8c4850d752e3e1ec873e971b0cc41d74b81863e251a5bdc0050006023a5bbc5c317d52dce29084eb028e16f2456c4e7115902de4688177016e25925b8c609065a2f3243bc89d10ed2d960f4818c96bb140c6234b5b846a338a5acc6170be6137c4284b55845209cc1284b518c16317a5a6c22904e209425a3c18704cd2cd627e8974966705340ba84f918191c4e116814d04fa094236dc4e90c2621d438e85b712a622bc24c863d0a4a1c4c20286da9653060409f47c382ea1f0a592c50114992c460928b4c961f00a40d94ab789be11fc55b426d89f609b2586cc1f16fd09b6017826c961714ac0a484df0b79280e2ec8caa8f6305ec13b82151406215c3d848c986ba0d641a345b5863e17a42da88c9029e05841978007070a01e41d74b059896011a580c52b12712ab61418aac926f008449b47638906178225ec4bd00f61d8a57dc32d0f81097e13a822904bd2bde2b48660912b22546784ad780d2037a563cbf309412af62f2888716f52aee18f899e955f188c24485630a2d2aa627c867b042a14c42b185a6954323440644a978cf62a8254ac48b0c1608cc2f049af8042137c4d78548951f07cc5e2430b85060c2c4ab8a7d81320992537c27b146d29ae0a18c9694c309ec0bd87c294bf0dac44f4a57830225e454b826694a7021c168421384262b4a2a7c1c50a9d293e1c286090bc1292e0a48bd4830b076c0c2475791ee027413c8c3e878b2fd41e244b5896a2c0209ec4b50279161e2c38756894b12943ab473d8e7a1d5a3e1c7c30ead1ec63d88756897b12f43ab47018e021d5a523c4b51621090e1218756948b2d1c3ab4a3f95761d5a449c8930ead28e663d8756946f29ac3ab44f589ea1d5a3b1c7630ead06b60d687568b37166c3ab48ed91da1d5a499c9330ead28c66028756897f12fc3ab4863896a218a482c9050ead04e609c8756942b32b43ab49f193e21d5a509ca8f0ead26b64d68756942329f43ab426d84da1d5a3b8c7710ead1fbe3f78756817302e43ab49df961a1d5a4eecb0f0ead27264ef875691f323e43ab491992321d5a4e2caa90ead26de582875693672f3c3ab49a598121d5a4d1cc0f0ead26866058756933f305c3ab499b97221d5a4cccb250ead264e5aa875693172d743ab497996b61d5a4b6c9c90ead2286450875690b7216c3ab4951947e1d5a4a7c98b0ead05fe0bf87568307060c3ab417982f21d5a265c4cb0ead1306260875682eb05d43ab418183021d5a196c32d0ead15ae2b587568aeb15d43ab456f8ade1d5a2b1c5630ead130e26187568917122c3ab417b82f61d5a266c4cd0ead180e30187568c1318243ab44f989f21d5a27dc4fb0ead182e305875689e713cc3ab44f789ee1d5a0c5c4b50315061e25a81868af312d42bc418d896a063226cc4d90ead134e269875689a313443ab44d589aa1d5a267c4cf0ead15de25a85768ad315a43ab44c989921d5a262c4c50ead123e25a848e891312243ab448389061d5a197c4b5065d15f625a857c831312d40c444f189e21d5a307c4b50c1d24e611188cb029232d2447c8cb111e31fa49ac52f0b4924c60b28485158d)) (q (ReplayFast.packedGroup 6 0x9ec50d8c25000e255c4e0401984da02cc13d84db0ea6140c280832f003204d461980e9067e0dac0ce8133034e001c059814104da052c0f282c3059a084c19b87111942148c553433792b620ec41b870b0ff1084e37b890b079e20aa0f2c27b13fe1b8c22a86430f4d069e42b8381000e0d643d386e2833b09b43a9832f067e09ec619812906f6215c185846b0f4e2b3a060c27b018104ce13d82d90c0e2b3a074c27b186614042818753016606740d384db062a212419b83190266052c0f2821305b203a2109c75304da02cc0a08213024a234442b81ed0ab21c442f9847f115225ba109c13b0ea609b413d887f00d2020401f821310ae0c2c22a829919420f3c3e8882306bb1eec3fa832b844a29c20f2c26d04f604a45198c2511b6020423d8473007e19dc2298213069e215c023857703d904d613d826d01661d4c28185010032204c1e78129195e04d404c88f7066e0d84195821306960d740f2870788a611ca09ac27b04da02cc3a985030a0200641978129195e025419f8861000e0dec09a814b03ca1c1c40f4019865e006400a87b910260f3c094887e8f73296451988e9067e0d641c047079036205c3e787070f7128ce09480ca8343025403c80b68183259455040b784f60302059c27b016e2bfc0648c8f016e02cc13d8029034228ca57fcc8f02ee02cc57f4c8f816609ec6568957060a29f257fc09904c627fc02340b7991e02da185c27b062630944ab40b3861605dc34a8cb301660264023809504da2bfc1da832f02e6001c00b833f079e0dea659c30b02ee234413d8caf805e032257fc30b02ee1a54468817304da09ec01780c9184a025404e8047065e001c042801710260cfc1e9837a8d2b234413d88e90d2a0312185c27b061600bc0d4482b904e20ac57f87f495970f8422647bf91ee266a37ac7d310721fe43df8acb0de932b613d81a9016e00a45194ca1879e1d4c4134b8b8a022e2a56dc127022e011a15dc1c50575275e2e186610cca2b6c4eb81eb0509326e093837b08f1325e1bd847a992b122c0ba86e4859f0dfc1674c9386f211ea648c41911c12e0e1bc85a4853b2e0c149829c97072e0c3f84c8f84022342646c9270ed609f43b04b2582c22c925b2c9c116c9322e33d8b42990b14b4094831298ff14ac63f4b5184ee05ec5a84c8391a2032a63fc1490b790f162ef822f078931f626585a898f714044ba4c758a5618f2639c1db031931c62818379068d116e236809d08b6257a4dcc1791371268627c817b134106be0af85eb0502000c01188b704be06bc101818c97eb17ac1408bf491db179420c864a8ee31dc404a88ec98df0dcc1a841218242011a635c3f519912bde21e8af6961f2c3c02346a1828a07c441886a1032521462f8885098d30464221847898cf0a643f9499d84522672632c503042a2bb2631c47506b211e24f0c41d0c951c2e4f0870b15fd317e2fb819989d206643094c5b8c3a21620ccc7250d4e05140f9819882bb0b1c0ae4c598bd605944c9443186ba10c262bc49b12b611f45dc4c538c120cb453b48d38e36227445288d2956b17c455a4c51823204ac02346f98a422fec39786350b6216dc36186f91a19312e21d847096871e145a140ad859202b22c2c5f70b0a3272623c52b17a931161bc834498870dfc23c4a9d90e62a7258fc503163d310630284410cc928d637585ac893f21bc35a887d111a1cbc51a849e987710045614c2b881a10741a84c29833e10341a849dd8906158c5528a290a5e18bc28b89dd000204cc4244bf3926a11ec50eca1d08f125461f883c1813a254419683c103062fca3edc4830fb5309e04e8279025203243ab8c218056215c52e4c1f810e09fc062425b8446051c12d823e973f187437e47db863e17a43ed43f189ee0de44d18609065a2fdc4a889a5068a0c6c0bf8351107a29dc08b83f093ef0de4308484586f213dc196861117ee11ec1a2894318791846296812b02322e7a288c3d907ae0f442888611103e204c4668a0b17fe206c26d8609065a0de44d18bf706360d441c5843b077d184628883d107b202ac0c78bff0c22233450584db090617a418f8b63065a209c3edc86d14520d443e3c38708161c62308c611097a24ac3ed4797863e34445148c0e8a230f5c0c787970a22139c505875c8f2f207c6688a0a8a23144436483d107b2184450584ed140217bc4114611905621142f7c3850c120cb430883be8a230f441eb83d90bde16c401085f113ee1f6c40f882b107617b41c2832d077e10ec30888450f2e2b4439e8a4517860604691851109b11e5e29083f5083618d43cb87330e5e222435588ff0f8e0a9c408461189ee18425dcc2290c16178249ac56312692bde3018af68d0f18241c28bb8862f1a1c18b473d948a1cf2607c4171817102c1a84b4585a22384063449d8da2241c3678953168a1272471c43d06a10ff603187cf0fe61e8c1fe87b88f0b0914607874c8efb0f2c3e8424585561df412241318262061a3bec6230c4a0d443a382b11816050447186270efa219c38e878495e30dcc23d478597fe2e5a3bec23f048e08943c2424591c60aac5788c0b028229b431385d50bc6271c1588c1f0f361e7c3d1877d044a01c412288670e3a0c6c25484db14150006000800502d5307e4e38af10baa178c18d8c8a983726a43574c1790ae32aa60ac0710fc1) (q (ReplayFast.packedGroup 6 0x1d1201fc1c5007d06de0db87448aa707142a941d383a61d1229cc5390e8914de29b87448aab07142aa4551838a1542103c2070e8905b60e2816c82d707140b5403d838a00f210ec1c5043906fe0e281be837b07140de41c1838a07022a5c54b0e8915362a68744838707140e142bd838a0af215fc1c5057d14ce29987448a8b15143a245438a861d120ebc1d70e8905460a8874482c7058c3a2416782ce1d120e7c1cf0e89082e1058744841b08343a242ad855a1d12160c1c5058124c63028bac91bf01ac334888a8ff71fec30946c7863e1cd44fe83f50a322da438c429b85361d12246c1eb0af106e64db874482e312340b881b9027d1b061c288de8d331a64039463b865a182427d869515f6286c003446b80521e8c3d28385013a1d7c5df846b11ee27621b2c55f11a50a2e034892e8393139c2fb81c90c2505960b28087063e2e044988ab90e2d07261138364838f18741138a3d0d7a1b0436388af0d1e0a2c31d81c9038e064a1acc35906a11fa6064805901950a9e3f482a70f9d1fa618f87c70fd132861538744992b0de427e85ae970317a42ed8a231701323e1bc86790832021c649847101be045c2294b5784462d5a419c8330e892a2613f808711fa2a22641c8291a222072509c8371072205c41189ff8cf2204620c85e5070a284a157c3d7055e201440889ff1005234e27385f711a6184a15ac2b50e892ede0f98bb693cf148c4f34c5983ea13a44be417b887611d209cc17b02710ef62f283bc988b0de427b861092d717ac0af896a86ef0ddc3a24c418ce611043334c3b89ee2712258c5190a4e17ac2588a4d82ca1d120b4c16909e62932115c6ab045530a6498874487b70f6c204453f8a7e1d12612c8a5127b17cc49e49f586f227d20adc50102b622ea5fbc41d18512f8e20b835097530fd423a421b881e086a5bcc3790c222c6c59ec3e108f12c6e1bc8b1095ff185c295863a95bf088c61d4ac78a4e2de255ecc590e89054e0a987449573265467d838715cd1ace3598a04933b19dc315843d13392ab624580068bff17fc5604aa783e62c52550c8e719c12a5e0ad874494fb27040c6421b86a2107410d458b8a4e162a09cc139146d29c61bc867308e127d656d84788ebf02742e185cb04f232ac4ec875f08b50b2e11382cb13e9284e1bc8c4b157927fe2f2841917861814220866f11ca0cc423848c5918a1d124d6c483135927de1eb8764841f083c3a249c788462a5a14ac2950e8926ee200810f170907760ee8662933b2fe456f497386f225ca4c6c3790942256c18a897389ee2fda447c2af111e1d124b7c2af0e891526035854892c7271c4764121872a1f72089c113024125262f285d70c46189469183b08aef053c2bb44b989721eaa474c3d90ee5236e3538a8e91071464563461f82f22ab2146c44118822fe44e140cd844e0b2c30f828d019a220a45cca7705a11c2e1c28b7101be1c2a454c27f010e00ac64148978bda0c8404683ae908f0fb4080844c84b717dc12d483b8cf610644fb8c928e17182438546918906216c4f181410a321a4411f482b8d861484274871d10ea254c5f1465b88f6196c239481f9782302c238480d810e0eaa22ac281005e11523ddc3d700691ee63b187e4890f26343644237890e08dc2f047638b962ea2340c68116851b8630c861b0dc119a633486ae8ea710d4239472786f211e2283c7850a0d09b641e846c81ef03dc023417b82f613ec13647118a5a2c7a385c38509451c061198c0287bb0c7c1c28d11075e0fd403483dc8deb0e141c485d10bda08a4139886104a2021c423469589f632522bbc48718f5156e16380668a0f178c3b144a3865a253c4728105089d125e30c855b0fed0ef620883bc88d702743068385177e0f0c47b8a5d1482116c0f381071079115628081b287df14b4628831286bb177c2e88389070a125c13443379a1e34cc1d6430b8626048c15f42d981fa0fca136c27705ae215c4ab8ab884c7122428b426187de0fca0cec5030339084e1058b5c83cb103466441a789b6139c3808a00834309d411489ba8263098c0f38047107a0682025c2750452012a07cc099008a09d411480ab034e084c07c813103ca0942109c5ed0bd600d207cc1a701f207960438c0c81f303e404c8275018904c613282690262182a0d3c275133a1d720cec02f1889019e44b861280531d4403389bd0ea2183404e827b033a23dc014895f195d00a601481a1824e03220cec751033a183404e827b187e1c9c093826112bd06763a8860d013a09ec52e85df033a23dc1e18c3f0886049c442419d8ea20274509819d00bf11fc2f9805e833b1d44033827b14ba172c2ee88f7164a128a0a5c5ed16a9038e5928006816f1c9447388890e361b1467c80b701c622e2060c063102502de30f82c7167902ce2f68506803300bc059827b033a006404e860d12c602dc4b98b1a803300641e980c081df0dfc23d40c184f606740998957016604a406580c1012a00641c981a1029a203414b814f029601a40d8814104da140c077867d034e1bd43e8835d104d03be13d812901960c2c42b80ef192d069e1e58018834302cc13d81290196005452880c0833b02cc0bb819d02e6025458d8694833b05dc468827b019104d616c875c81d330ac3254019803203a43a7413385ae29f2074c26d00ce0cbc0d0894911a2) (ReplayFast.packedGroup 6 0x336a1fec7bb0e9d00d601a86790286103464941d98cf2050c2068b430921047e05583d106e100d6028867902861034312811f0bce0adc32585a3006a04b407d8470806b050c3128679081a047c2f3864b0b4607743ae8b43015611c421d8035010e253201ac03515aa1d3a08fc96107fa02ac56d811f03fe07640ef81db057619e40a1840d0c4a07743ae880305220fb4459c37908e1200e5a185dd0b96174c2ef89b5116608c468785190b3e091401a84d10f9a24e43ef43fd8cf2050c206862503ba1d7439f83fd01ea03ec23883f30b46172432543fd80a21bac384812d054a03ac06f83fd07ae200a270c175027d03de1338269030603da0a1c679142e13840a184910cf2050c0ee875d16861064498cc090e9d205e610874e892307743ae824509221d3a270ca0d11d90bde56d8940848b20243dd88168287050c33c857f05ee20ec12284df09ce0dcc15987a306f2325450c83cb18d21e92122c14309b619e449885e3048a090c2704931828625c449844e189c20d424b8c4db0cf20de45fb493185ee050c41d8cd10cf225c44228b1b1262208a4b8c2f7028620ec668867909da211458d89310f4920ee26d867908322d0c41d837389be139c3d442f7942e0bdc55482150286136c33c8c6f0b5d0bde0a186790afe137c15982f682870dcc0a185310c462d345a4414386e6050c27045678efa1d3a270c67909c1050e0948373056225bc298834d0cf2050c1bc8c6908f228642d58567008e1c8450f803e82870dcc0a18279003204a415886790a62188c1558b4d03ba0de464c8045013204cc0628c3f1442061a471c3cb0f49050e0ee875d0a62188c5a6867905560ac43a0829912de050c47183cb05ee1e92471c6790a62188c5a682f70f45050e31081430f9e1fcc60d8aea82871df4038814312e1188635887e083c7159c0f144e186f213dc0cf437386e619e4615830f15e20d421b9c621142e19e4319857f06a210741b98aa3168622cc471873f128a0f5c1e88af11426314418383110b5615642b581e909c2099c3a4494585561d1a471c679083a3012459c5cb0bb2192a408c2cb190918861a88a170c4219e420e837303ba2bc423881290232114c39f83d710221e8a310c67905ef085458f41dd85ee07742a088e283bb077431082f70cf225141bf89c3185622cc4cb85c3088a2c124a2c1dd05ee19e44a28c51185611ea4a2c20512890776310867914e232e44eb841d06e62a8c57881dd15b62d220eec56d03ba16aa4ebc2f706a229c43108679087a103423a805313ae22ca538c54105ee238e4718c2b14e1265e31086650cce170c2cb899692630f3439f42f78aca14c43108cb90e9e0f2c310867912621d42031c3790726018c3ae86730f5e07c40a18ccf0e8209ac43e86d1079620a422089f508f215b408582f71881333e1bc811f199e11045814ce78fda234c3d7421b81c2086a66bc7cd19ae203a2fec0210bfa1f2259fc021167d338e3ae8cdb806a1d32045c08b0e81336637287a48f7b08a4204899a89331c7445783fb0a3e254c2958c750c6e101c2db831709311e5e18f87c70f2d116e11487bd0c1a116a66aca191909333e3398478921b17ac48644bf897e001a60cc679183223b257bcaf70eb91246248875d072630863dd874c868700bc28189a30c120cb400d834290bf1fa442f445b9842116a666c11f0e81326623d8c9908f1331e1fa8401075602060408740855b0ab43a04a11881a05ea441c5e51106192a4c1c32314211e562f4831f13061e5265ac6091969331620d8740958f089430e8ac699833114649412382461d02213c829084e1ffa65dc9d50e950b2e17a8283124e1e6a0dac1b50595300e2818774969b19f44764a898652001a4c0c22d180522a618f85e9010e2604544468b8bd21a2c5a64409808622a21a9c353081132e633788ec929f0e144a74895912a33ca0adc20702b532d634a8afb000d008e0418023019532ce2f886170ab215ac32882c307dd23562fb88d49963082c58f482f84ea20ba098c22904ea00a407c8be702622902651c52d163529fe0f58ada9333229457e87549067051429588188f2f054c419443386e610ca29ec3790bd213f418f8a7f0f8e1e5c5148351065e14f44cc47978bd21e5a5f2c2230e91251e5f28cb10dc10a8629f82a10952328c00a8946995b15141a84c5780521f8a62ac77907ae207232dc41b0226196a53eca7d03612d1e0028235168d2f5e39f87490e9a00643a14aa589fe2a925e3c3a5002e2f1a5dfc6f5152a315c47d814116a92ef614d8ca10fe12eb60b1815117b90e660fb839896d30544424489b86be0d8c1d44745913610da0b2c1650e890a9e1538744855f0abc3a2415b82b61d1235bcbd70e8907160e286b686170714185421384261d120eac1d50e890ca6194874487fb07141fe49db838a276a460c8c10e89082610487448003071400041ad835a1d124efc9df0e8927c64f88744877707141dd4657838a195a44dc1c51135135e0e284d6896712cc3a241d183a21d120d5c1ab0e89100e201874481a30714068411182221d12583cbbd0e8913d627a874482b305643a243a7874e1d12381c7030e892b8657087448dbf1b7c3a249d9838a31524dbc1c5160d25de4bb87448d731ae43a247098e121d1201cc0390e8907360e6874483ff07fc3a241fd83fa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19e6111802115821b32339c4e90042237430944598e4a1ccc54d861287b723fc4be86cf115e2e62131c45907b506de0db8262856f19cc3ae414387ae00841ec83d1028614843ac877b0d49050e1ec83d100420f5c33c87590daa13a40ee8725185e16ec3a7875111ce1d7415b81428cf30f5c33c83d10d4b1d3c2f787508d232e8c31b467980421dea220c4410eb9196e44b8713000d183e2ec8a868b3719bc3834511870e102c1d644c78056049c06544158ad6079c26942b38a5a2112154c37d145d08862f6827f0e89086e15487408183306c396401d905a145a007c4db09ce13b427780c30436003c24189e3003a030418f899f0eb503063e38843079e285200ec2b316de210a007c18f09b61d7406084e709de030c10d874d090617c430b801d10b6278c25e87c70fb61f5c36f80010d8e1a44394872f0442088c48589070fd614443058777025209e40078a57000d00760c784db0eba030427380c304361d3400e84bd0bd20c7c514848310da278c28c885b0282185c1a88387082a18dc39984c71329105642d8483082a094c1e785cb0fa21824499441587b2216c18f85e90906277c4368a2906a20e1c2cd87650ece055420a459b870e216c2f488a90e32288c3e483e502d6182c380421b81821d342cd874709de086c3ac443180e2101465e421b89b61d7427384ef018626f430780c10cb614b427384db006e31141bc8b3d0a5a0de449a821b00de10c44b98b028c1f183c40d465b8a5a3302307c52d06f224d4622847b00de207430b83790be20fd439a872908f2242c21a83e10c9e0d442ac825c8b970f3c17e459b937a166a0f0c20503c216a419884d28b3713bc3ac80c309ce136c2f584830a5a0de4622886d17e515c61bc8c450a5a0cb44a8834508f600c46298af88aaf14b41bc8935090617ac4368b7906a1030627680c10ea912de5b48bad075d128e2f683870c4a2ee220ac8fb17720f941d840c181820ecc27380c109de136c20a448f84622c8a20ac759079e1f6a1d9c3cb0e9d03063ae84ef09da139c17a841507660b240608609091e091441b83850d0e17bc251843518a6095445588f10ff21cec55a88390bca1c2c2cd86c0891f13bc3ac875d09ce120c20a83b30182182426d818f091e0cb4499885a89232a0c437448f89ce063c3a783d70e7e0f4c1f840c189de13b427384db104603042418827142a278c4ef88290a3227aa20ac4150ea1104e209874088770c7c2e486e8882b1d7427384ef09da0bd420a8245106e0e1448c88e90bdd10563ae84e709b6063c6068385065a24645b143f38c160cb457d89190b920e2c5b7889287671d7427684e709b6063c3f187e70c120cb4241893312ea303200ec4ef0eb1003e0428279003a032c4cd800f0b960eca1f5c6170be22cbc112890b03f10c962f4841706490d2e0c184d0848317b439e41438286090219bc47105bf0db41a8428d847a0aec146875c8577138c2f9855f0c2e3284293863711b21ca2146c74707ae0f643a785ed05761814146899d0c52348c5e1841710c90aee1e882930fea29e438e88af1212328215bc5c90b860f6422083bf065a17b43a389370e3a0adc1fa841b0e8201ac65e42b78b92170c1ec8441077e0cb42f485f307860adc02c83ab062a20ac3aa42b787b211042f687470b92170c1df832d126e1c94473871b114a17a427182b70bda1d1c2f983d90b8a170c2e585c70b7616dc3d5823f096e01a403581410ab20eac3a0866b0642001c1988c370cb50ade2f981dd0ea90a3633b828c83bb13a448a41d9864623120e1c5e90e321e5c2ed83891511050e034806b01eb331416840f389e61824196896d135903ae30983d109d2208a073c56b0b4d02e605c856b0306023e0e181ec80df050c206867906f2312c037808f017b047c39f40bb8f9e222c3f0406d80da01ac3e7408f8cf2050c2068b1b006901be01a86790286103458d89ff0cf2050c2068b430c4a00d415581dd0e7e0a641588741070e17944b7834f129a343c19b837919262dec0478471023204ac1878307188a017424783eb0c1e221441d874700de2b9435a888d110602b61e88822806b03cc3a3874d028619e40ec834b12c6150c1c385e5081a00d439f88e1129a343c0038c9300d202f405d810b022e10545498742806b07743ae874d006a02b43a440b187a21f8a01ac0e70cf2050c20681dd0eba03cc01a85f10c4a0d3c1a580b1015607642f2838712c62534687854306f2324c47b8471021603ac21a843f07da0aec5bd812d008606fc14882c30a260bec03386cd09b6242c35285ac8163077433c8143081a2d0c39f80f507d202c42ab8ce28163050c07a83e9087e1cfc07380f303ba19e42068b430c4a0de464c8adb19c617944708c19129a343c16f80b1017a299c00340f58cf2050c20688b281cf050c21d838b0c1a039c2b8873e81cf03d40a1840d087618941c583f30cf2039c23a40f58156050c206843b0c4a0e2c1f9867901ea11d2079c67902861244079840d087618941c583f3056e284405580f581ea014c09640f381e607622d1c3790b5903ce24880ab0cf2050c20685e7056e0a7c15a81dd0eba0de4649810b08e2253421a843f049a093c096804301e61d0c28985f1102a1b3448588790e9512462f38143081a077439f849114a6323a248c1430cf210340ee875d1686) (ReplayFast.packedGroup 6 0x2ab40238af5062602fc05a8345129e132c09b82e10bf9026e01e80090c8a18fc2a080e705560ac414c84f7013630740cfc7b100de220c42e806e826f21ac037409b8f62158c1a884c90996130c1c388ef075a178402e8c07000608ea01ec06f09ee039c64580090a82026a004c56301ce322c158896f09ee01bc33d82a9007a002404dc94112a1002633d84f712de0ac40738563055223fc01e85af06220c342b58047055601bc5518941126a00241a280310f82026c04880c480130c741b48009068100f62f2864b0c4a2524691835106d21bbc01e40e789ee19ec3248137040a039a09bc42b12de0a6409b81bd0cba221a09bc19f0856104421184f709160d4455485630cba262c09b84d309a22ddc034874915760aac03785cb079e23a4497419f88561044323864912de0a6427b867b1a460e941d085630cba067c0f08b8d037a04dc269442b92c601bc27b82b10c120cb453b89430855258e49a806e92a30cf461e83448853122c21445fd8bfa172c572823f10ce1c7430983cf11d12506196893587a6290a03ec94f00fa1a1a48ac2990e9523fe27c8a5491f326f4037477589ee1dd2478c0350e8d23a626d800f19b10bbe1338c79186e0bba46ec605088223d246cc4f717051dae3b583d707a213cc3a78805065a2d8a462c3cb08ea110440248b381020b42044c08917b922ae0a389ef1821104e209894c912b0b8c33148938102222e66283aa910b0e1447c4883870a253c3438b71020a037c227487992d20a9439b87f080fb04142274025804a01f40654209828205240d5820902f22c3a01cc03900ad21961bd8056891b19842468664883f107c1a841a38dd6068a3aec53303a91d0629983508d0715b433142c186f2324c281847101f603cc3758a991a45038607082c0857b038415e412f81c204ba215c0e1085510be070842e825b038409642bf81c20afa048c0e1012110b6070842c807f038401f403d81c200f206cc0e101b1036e07080da81af038406b40dd81c20372210c4210e81107e20f8740881f103c3a0403980721d02078c0f10e8103b6076874080fb01f43a0408981121d0208dc11b0e81047608e8740884b10943a042a5854a1d0214bc2970e810ac6158874080eb01d43a0407f80fe1d02326c64d0d050bbe32682ee85e71934179444f8c9a113a228c64d08a115f6326857c8af719342bd44538c9a114a335c66b0eb91986330875c8ccb19943ae46638cc61d72333c6670eb91116222875c8cef19dc3ae456f8ade1d722b9c5730eb90b96172875c85cf0b9c3ae42dd85ba1d7216dc2db0eb90ba6174875c85d70bac3ae4447888e1d72225c44b0eb915d62ba875c85a70b4c3ae456d8ada1d722b2c5650eb915a62b4875c8cbf197c3ae42e385c61d7233ac6750eb919b6336875c8c07180c3ae462b8c561d72314c6290eb91816302875c8c0f181c3ae46bb8466295a2cdc5e90d75106e17a841a87bb17a41ee451b8b3611ea157c3d1055d11ae13c846a892f146c24b443b8bb610ea150c5e9054113962728aa6908f14b45bc44ef89de316a3edc4fd0fb5211627889dc87e30fcc1f840118032004241fc4ed139d0ace2f782b281ef182c07b4131876a04c222dc27508b520ee2768742906f13ac4f3480389d62eda3ddc153160d06be27f81ae878313cc1e043c58ba60f12328c6170ca11eb627d8bea8487178c121462f907e0dca11cc631047106de31781b68f2f17a43cb47958bd62602388c5e5138d085e10b8c0280470a04011413984ee04e20b4c48302d111560af8454834f0854388400f834e003a3c4c4f112691d1627c89b88e7b12145cd4349842e0d222e3c5c714891cee2f68ad08e272f7462643c38c460f0a385c5ed14a504ce13c81328167023405947078bca324236ac60b13411a4e3048afa84bf17ac12f465d8a622aba0fdc60d03f5189e280896a8b1b214c5ca8c0a887b07d45a78cf08837209c3f189d90fea225441143c38a6a19721dbc06f0eb10ae640282ab0fa1070e2e885c30b19050e5c087948227044c3a040f3887a1d7201ac03507ae1d3c1ec83d10a7a1d640e181f5028603cc29382b907ea106c1db8b8485731d3c688875082871f1c2f484190e3233ec2ed80690f1103ce1ec83d70e9e00d429e875907a2070c0fa87c7063e17a40108c831052106c20b874106a204344bf80f2806b050c3aa82f50ce61d641ec80348143183405084430785050e0a187410eaa0ae4349414382861d5201ac0350d25050e0a1810d00d60f5c3a780210daa269c4d883d112fa05241ec874b09d2137c31387590bde20a236ac14300d60f5c3a782f507b20f4436a81f5135e1d642f7803510511b561ec814305ea1b543ac80350eb51b5603584e90f5a1d2c349862787ae1d3c0558627015d08464448210838717a43e386df0386106c20b874106a201ac5c8469382861d6a057c73f0e0e1c2c389873b0e16150c3ac86d50e4a1a4c56b80ae8e7704344b4471396621d52385c2b9127e1c2a383c2b9127e1c1c1a8854d0e7e1c2e3a083d919721c2c3ae4707927e0ae43a087070eba1cfc385cb1d0e951c1e29c8b8f197119be337875c87f3052443788bd15fd064e5318192837f11344238045037e0a421a6c5e9069a0fe22a9c35f0aa51c0638d86e9913a1b1e3a4802116ad1b062f984e703e225f2352c1f114d5)) (q (ReplayFast.packedGroup 6 0x111419d83130cc609e42e980f103da06240028ba5057e0d1666283b281e3011c2ae8721002600fc078433b82020de418e82db0e4215741b08013007e3312080cc5105b60402199c33305a60afc662811f07961db2199c3130cc6181c143408f86c601bc018808e85b30adc09484790b2e0dfc18e866684df11043028660849f01bc1b185550a12143415b851907ea180c330866308820b0c4db882315de20643e886cf001a2a344024249828a311a11dc14915dd071e220860511c905fe3038894820314b4232823b18a102b62978ae68063039c188800d0a320fd4037853d0062136c0808271015a092422081c719420a4c617817f107109261bc852d061e11e20e3c7930f5d02b6073800d0062040429e831107ea01bc13f8ca10e860a4c32081c7015a1dca0e3c6fd0c3a1d2a018c31106f214b42d6820514323144634832f194e00c2080c2930a7a039c1888379001a14b41fa806f09b6167c1248ca108f20c4c3a182c3020e0404137831d0882102432081c70fce2e9c37e41c7838e1802080ccc5081604041c28452849314f420580e7062200341b18465025204ac3a084db0526146403785550a1a142c124831d10ae30bc41c87af02ff1ffc3f6817f15b1092614985ed0a5a01bc3338743185e1de441c87ff15b20f4437b8829113a0e140cf89590fd9067e1148abe8203225c29e840b06c6039c1888101001a146403784651942155401f850d0a16143c0cf832f08a600c402281070b3e0fba0cfc8970bda0c441bc852d18d2286418985ad033e093c03d8249000e178409f8c370c1a062a0cfc4db0a5a0de46348a1906260a4c29e85ed00de0ebc19d833300ae215c1e28251028230bc41c87ff0fda26340bfcca912b104061bc852d00de09fc094821b08f2067c1f0845314322bcc57683850bda021c3da8a32801f01bc3ad400d801a14b4073836300de0de427b85ad041e003c27b80e7001a1d3c24189c50aae118a04dc6030cc5003e32b808e801b039c18884f70136180c30485d3001a0b6428585330a5e14b4073806f02fe0de462285ad08f228645e681070202329400787af0f3a1ea4440879e801f01bc28c8641001e30ba0c2c519185d05fe006852d01ce05fc0c285a282ff1334001817f18a200c6205852d06f22be423c80310689026e00682d90a1614342f6840b0a5a039c1b184f709a20de4622831108f2026c57c800308520e8405a8031979a00c204dc18501350d0613f8c84801b0b64285850d0bda039c138822917720e8c1d0838913160944003800d0169039e2848c0f0e9e039c1a0827f04e20bd42ac834f07ae32344698766869f165c28485950b260d8c3088a1c8683039c284855906c601bc1a082750502302c1a7880f19ce30342b4434f868216541a780e70b2e14241b1851906de30bc60684e7124d0d3e2cb85090b2a0d8c1a743318b2e14242ca83630a320fd431e87331112118c50e8605021626ac33240e781ce0d0216cc3631815039e284836301ce302c3a740e786c614242cb859501ce04a450e40e786c6142416c839306c6142403783310b2e165457983e107c60e941b7883501ce1f7a1d2c5970a1216542ac8363074a0f241a7c56b069d0f2646988350f410e961b185970a1216541b743318b321424037833116b90dbe2b6834f95b628721a0c50906c60d4419ac40b16910cc60af855502ad0c7616e82db008d0c4628183790a5a2482186c02f10fe2f1c63842e189f2180c330866308c2041c51a42d9881e0d4216ac2b70553024c57b8350837b0adc0de426f8a5a04d418983ef08ca08ee2b6866683c3024c33041bd8c0e19820cfc12908f20f840828c1f15e504de296812910ae0dfc23c83e1025214b409a885705ae0dfc23c8c2708a503f62f584831771039e1e588c31009034e42b82d5060a0dfc2be85ac817f181c09a8664816b0de427b8346813716b41bc809b00ba10b410d409b81360d3c2d3805d097a1554650409b8b5a01741bc842f0435024e315862906a1023e579821a80bb0024301867b14da15a433182dd14320b6c3ba8046801319ec27b80e70012349c02e806f142e0d4431189a30c96179449a405d8012039c64582ab12de0a6427b867b069e017450c87750b5a011c04788f90182134c0bc817f0126253c5038c3a811f060c4c582d5011d017631280e700de017408280fd00b61b2c1c5893480bb01741c3838b12c5017602286250012039c27b806f15ea01744b180b5013602fc5c740c186620ef205fc67b11a20ef419a833101920c342d640b58cf6235c0cf409b8c4a039c57a805d001213dc0738c8b05560a6403780930c16133c2ee8cab10b9024e0378137079e1d2441187f501821e9202ec44913910026037856300120dbc02e832d06a20cc41de893480bb039c33d80090b2e15ac1be804706de158c03783510c4a192c2f2805d089224d202ec0e70ad600241be804706de158c1a886250b2e19ec32585c900b617942e1806f079224d202dc10505b100f61a880d3012500262b180e705560ac427b806f0cf600242a0863f0b3200f404d80b506a2037c1de83870642301c02d805900ba253c228804115ea03ec0188313068a0a1c26484cb04dd02d604d803d00121664322863f0a8215ac2b180e719160aac158896f053213dc037867b14b2234401f835101be238439083870f7e) (ReplayFast.packedGroup 6 0xca61d088090042158c30984db09da1e844d18805079e01bc40783d106521cfa1d0c0350e7e0e844d18750874300843aa8a910036184c26d8563079e1d0c194c379005e31c418a872b0a66082c2d441b78e3a22bc4fe85190ac626240db85830e950a9e3e7831f170217a43e382a702a61b7c1948984873f04a42968478871b18a43324305863a0c141be85aa86e704d4303866286df180c18e836181260a921a7c44511e50d26009854e868b1104332422f8bbe0f5c3a788f1045e08b444b8006843f087c3ff433b8bee019a19ac5690cc50cce21387ff058a203a198c6030ade18a400e84d885f7086433a831285c30a9433183130aea0872152c5690cea198a127c021197621a4548424b826a19dc189424580062f6c63988b681c717241c680e282bb260c65a41218c3e234200dc01b0eb502de1188a6e8037048400d806f0eb202dc3a381cb127d02de0378759016e072c3e9815d0f95072e3398754816f1d5403787590be213a4309874712d202dc3a5401b8242006c0dac8f10e7d006e1fe812100361d543a382a5021e17c41e7895d036a1d241c28029123209140f641b585920ee200dc1210eaa0ff42f882f5036a072c309893b15220f3c66e87a500fa0cb4304801a83970ff40da874b058e179439281cb111221ac59d8385084a02041d641ed92762a440edc3cf14621e920e5c2c70bca1c6c39280b71216239c21280811612275416887a4836b06d41e78028836b1d240da85e5079e072c04082d10ea1072e36c8a08836b1b642f88423082210941a8810f05f6019c36684df09d21b1431d8759079e19743fa81b50fc5062659d82f900de092a090c75b031204840e5875b0312076c2f8877b03d9091623f84df175507b609085f107fa1f9c16483cf10460914087829f03d909162f6842501160b420f6c2fb0ff221dc36641db82420ff40ed81ed079e208c31d888283db17b42f882f507b21cfc1408087159200bc25383ad021603b461182b50c8619240978c5906921d620edc12103970ff409d8b8e82430ff4090806f0eb2283420c829f056a1fe40fa82c713a20be412086cd104622741e8873f12b204ec3f341218be201bc3ac84e90c261c8c376871d12a61c944448a0d0bda08f415a815d165a07d42918967177e04820c9c4e90eb106263ad85f1056a06245a08743021e2054368890715221d520c4c2b500de17c414f8743140206246658b3883131fe40cc87fc81eb17b404580f4829b003c42140e5829a2e4a047c01308f216ac1f084530cbd00ce2208478802701bc3ad800d801a3314002851907ea185c31a872f120e282c00983630066023c26f853d0ea9023e29e85190c2e18d4397890714161ca444e85ef011e03941a88809100a14cc36a83d10fbe1cfc1fc80ad0e8d03962f7851906a21b5405a873f015a030e3638746816b04341e88bd30fc502b6017828115921d1456d408f8a7a030c41d87a88067003429e8379198a001428c83f50c2e18d439789071416136c39986a911ce1ca448580130be20d8c037857f0a5a00c45768c6519ba07bc107820506e62b942aa8c5103962b0c123850508f2039401985bf086a0f7c234400d800a14641fa86170c6a1cbc4838a0b09b6004c1b1806f15e6023c17a852d02460de45768b6d18ca11e450c8cd106e6110c1e58037001a1f42047c74f07962db41fe824506a2201426f89a28027001428c83f500de102c60680130a5a16843a7880f19ae2a1430b863507961cbc402890718a6282c26f84e7048a11543d040138816023c009874e811f0cd4002840b181a0f84037880f02521c9a009c33507c20de423c812913ea011420580050a320fd403786170c6a0f2c3978907141630344028cd718a6039c27381a30f41001603782b7000a15b400983e107ca102c4fa808f0e9e0cc462a408f856e001400983e1081601bc0738379011e335a009cae9000b0adc1b18005012609ba002c2b7000a0f942058af70766004a047c10108f1004e28c83f500de20a42f9832f06e2067456287fa800b0de415b83630a320fd403780ad000a20a41a888230a66004c402863d0e661cbc44486fb011e068c3d2883b15b2093a047c2b7008a111433389f505861dbc1b882fb021a3312009c363000a0d4429980ad104601bc41483f506221e94276868d011e1f42002c0ad06f20adc57380050b5a004c10c8a19063a111433340138a6614342fa806f0a32004c05a818910722ed440741898bea14641fa84e70ff502d61bc82b70b5a07bc28585330a1a14641fa806f0c061344330866303b611141618047009a02d418a818909da20e4404839f15190626299851900de062441c81450325062628c83f50ff5004e2fa82b70a320fd4037801305c21ebc3d4883b0ff5004e1bc82b70b5a17d41b1806f065e004c0ce895106e60e4c1998cc480270de415b818903461114333896108f100162fa806f0a320fd426d8005002506261e8876080271fec3204005800a13dc19785030b3e136c57385330a1a17d403780ad06f20adc1b18519068a2bcc1c98189066607b40de80f108ca1114023855d0e42004c01f43338f5e1ea416cc4990c2507b63aa8b130dee22945da8afd0fbd06262db847f107227343d440f18c0e0ba4331400589ee0cbc281859f15ce143c299850d00de02b41bc82b706c6023c080833305b2))) (q (q (ReplayFast.packedGroup 6 0x1c6c16188a50262024e07d80630072198c3338093088a105c57883770259104627681b508220a6c0a2852b104216140868766882313b43ac805b1132184c39288890e7e29943a482c50e950f6e3aa873f03ee13b408683da83570de40d5881e834b0ba4175804706fe06f407981a4835703cc5f18048829b14441a88d23082e0eaa098c559118e15a207dc7550e9a018c07d813103560edc3a6806301f604c43aa814d035717b4043851109da15fc25a841114da19bc20c870711da1c2c4068ae1062a05140cc849d11322a3416181aa8823021c2f687ed0c0e012c2088ce5012a142c35b44b583ee33c462f8725111233cc3e2417f856e15942b68adb181e324a07dc0630e9a00e43aa813101f60adc3ac80870bda05fc303804b19ca02540a08369084f2fec68f819881f717b404385110c6603ec3a484ed193a1c6c38e889d10620a6c46a874a880f101c29487fa82ff05fc21340fb810e17b4303804b01f6339404a8368884f14842f684ed093607740cc8426893716cc3c18898884f18cc14d8ba682ff1484276825319e217dc42c871b0b76228a098c74d00c61d5426481310eb20adc3aa84ed0992184c39288e7096a126c3a4841102fe15a41978426896b32ec3a3449b89da13243098725083b239c3968746826313b442640fb810e08a413a80f90c0e012c04a82bd01b20342031c74f07ae1cfc3aa874f0e9a00e4031866f056e1d6407d875a80c7018c3a7874d083a04c4007c00f0eb108ae002870301e611c2098c75503ee08ac3028441026229b43308665058607ac17c8adb0da61bb424d4131888207dc25a82f90da2241c09844b58c0a0b0c5f386650322087a115c75509da12d40a2852304561aac5ea85590da2180c54682c30cc60f2c5368828896b0ad43ad441d8eaa1d3c3a68039080a13b407d875906f210ac13585f308fe2ffc3fd871b0a3214ac45289cb03a909ae1bc856909ee23642d68519001a07bc5c2810b192503ee20285210c7a1bc439940638eaa1d3c01c80630cde0adc07d87d910860084135839d90d21b2207dc2b70e9e0e743ac84b50db5018e3aa874d007212dc30284410a0a018c3ec8a6d076e03d41378665083a10340f5835115b615bc24d8aab14f1018e27684410e9e00840a3826b0d6a219c446871d0d921d6403180fb0a322632282c4410eaa1d3c20284ed073a12d43fd86db0a3214ac07d8758896b17cc25a8b3e896f1d5401c84b70f221d1c3a7826b10ce1c743648759079601bc414426b828e09aa265c6070cc2199464d857505d6011a25bc74f073a1df2068c607032205fc17180d105210da62f684b681f70de421589f50ada0752024cc9306f203ec09680f3009206f42b283511a4615141b4405b888223741c28bc109960d44315840b00b611d4029812c899718a42b2826e837b1d7426541a5837a199c315862905d6069226cc565088a11843ae442b808a10aa07ac66f14da1104137847514fe199201cc74300721d5426c874d0a0a1cfc01a83d70e9e331407a806f0fb2249404582d10c5903d63a680390eaa1364282873f07ae1d3c47880f51682142e42188290bea0662282c4ed0d41136601c874d0efe06d21cec1470739121e2b6875d034b32b40ea40398eaa00e428281a50f5e01bc3ac8b410ce61e6a0d2c039001e0692031c06f00c506963aa8505028a13b40d28b41090e1d643a785231126132418a84a109b21bfc3e688e710f1121e536866f08421d540a284ed199a1d64291848704561aac5ea85590e1e180c13786630cc220dc08380f306d6146a243cccd0cde108446241a58a0a00e440788430eaa148c0a281a5090d135e26b83508a0b00e44b4875a8937110423c826f06d615642c7413199e20f2c3f681311051121e0fb84ed093616cc24341a583ee13b40d244d983ee121a26bc0f308e9134e2ba8046899b254c457884e80731d543a6803910761a843a144c98f22104459f40398e86333426482b706f211ec23c8013088a1c240ea856d107a00e402344cb86ee0d421cec4ed0042184c392871d11ce254c457823f048e20fc1ce89e882ff06440bf44c98efe1d643aa84c396e61d1a25ac5f50f2211044964499856e324a173c1eb05ce011a172c19105ca1a0a245c67509ee1dd465b836e861b0c3465140a5826a19dc13b80190c0e0464628817712ca099c3078235017e1104052447785c6161a234c00d08e111462ba8ada889309e466a82bf013226fa221c279190910b61bc84f711b200345d041ff83fe1c24215c44513e9109e1bc860703220b8c0bf86650ada159422280f31a461572208c09d11b90fe601086130d4a1c921f7c6070cee048c09a8277062608544ab84450cca199c2ec8629096a28da1f1c6030ade198c16186791095045e23a811701ad0f7e4668869119d0f2628585091389071e19681c682f71034094817a878b0c743324305860a198a1dccb650b4d0e963128c9e874703cc05f43a199420a4c26b43298d76001a047c08f08f509ce33a8667088a33520e6c4410ccd070e2ac88d30ad106ae04385ed19ca09d44068849038611da0b9c60705c609a20b6c2e904cd03460688266823709d45ad882f030620f207bc11b008e0ba407b4025804a032c0b6883d05d211da072c1570bda08a41398b5511f605cc07281ab039a173c63c41b786521d3400d81b70ea9) (ReplayFast.packedGroup 6 0x28ca01cc5690859008e026885e801b1d5401c874d00460034536866f00de10642f288ed0eb21464274805b00c207d4050873f11e204341e88c590602024c2f986cf0482254c5df87e2814301bc3ac867308321c1c3a380870f71024e0fa84e90bee33c462c872302161bb42c8847a80c329b415a806100cf02bc3a3406194da19bc476854d0a7224fc081405b80de1d644b48b41009319cc3a3400d80461d3401c818f026200d41178049001a1f643f685ed14e6181c05986f500b6019c15e819105c605cc2f0819b0dc604f400380610521019e11780930dea17b4055815701f62d5446e80a10e0a23ec01684b280b71bd40d2400d8e9a04c40558755004600e4006810d00ce14ac47880eb056e016c07a85b10be6226412b82c3033503d6006813100461d5401c874d021a019c075839304d503ae2958759043e07d448b8cbe80cf02ac47880670eb20adc07a40678db617cc27d80e5038e2262006c13100460e4c3a68039198a019c0b885ed01160b440758759056e022c2f68cc5192605340d283ab10a61e3c08985650ba200340f1866281d71d5427481f503561b3c38e82f901d629e4161819b113105c63a688f10261019e3a681eb026101263a6813101561d5401185f70092019c0b8810d043e0adc1bb421f98b21d620b8c0230e9a04c401a80490fb217b401c8755198a022c16881710eb20adc0a6850306f20eac2b282c10b4905c6678871b113a17ec19940678e9a04c401a80490fb217dc01c877f021a05c403382b706f208ac65840678eaa1d64274806682e3094c14d821e809317dc3a681310eaa008c1c98039009205c40868c590eb209ae13584df05b109ae1bc82b70ad223640d18349088a11c20b8c0230e9a00d43aa80390e8e17b42fb822f198a022c0a681a507560e2443083150642001c41581710eb2044c24c41ab8a5622bc31b861b18ea147c4a98353109d01262fb80ab03d61b6c3ac820b056e07dc0d584d9009107ae01a81e78efe1d1a0d2c5ed198a022c1d6417f91361552098c73f004600e43aa81e70e8e06943398759056e05fc09841a583ce1d1c01184c90eb6008c01c875503d61d6415b820b0ef6018c0d2835b0a660aa20f5c4e91056077417383150b760fd460083aa83cf008c01c85ed0502021c253802f075a032c6078adb08de119431485730cce19844b081e70b9a06a41a481d683771ba4357411789be06ca081c35101e6045c365400d801a0b0207ac1ab0a6632c2011c74d00721d543a783d7004629b4337806f0e7e1d6407a867302da0ed4302844100521994161843d020505b6593874e825b1f4414f87f481eb00e43a783d70e7e0bac01c802300de1d643aa874f07ae1cfc3378a6d02da181407a8421037604b46788103872a1f241408102825b19bc2208a6d04de181433281eb0ab20ed438d88a5193604b40238103069e0a0449e82fc837713a4038892f0e9105b63aa874f004601bc3ac816d07960ad43e8416d913205b20acc0f31991008e5a481590e9e1d6c01c826b0882008c3ac82b703ee080c4fa40238eaa00e413584690502181422081bb07ce218401185f3082111a63a3867316160d0c3ac4411880a1d5423f84dd153e1e021edc7f70b6e2552135c75b00721d54175826b0eb20adc1ed413186f204c2135c6730e8e0a0413583e7999a01fc43f43db86f210ac0ce81a3065e15a20d2c56909f216b20bbc02f156232ba0accb490eaa00e43a6875b034a0ed4014874f02b20adc3ac852102ee101431e872f120e33c43a44159888205643ac820b03ed049e0938c4283ef0de42348b1e82b31d3c29084410c0a06ec1da802902ee101431e872f120e05643618a79167e008e140802282ef1dfc59f8176834b1d3c1eb81f7056e1d6439f82eb0eb622640d2840505cd06963bf81a483ef1d3c1eb873f0e9e07dc175c3cb005107de0fb875a84d7101444c82e683ef22640fb840505ce1d6417584df04d50bae44c82e70eb2082c3fd8519163d0b9e27485210ff507de3bf81a50eb207dc26f80630a66151415441f78efe1d1c44c81b38e02184a0d2c89902ef1d1c0b6c7010d85052e17583e68127181c04941318856068a096c4410c0a064413782e70cc9008e220802f09f632d41968a3f0366008c1a786dc82071814220826f0cca07ac14282ed020632ba08bc4190e0e045a07dc0b30296181c5d7890e812705dc0b640638ad227c201cc74300721d543a6806301f604b439f810d012604c424e87550e7e043409883b707b61cfa049c75509da03ec096873f0e9a018c01c80930cde0adc0fb884281271d5427680fb025a1cfc3a68063007206d415a84111086024c2b281aa812704b403180390e9a1d5407d81b5056a1cfc27681a50822210c303809288230ad40fbc1f7021a25f41e885f3038e20a20d2c75509da00e43a680fb025a1cfc0868063036a06940988411093b19bc15b884288231d5439f810d026207c42088a6d00de106414f87eb0ffa1bcc53d82410835104639f810d02620f6e421837780b618b20d2c73f021a0a6c15a87ed043e0cea098c4eb15b904b63a680fb00720f6c09682b70eb104b601c874d01f61d540968821021a1cfa096c75500721d3403180fb07b610443038759025a17cc2b48093834a024a096c74d00c603ec3aa803909da0f6c208873f021a1d64303861300ce)) (q (ReplayFast.packedGroup 6 0x2be3ac81010ea9029e274827d011f31fc3a34011801a0c74095803905ba255c16d813505a61d5433b844101e6197c078808f01b603d4053875906fe16ac00884390e7d00464ab8ad300220d9c01f40a7857e14ac27480a7015e216405840af8c3a16e2053c12b12ae040c3a7813d014e22c4430837b005a02bc643413d82560132081c3cb009a1dba07ac00d063a19dc22082dd026a0b4c3aa810101ea1d62080c8990e9603ee30e81dc811f003418e8677088204ac047811f198a325a047c00d063a19dc01c82dd12ae110409581350eaa03ec3ac837f011d03ee156821b025613a40268c7f0ec903c6181800c81b3180c2e3857502f21fba05cc56d062102be23d8057035213ec20b818d000600fa026c283156500e63ad87430eaa02bc026800d0cee036407880390cce02fc315862901f615b46288c9306b211e201cc04d015602bc3aa800d01b203c405c844101d604042228a190cee0f4408f87f506f2187401c8a8b0dfa1bfc1fa88e71926292462887470ada09c42f683730b560d74314817e807319dc01c41018c0e1d54276852b001a19dc14982e50e8e31440d5823a81e31d5400680d9017219dc078866702fa3144393800d0eaa03ee05c875881e3110421c40d98cee0c745fc82dd0172110406c8a1901d70f4441340d988820c7409582dd017219dc06c40b9828a14ac33b8bfb17aa1cbc387860310f6200c2ac80b90cc606443a540b98a5605145fd872f10f60b4c3a540af8e86013405c80f1001a19dc05780bf0c5218ac33b83d7066e0d6423c810101d6206a078c00d19421d1c3aa800d009a02e4078846718a219dc22282ad0882051c03582470d6a22341e888270ada311458c81d481e319dc079844107a2047c0818826815f02ac006867701e203ec333817d18a202bc09e417d8ab215b42ba88d30fd503ee0558677088a03cc4bb813d18a2119c07d84870fd503ee07d814d99421d1a09ec31319420a1a07dc8df055903c6078800c81eb0dfc079865f037903c618e812b05ba25dc33b8bf9088203661e8882706f2023a05cc755001a3284261405b88822fe2026c75b00b603d400686770eaa01343b087670c0e04d407d877701721d94138829308ae086c3b4861d01b23144080856d01e2060c0be85d70dfa101439d876c81b319dc1898a19088a199c2b4859d18d61bf205cc76101f61ddc09a8607028a13b4295867715de0fd4649811918a228642b682e501e2199c3b486290882089466f80b8809b1d0c006805b01ea1d5406c804d01f604f40a6860704f202841148cab013233543ac414d8f921fac13f834119aa09cc222859d073d04f60a284ed0a5608f40508aef07ea04f207dc145084d013606c805b001a03d433b804d029a03ec13c821b0fae10ac66a414d829a1d5209ecca30fd5013602d800d01ea19dc3ea80fb009a1d3c10d8133984e1df207dc21b0f91036607a80fb0019016e07a800d00b603643ad4131813204cc0c382331955016e33b879d0ec2181c09a82790252016a06cc0f50e7e00343aa8ca101b204c409e81718f9206ec3eb413d826204a433b813d02e2199c23a81c304f202fc12585d90c5208340fe820f0af2266a0e1c7eb0aca303a0b8c1290cee11140798977062609e43f5810382060d4426c8c92827b04a433b82f5027a05c43f0881b0377083c2214171806e11d209ec1290cee11142208977062609e431041318a423284094867716e61f2413c829504961f2c10689770c3a246c093c99b088a176405f40d985a604d45d38b3f03ba03643f540fb826a1d2207ac75b0e861d5407d85f7001a19dc098812701ea04f43b681990eee070c333844501e628640b887650bda06ec23385ab038e2a2c3c386f6838f180c08482a506a2175c44d41bb801a19dc333844514320c4c149824d0ed218740dd86030212163415241bb8eaa1bf40d5c3f5192505c6580848a827b051420286f90eee070c0e6846281eb1d542fb800d027a06640a680f5038609cc13f874681eb003409482530cee1f5c07a8221183e111422080a8829b13b463f413d801a04a43aa81450cee05343a7827f080a0c4c37c875908562862093c13101f61cfc3aa85f7001a0c74093813d0332036420487d681b30b7406c413d89da0b0c18e81450a5619dc3a7840510661be454086bd193628f432f842d0eb104c63aa80fb001a048c0988171027a33140d5800d0cee1f546498776827b048c33b813d0357086c3b24171801a048c3aa814509da14ac10d814d11260c5425086ff11ce2bac3a3414d8eaa003433b813d029a1f5c0e1842b06f2286464983490b5505360a284ed0df22fec1fa870f14be2c4209ec4ed0a562c04111868d0faa04241fa88ab072e11d423d881b01e631ba098c73f0eaa0034169812705ba14ac10d87cb09de1f5c06cca1901b1049e0a2811384a6042e0dd886e8213180c314856f0cc503ee0068ca101f61d0a081c41715e10366094867705ba036418e40fb8eaa096c3a340f58cce11d42ac84170816234c2b7835081d717142eb862906a2348c20b83a881b30dfc0938441011d03461bd8b10816703cc1a840af841e1d62050c677025209e409a83130c0e112415f89db032208c44df80d10746025406c40938c060c741704061888a042202dc24b12ee111404c8a03017d01366628123010209e4449847b0672) (q (ReplayFast.packedGroup 6 0x28e4de873f0eb2029c294851d015e028c058c1110e8d028e087845911120c040c780210c261c744578be9014502be05383930efe1d1c01086130e361c9438e88e7115e01ce452889d0042251c34b80730282124c36384bb14c101ce0398246814f1cfc1c980af03ce100405387fa815f008430987fb10ea1c741ff83f70b6e186418b8bee8153100431e409b801a00943aa873f013626f40f3840105ce029e2f985f50bee18ec62b409b89d2148401083d305ce21d41ff84010b761b8435687aa81272704424405586862012012c74300aa00343aa874d012607c40a28025021e13b43514025804a2d043a6809303e200343aa809b021e13b44de897d004201b60368764814b180c19a409b8eaa024c0128a6d001a26f42f2842501361d6433686710c961d9450b80810825026e4de86730eca22cc3c881988127009415a80250eaa24fc127874680db043c4be85f30f2228c459f405b8ad230ea012c02500ab0f640064025804a1d0a027c32d138a1a4c50d8aac804b1d6c39f804f00aa08a430380110bda1d34006875501f2021c13a8ce5028213b402d81f10a56311c4dd80f70049016e2f6808719ca09d4114877f02c6054422c888916760b0c528826880ab1cfc027874d0022021c2f6800d0eaa13b402a829b00b61004087805707321cbc3ac890717fe184c44c870b070a2fb41d7405b8eaa17b404380550efd015e4bd874a80ab13b429588310e3a126c309404f802200343aa83930e8e01362768021028e184c2de87250e3a147429488e7115e22fc1238be913d21b9c20086988067027461f88f714ba052c174826c8047011c41e8056802326f4006c755001a19dc0088a6d00de1d64155803312de0a643a5802318a20c1c01c809b0d120f443e8402380460294008806f14da003433b804d169a013c1898957040211143338665148e180a027c00d0cee00440268419192e0c72026c00d0022029401180330eaa0aac158806d05321d2c4b7806f0eb229b433b82f5009a00e41898957088a1994301832b07660ae2026c67701b20c72019c023014a004400686770e7e00640948033083211d4222844102ed00ce006802300221cfc00c80a505561d54037867705320ac43a58759025225bc53680330626255c22286650c061d1c2918939182a0caa019c00d0eaa00440528023128a0b6c18e86770e7e0a643a5812912de01bc3ac8a6d006605ec22082f704de318c03480b906a100ce09480190099008e052801114da003433b804f0072008c30380bf06e6111402a873f006607a40588c51192e011a02ac00d0252004415587470eaa004400682990e9625bc0528023049619dc53680bf088a0dcc0ef804700aa156402787370d5e229423d8c2b127a0422019c26718ee0992011c00d0cee0044536804f00721d5414c874b12de01bc0118033169a10640e2809307a2016c4138c510d12026e2ba809a812700444a2800c80b729b401c806f01e203aa019c023001a004433b8a6d009e02ba011c00d0cee0044536804f007225bc052806f0e7e04a418989db00661064383802308f602a402380c903be0ce43d386628067003433b80a5009e004439f8129062607bc155806f0eaa29b401c896f00661884049805b0f361f5c64489fa80b70a643a58227111e1d62027c011001a029433b813505ba0c74183804f00b6047c20c8c96809f19dc39f804f0882326a027c73f0cee05b420c870708f602a402780c880670154006812b0cee00cc39f800d0256008c052c01100de29b400686770eaa02943ac827d014e0a64181830f0e96036c5a68419038a1d1c078c68902120d441ad847a81b7003433b801114da0c0c01c80a5050602f206cc05b023d02e6195856e814f004400680a505061cfc17a82ae814b00440378a6d001a19dc052813504f202fc1d1837300721cfc22280a7061e02c408f8b4d0a1215441ad851a8163004420c8b52815f00e408f40a58022003433b8a6d01e200e405282ab050d029600880f1001a029c53686770eaa02940578664814b180c14c80a4815f1d54008800d01e229b433b8663053203cc2228129014e029408485751856011c1a883750a35029e008896f0019029603780a5076e1c7c34482ca814b1ff438f879e80a7064c3aa401180221d6a01cc6050689004601c800d0eaa004402983ef04ee02941258207042a1d6405380b080a7003401c80530eb202bc05c8c50815f19dc649808f8026069a029c0110072003433b875500a6023c06d80af016204a408c8c5112ae0c2c07a86670ab215d42b980d90c0a199430a8a75184a1ca206cc46301b2303c3a740f598a204a4220846501b3226429084e908c61d3c2f680d908fe0a343b38769044e187443d86910e5e0e0c37d8bd081631d5427480110072003433b831303de255c15f84450cce15642c5870d115e2ea41d040af994202c2053c1910cee148427481ef12ae111433386650ab2180c2c587f707b6125c386861b115e1e042928405062d023e14984e9011e0a52029c52109d219dc02981ef040e255c2228667052e15642c5870d0436254c457887b0caa05243e5405382460ab4053831280230044006831d025619dc6218011001a0c74095813505a619dc3aa875909d21484057860500a6318c23c83f506d618f439886ed0b1215640f040db84fa02c63a58b3f01f5) (ReplayFast.packedGroup 6 0x1d5400486170152029405d8755001a262439988e702921cfc515872b048e1d3c18a8069111502ee3aa800d13121ccc47381490e56091c18a839b11261d3a054c4ed1619029600483d90e7e00343aa898902921ccc473886f079e1d240148742801302943ac809b0152002400640a98eaa13b400685f10d3a2a42052c0a50eb2003400d80a900de1cfc407852d024601bc1eb881d015f331464940a9971e02960528759001a026c004c0090eb5029604d80a517ca1d5426f800d0be2184c39288e71195029600c82b10f5d026e006805b80361d32012c60b08920b3415f40118c0a18ac2238664801b00440068ca10049003600683d900b60044012800d0eaa026c3a384ed0042051c30987250e3a239c45782ad080230b204dc0a50e7e016c3aa800d004a00443a3840101521d6404d874281530084173409b8042100414a874b0136137c54e409b8cea081c04d86b2814b0044156802480b7016c3ad409b850615a427c8cb7041201041b7406789f622ea02fc603091215bc268405b802225bc012404f8e362274061401180ce1d54006801100b6017c3ad40118eb200340278011004a19d42b4848b1432081416e8667020a261c225885d04fe031404389bc80cf1d0c02f80670022013c006809b09f60f3c1ec83d50ede1a1c34a832d070a111c39d8943085d026e0128011009e00341e783d3010709f404b8087010632d4409409789f621fc46882010241019e012821b009d017e02f804e80b713b40a286ab0df21c3c22e889e809f1d1c3aa8011001a016c03384ed07a631fc339881d108615a41ec83cf09ee1de4027882880cf0044012800d0eaa19cc3ac80670baa15a427b848b138a08544f640678ad2180c15282dd1432122a02dc011004a01743aa86730eb101463d180190fc100460088b8f0019012661c80ba80231d54008852300a2025a008c04900220094006875500b6025c1558067108601b6295840118da2a2a033c5f30cea0a4c04d806d0c0e04d422d8067014a198c33380450c561132036c7ed00da1f7204dc09b15b21bdc3a582270bfd025e008874280db10045cf405b84360092024c0110eaa016c0128011009201b404b80a90eb2181c33a806705ca0afa054cb3714da0dcc3ac80a58ada019a04bc7470e921d5439689990d5d01b6012801100921d6433a80970c0e01b204bc0250eb219d43cd8755001a1e7458089390f5e0f4c1e7851914da1d3c3d283a50e2218141a88565060901b6033856d05ca0dcc53682be80cf09e409a860711a20bec0988046809300443aa804900b7148c4c7879b00a305145ea40498eb20094008811d0cea0144303813504f20122028c75500a2016c3cd82490fb1016e5f2874916021ebc2ff86af0e590146158802480930c4c50c8205026100463aa800d004a012402d875900a2017c0338141050600442f68087094e10dc32d406787a6148c017828318921bec1e7872f0f6e249440e88291252021c25380970cb5017e155802480a31d5402d80510eb1016e3aa8025005e0a0c00c847f042a19d42818b5d14fa05042b685a70a32137c2f988a712b50126017828300320474024875900a201fc0654051931e1d1a024c2150cea140c0368312804b1d3400683d90e7e017c2bf80670092016c012800d0eaa0a0401780a50d0a02a430184fb07a61d3c04385ed159204ec31d8c23168a23240638acb025e10bc028862b16d606c426286608153043c2f98c58814b0094033805f00b6003401782810afe0f4c3a78087027624a414f84a7112e240c3f28097079e106a02fc00d0eaa019c024805b004a1d6402f80a50a062a143a780af0c0615a451c88fb01522172057ca85015e1d6a052c755001a009402d804900ce017c3ac80431379026e295875a808700bc1408503010e17b4564813b18462d1446486eb025e10bc0d8804306fa0c9c32b8a7d18f9017e3ac809b150a1d3c02f866d14da140c3018569014a28e4330821711f6041c02380a903461054060844c813719b42f38503050200bc1e9874f010e2b2425380df075a308c375880b025d01b64f28a7c80cf012402d8025001a1d54036809b00ce06d2036c9bd09d219cc0fa83d900d9026e0da80250eb200343aa804900b61d1c05c81490cda29b44378a2d10fa137c36880a505860622024c74d01362d0400680c90eaa026c02d8049137a10942f28a6d0cda192c28c85410a620d443a380351496180c2b483cf0cc2111c3b740c981362d0402d87550192012602487588193026c00689bd0bca10940408a6d0cda192c2a08531129a0d4204dc00d01362e3a057c5f309be14ac49d8cef0ff61c7430d861907fe0c5c26640a98bda0e1461d8bf1075d028e3b380350f91026e0128755001a016c033828100fe0f4c3a780638bda129c0314067937a1d1c3ad80b90a56052411180af0f15018e56480ed0759016e012875500b6019c3ac85430cda017c03140678e9a016c012800d01360ad405c8a6d00ce26f204dc74d001a016c3aa809b021e24fc3a582c509d20cea04dc96900b700341ec875b0e9a00940068755013626f4051873f0eb2016c05880b904a602a424a810a8153094c05380a880b71d643bf874709be016c24a81130171016e02d80b9879e00a43a4405b8d7e21ec31e83f501020f3c412878f00b61fd2057c49f062a331a053c6e90e51))))) (q (q (q (ReplayFast.packedGroup 6 0x1cfc02181b3016a1d5429087590a32003424a80550f421e74164849080ab02d4006800f0c9a00244f88559079e015405d83430fc502ee2f882c910de244c32840438e86003c04d874f00121dfc1e78042816b003400d880e81630f6400740a98e022a4204dc3d3001d00f6092895e801f00f4011800f0e9e2a1401e80091942026c3a3875501b200f204dc03d013602a4094800900a606e405a879a8153026c01e800d0be20024309871d115e0a545b0874a813700f400487551902026c26f805300ba02d43d7409b801200f404d800d0be206ca04dc01912de1eba033c20700cd00f60068817001f00f40078393001200343aa85f109da026c05486130e361c744858953115e02c4449877f062a2094617883f0e6a30d429480c10176098c55a40b1815200243bf81b5019902a6054800d0136003c3aa84ed007a02c406385f10c2621c467540c7801a1d5427685f1018e184c39286a7032a1d1a063c00d0eaa13b42f880090bda021c47083690536339454884070e361c7444e88af07f6031c3a486d904a902c6007800d0e7e17c43aa8a910e4a222447380b10e8e002406a40db8bda1c4c0468bde81ab0a6c0668b210e95033601e874c818f00342f8875515221c744578c350e36242c00487df177a22b42b0867e815302a404dc09b007b0024650800f001a1d54276803d14161c9420e8748807b033400480c7194204a4007875504a60a5412787d702e214b401e40cd8eaa002406d80cd0a42003406a800e81b7003c3aa80d980120a5412740c7801232840638746815302a400740d589da30ba054c7550a4213b405440c981921d1a066cca119010326004877e818f1d54007800d09da282c39288e7004602c60a3824700d61cfa049c079012a2f3a007c00f0eaa02c404d800f0eaa024c058c52109d202a6617800c812700244b7875a801f003c3a1403d90ae04dc077402380120ab2007c00f0eb200240068755041602a42f880c701260de4281802f18e20c6419080c90ef606b40038079016206dc1a8840b129a1d8c42988a1007a2b6c1788473004610d41f683eb03a21d2a058c0c70eb2002405840c9805e31c419083190a060de40048111001a082c3aa87df0f9a088c06481f9035a1eb40db86c512162ecc0038351081625343b18853114200f40668adb05e2008c3f880d503a1024e06380090eb2082c13d8503005e084c619809318e1031e007800d015217c4004875904161cfc1bc8503018e1d340da829b0efe1b641088a6481931d5426f82a30019031e3ac85030e7e002406380e511e1031e054874c81831f2c16387cc817717c43e6855b0f9502d61418129061902be004814c81531d6429680090416003400786170be2069c18881f70a32156421a864f0e7222bc4fe4063900e21843e140438c761f42004c043001215fc0298062810709d411481a11482060440340438eb6010c155809a80fb276c18940438e8e072c0044031938a0f2437281e90af500263ac804300fa020c0548009001a1d542f889890e5e241c05d874f0bda00c45488b5905661452056c52d024602ba03ec0a9001a020c3aa852b0086002405d874f00fa17bc06089890e662224056851314ca0b0c0cd80b4818301f402180bb0e9e002400680a90eaa331404581a507561eb405640bb87ae020e39f87550152003402180bb010614b44c48729121604a42f8861706f2328c23c83f5086a193c2ac842d0dfa1d0a05dc73f0eaa02a400680830086002410a89890e52242c0c785f1047a204416186510ab20c42041c73f010600340548755015b20ec4284083801201f40068043015a06743a783fd065a2b5203ec0bb015100c6021852d00de002400683790622069c01886570a12324c2388d2302322f0c229406d84fa0a4c10a852d06f2311418881a70f620c4c073856b1992041c1794063801a21443aa40438eb2002403183d301520f6403e80430eaa0034534872f120e1bec394890b0be2185c295808300da03043a1814509da2dfc25083cf08fa0c5427b80c7110a1dba063c5ed010e0ebc3de83850fc503063aa80c70e8501b60368742810700342f8876d19a20f3c64e881308b61f8203ec3d900861d540068a690e5e1bec29580c101922ccc47d83cf001a17b4041876f0c1201f419688b881931d540068a690e5222942f888ea818308543aa876d0a0622ec1e7814112b6020a021c755001a29a439789070be21d3c1ec873f00860302063c4ed1939010e3198042815302a404d40c38eaa13b40068c9d0e360a7c4d487f081530024155875a80c70f4c05480090e9e00342f8875513121cbc48380c100c62e3a060ca910e85018e045828100c502ee3aa8b59001902a6004821b013500263a380bb00121d540068149018e030430b8ab7131202a4399875911ce21bc0618149140a15243a5876116a21d9a063c0090eaa052405d800d018218cc30b8ab7131202a439487330eb2242c473886f018614b4012879d042a0a0c27c82bf1966321416785ac818700343aa8ab7036e262439988e702921cac1ab8247062a1d3c0348c0f0755030600780bb8e8e002405d875502920034534873311ce21bc39789070be20f643a4873f079e0f4c01481ed0e9d02ee006801b0eaa05242f887590e9a1d6c02e84df0c261c944738a05122902961e780c5013a1f42004c747001a) (ReplayFast.packedGroup 6 0x331c28c81410c7a22f43cc40a3809a028a06bc067070e08e4132812f000d031e0be84d516ea133a051c01b02e2058c063815302ce0e1c003807903ed013611f800d009a1d6a032c06702fa0192026c00f0086013412c826e809b003c021801b009a1d643ea81da809b13dc0be825d0c16006c033809b1462058c663819b06a2050435980531861010e0a1801a801b1d6c006800f0036026c0b88163198e05040a9816717ba05540fb403592160ca200dc01b0146013439f8043171e00d43a68b3703aa23b41d181048087006c051804d0e7e2e3c0ea860b02fa19bc02188ed09460412026c73f001e00d43a680d7001e0f6411e801b009a028c02a81350cee04240f0816304b200041a883bb02be0d6c00a8c07024611ea06bc00f006a1d34051801b07b201540a881e08147035c5c780a281af1cfc5c7800f00361d6c01a874d02fa01340f0851913fa30bc1e8872f09b6071c0188907104e23343d2406589ee09740db83508037039c00d404383aa19bc476810501e6010c33286cb045e0a3c07f80650f9a035c158401b80361d6a073c26b014707840e8818d00d703bc1a8401b8c66003c11e823f04e209ac0b1811301461d9c3ef801b0282039c123879900d60a5a05ac0b50eb1039e43e872f02fa13ec07d80e717ba0964080875907ea1e02089c141022509c60b1826b047e05c40e880c680371e7400d87d50fd509be3ac826d8faa1d0a063c21702fa019c0a880c71a4618a42b7801d00bd09ae42e838516e208aa134c10301e20d4211fc75b001e058c0a08be5047e21f439789fd0a320782133c2970ed1099631881ea830b019c076810309b60612122cd2306a203340814009848a0022131cb2b0011038e071800882bb05740044261854e002207ec0fd0011097e3b5800884bb0d34004425b864a002212cc53d0011095e21d800884ab15c400441d983b20022127c3c3001109361f980088493155c0044243954a0022120c90d0011050e0a1800884770a84004423788660022119c68b001108ae4a58008844f22a400442218f2e002210fc7950011059e0b38008842f2a5c004415b82b60022109cb81001105960b2800884232cc4004420f949a0022105c4f50011082664a8008840f189c00442058f7600220a9c1530011080655c800883fb30a400441f9896200220fbc995001105a60b4800883db1a0400441eb846e00220f4c5770011079e22a800883c7141c00441e1977600220eec3dd001107563c28008835f06bc00441d18f8e00220e6c3c10011072e63d8008838f1f6c00441c58f1200220e1cb8b001106f65fa800883772af400441b7908a00220d9c3f1001106c63b88008835b248c00441ab8e7a00220d4cb25001106964608008834722dc00441a18b6a00220cdca290011066612f8008832b2cd40044193973a00220c6cb970011062634d8008830f2414004417f894a00220bec483001105ee121800882ef264c004417189e600220b1c85b001105864d2800882bf33ec0044157982600220aac8b50011054636f8008829f166c004401f803e00220a6c25d0011052e5a580088293100c0044147971200220a2cb63001104f64488008827723f400441398e2a002209bc259001104c61d38008825f289400441219a22002208fca270011045e62e800882232f84004410b97620022083c86d0011041648f800882071c5c00441018e32002207dc78d001103d6297800881e314dc00440ef8a6a0022076c4af0011039e0a7800881cb058400440df82aa002206cc4fd001103561918008819b152c00440c98a8e0022063c4a90011030e2558008818312b400440bb890a002205cc855001102de29f8008816b13fc00440b18a760022057c15f001102ae2f580088153178c00440a78636002204dc31f001101ce280800880cf17a4004405b801213c42f4831f177628a455c40558cee18ac1d14053801217a41c3848e809b04e40044043801217a431580f308160e1c130402392121d2a00dc009090613c41a685690cea0dbc10c8774801f002425e8746801b00243e386df17750026004800f001a17c43aa802300360ff41ec873f14d21cbc48380a7008600a40f640438e92003400d802313a6003a004c09b0e9e1d3402a8043015e094c055875500120a541278bd680871d34021800d0be21d540548043001a17c43aa8117001a0154021804d0be2017402981b2809b1d24007800d0be21d54011804d09be2644309404d8e86003400783cf0046002431d882915be0504033404380aa003c3aa80af0f9a1f7c1e78805070a010c27680c3001a17c4011800f001202d454e8bbc80871f342f6808700121e844938157086e2b34128402380460034021863300b5010e021809b00461d3c00680b5009a032405d803513fa1cfc39789070161013601180b50086026c3a78755019202ec01a873f009a137c05b404d8eaa003c04d8035009a003439f85f10c261c6c392871d11ce22bc0398742816f1d54007809b006a013400680b10b060d541618743016e1d2a058c253001e00342f88755017207b2053c3cf001d01565c7800e808700244b487550086137c00685f103660322021c00f0046010c3a680b50eaa026c00480b1009a0bfc3aa800d0be213b452d404380aa008c058873f008602d400680a713f902ee011874c80ab008c00685f10162)) (q (ReplayFast.packedGroup 6 0x339406f8031033209d402482290e9a03e407b8007012a0312024c025001a086c498402580aa000c02d800d004a1d3c02489bd01f61d643a68031039a238c400892a80ab00940068930806300bc0d8402580b6000c01880250032003402a89bd0141015613c800d0e9e0f4c33b8129049608340938976804b00c4001805b0032003402181cd00aa017c012875b01e2101439a872f120e0f2c413892b0f49017e09480e30eb501560e680548063016c001803102e2007406b8135023a09e400c805f0cee092c1568109043a05ac068405f84f2047401983d300bd018e0c08a5080ab00342b340318eb6016c08e800300aa00c40b1805300c605fc0dc4063839a0064471403180aa016c1e985f1000609e400c800d02fa017c126875f013a1a4c01880f103b212fa02fc00d1485015602d8003009300343e78049039a1df2024c00d14750076305817d0aea0d2a00dcb610f95003e33b862b01e6326c1e2400581e6103c23a400380860034001874f000a003c337806500360f5c39f803f06a1006e00d81510982007201fc66f0c06075420680f308ea1144330401d8ade017c416824e800b000c00280a902fa082c02a80ef001e180c063829f0382007403681d501522dac082401d815e05f411684e0801f000c002800d00860aac00740058086000c002800d007e012400e866f00ca01bc3ac81d50152018c210864b01de0d445a480f3199a11d200ec66f03aa02a4108801d01d1018e006874f167e018c03880e10f3a0e746704063801a1d3c4fb83cb02d9012633780650c060754063804900c60bb414284450cc215bc1a8840d08e90126006874f00921ac40248289001a1d3c04b83cb018e0034105866f017a2b6c037875900ca075440283e31856135a04bc00d0e9e0f2c096406583aa02a406489e0807f010c0018005007e19bc0548171031a018c18e82db02560dec0328d1902ee0414206815880cb018c337860302fa054426883510cbe079201fc2b112de19bc0ea80a902fa13ec063817b18a2018c16e831d12ae06a401f802d10c9018e337860303aa199408480b280931a540604005801a010c001806f000a028a007c06f014500160218003001e001403780a9001a019431082b100de003402482990eb203fc38d872511ce26a44fc87ca80931f3c3d1881b04460f7a007c04300060ac4054800f02520a0c006817d035200bc43f80218fd20242007c00305621cfc1eb800d0fc21f3c02486af1352319a002c06f001a25bc0514003801a0014021800301f6018c3a7800f079600843a8400f800a003400180630e9e180c055817d02e2025c102862b001e2c9a04bc1bb019a02ac0b8817d041e05240b48603000e0d443158b6a80c700140558063035a06f40ba806d82d2001a031c00d00860014001874f00aa02ac27d817d015e03b41af83cb06e2018c1e4835080c7180c315838b043e0302001c75b00c600140558043001a3034001874f012e0f2c073880501be01b204bc00d181a097a001c00d0086001403180970e9e101439a872f120e0f5c2f88a0b09b6000c3a186c904921d62001c0431082118c0018758812f018c002800d00a6086c04b80df181a039e1e581611009025e021800500c6014c10d80ab001a2a1460683cb100a01b60bb81b30061018e0028043001a30340c7874f07960f5c64680e700da01540188463037a018c04b40e7950a05744024005800a1d1c073874881f715a415b8379029a071416a40e780a6038633489f8800705c40014005801a010c07080e70e8e1d3c0bc83d70e7e333407d8569056e324c00288d882f305e43ac8b3f0e861c04364417f8faa1d62078c7a30faa206a00ec17d0ade18a4078801c82f315a415b80b711b1007600e815082db05c40be87d105fa11044e2834f1936134a073c00d126203843a380e70e922cfc11187430b82233a0b5c40f083d000e0b0800304a9058e0b8852d19460de442381c5083d039e021874701ce1d6a07fc8cd11c5039e09180e385ea1ae402940e180b60574006816c8183180c0be8441065a038c1df40978506025a007c171065a0e2c007402182e202ac0be8161138a008406f856f0aa603b2053c0a70181035e2b486750916053410c836e818f180c2ba816a81471d3c3ac80cf0e990196018802080b700345a44055815602bc0bf4053801a1d3a026c0f506a1010e00689bc806305f40b88030804318240be8171065a24cc0bb401b82fa03bc198400f82fa135421480c6801b003404d8171031a06ac1de8350801b0154006800f004208f400d809b01c2224a010c04d01460034007823d00b6010c02980210eb201943d787ff0d9221a452440658faa1e7c563814102c5016e021856909ee25e40b180e700b5014e007823d001a0154051804d0c06006c033817d0462014c171819100ca293c34281090cca11340df8099136501560518043009a006c09a80ff00aa19dc0848d231126035c0508087046503fe3ad804d0146035c007813501fe006c51880430eb21f544f640ff8c0605f427b825d06c1035e0f081d702c5028e05180d7001e096407f416b82f2061a0a8c17100bd044e01087d50a4e24743cf40ff808603ee3ac826d0eb5039e00a816a81af028c026875b001e039c007823d00ca1d643ea80430e850196301801b02fa010c06b806481cf006c04d81e102c6) (ReplayFast.packedGroup 6 0xcfc081831d06da2b8c331402d800200cc197800d000a00c401b8581001a105c33b81d1013601cc09e833d005a118418e866706a2142408f4037800209643ac809b00ce04040af85db071201a460381a9002a1e6c31781030f5614642dd891a806300040068033065e001430b803707ea1d1c31c825900621d6201bc00104b21d642af86170136019c080815f0bb60e24603800b0352005419f862f02060dac68d4033801a09641c2822b006600dc44b807b04c600f2022c78103e62442021c1fd181d00f603d809b0276061201bc12107ea1d64015c02b0e8d00ce1c2825b03a219dc220860517f20d4418e838c80570004015873480630004015c72f120e24da00fc09b003d00364ae800d0eb5007e06c823a801b007c002800d1379009e29387fa801b089c1c2812f001a09e4015860d013a23dc01e400d800208ac03c8069070a04bc0d08401001a18140188bff0e3a32f40338bb3004e0092018c605070a019c3cd800703ba1e7c013c19103d500360008069080200344f98bfe801b00343cd401f803e2172011c0af015607a401185dd11f6094200fc75b000a007c01383d50156026c1c281210456225c03d8263033e0f9421788fb06c606240a5402787aa007c0028001070a225c115807b04c6008c20083d90ece23ec3b080df17fe07240ca871d0ed21ddc45787810535008e05781ca803f0f540118005045601a400f8747000210041ec8761197a012a00fc22b0242026c03982770062301c0858027022e007c1b18347042a0e02018c06703f6027c16b8135178a113a011c3d5004608ac034874700020f643b3876109ce24ba011c031045601a4090809b00ce00142008073004600dc08887590c0a301c02c88f5178a10bc01981930f021d1c0a08a0e806300040028401050e008c3ac8037008600c43c0404380021814039822b0242019c00282170066072c0a4842f0baa111c47a848d17960c2402285790cd500de1158069000a00343a340318e5e241c53c402380e608ac0348121000a08543a3800d0c0a19d40118011088e0b745e588f4804705bc217400d94d21204399400584361d6c018800d02460bd401182ad008e010c33b8005009a1d1c3ea803708ea11045ec404d8cee328c1bc80d908562f22021c0470046010c0bf80010fae0d94099874880870bd465183790a5a0364207803700862864634877c808f008c0c7805b009a011a02dc081198a057a026c04d004501561b58b1080470ab402a8759052e000453c871d115e008a02ac2f504b2328c1bc852d081e3194669400d806200345a48053998a022c0af403f989e0002006c75b006200340c7803f0e8e1f54029877707ae03c4033809b198a2f0c0754053950a013612c829700a1012e38e8bfe8087082411b804c807f010c5a4400d80620bd43a3804b055a003401b8743000217cc09183ef0c2e00fc3ac84e30a4e157c5be89fd06d61ca448587530c9d003600082ad001a1e8c056875909c60a5c089404b855a2a14000800d0f461e74056809b198a1d641d584e30515003600085f30246012c3ac84e30a4e21d43fd82970b7618741fa87ab0fe601a4006404b834e0de4296801308f5010e033809b198a08841d58089075100fe000827700e6069c296821501ea034c1894031843600c2015c2790c1a0274236802b0eae305a018c03107a60004021881d0fb2068401f87af1086139c53c87250d4e2a3c1564043823a0ab4021804b04f20a5c0288081007e1d643ea80a480a300043e787f3149221a45ff403f81b200fa025c0010086063c5ff872511ce0a5c0128be5119d011e07887ce808700042f9829700861d6429384e3008e21d40a1861d0fe5010e06c804301b20474141802f042a068c4e0800700ea032a023c00109c6149c2f987a30136331c3fd40438f4600fe033809b010204e40cd8200806b17542e2810680630f4c018874e8067085c03980cd014d00c610d8cc307b21d1c42e81dd04cd009600087c90f3607243e5401d81760d42006c1e90136019c0e183b101ca2f72001c97701ba026403040018006000401281d501fa08a405482ab0c1600340be81690086016c13a81cd003a01dc1c8813b000e00fc14f818105dd0076672804b012a04ea000c0350066000c02d8031004a0754054800d02e200043a689bd181a0734337801d007e132c1c88445152a20f4023800706f603541a340358066000c0128211001a0754054860b02fa06340bb81d902a623dc00381e3071e0d443a68c0d0ade073c28b40338006016c01280330069010655087248067017413c8031001a05c44b78001006604a433e804100560dec2638347002f005c04840418c1605f442b8313043a060c0ef84d0806700c44b7817104f20754054860b0e8e014409a8b37003a02fc468803305c201042268acb07d202e2028c96f05320174129800d07a60126028881b0fe608941ef403585620092000c0a90c1608d400081e302ee0e3c082402580060094024805b006a014c02a819904ea017c003818108ee0af202fc275045202540b982bc80ab066413a8229015605f410781bb086e074c594800680a700d40068c0d0e9e020c56a4035833208a4305875b006a04d422b8063195500d62f882750c2e08a44cd81250082066430581710236014c2028639006a1ca2024c0250156000c02d807f0436))) (q (q (ReplayFast.packedGroup 6 0x5c3ac400f8e8e004c00787428027002c606875900120adc21580190dd6004c10440198012000415b8379033a11c4220832e802f002415b80b703fe082200ac00b1819004600589bc801b1d3c005c0010016063c00285f30f660032007c00109ce0fe2006c0230002003c00682b5002a001408786c10015003e000800f0022002a007c0010016001400b800f021e1b0200bc009003e1d62005c00b0e8500560048081001a10940af400f8eb2003421281ed0e8d00363ad8001001a003c00a840109c617cc0138016802b000c00a874c802f00240b2800c802b1dfc00081f50a4e138c2f987fb08be25f2007c0010be6003400784e7000a184c38d871d114a22bc00a84010d3e18e200ac0010be6139c30987250d4e2d7c3bf400f801200340438743000200243ac81bd035e0a044808240801b0024000800f001a01a4040840114f21c7465e8746801b0004007800d0023063c5ff87250d4e1b5c002400f801e000400487590be6020420080690e8e32f438e861309b60024042807904c6026c0ca814102a9003e3ac81f701b2095a006c3cf001608ac3d2400b80020684004cb490e7e0004002800d0016043400486c1028e1d0a005cb8f00160022006c009171e014a005c20f0136074411081fd11f62e1c1224009836a00163a6800380060aac00080050016003c00182b112de01bc00482530032309c14c83b709c600342b3804900e2238c0208a0a801b00040078005184e0cbc13c80190252002c001867d056225bc03781d5026a181c1b9824b0022077c5a3821d107a131c00b8bfc80130004002800b00060ac44b78015001a0edc27187470012006c31089f90d6a1a3c1e58a8f0f49006e00084e30fc2088c32c87a28013000400780050252002c0018009056100560008003000a0ac42f983b709c6157c505871b114a242c00a801b00e212e200dc0010006001400583b709c6282c38d890b003a005614c87c9007e1f2a002c0050556000a008c11500f90016002800f0022006400d8747002a009401d401b87261d1c00d8021004b00042718a7911b61c92010c0010be60f3c235401b8006084c04d80a9042204c40ec8984800b003c00880050032000c4b783d300061e8c14c8050800b00143ac4011801e004400d401d80021f841e38a788037000400d804f14f1006e00a875900060a6400d83d300a21e8a00dc00101b2000c058867b050600bc10a83b911dd00564b780028023000400780030136068410983bd002201a400a8105029d005614c80248023000400180050eb2026c1de81a107560a64211802506a229e409b87250282239c3cc400f971e1cfc0058b52801b000c33e81d5088200e45fc831c8017000c33e806503aa07440358b4c800b026c00180d903aa19ec058871102ae0e9400e40038eb600040058003044e0034007886300023284113800f065e00ac3ac8527000a1d3c20284e30ff5003600580030002003427180110e86139465040118002079c0ad81ef1629003600082270029000e00580210002000c00884e30be6003400286130e3a22bc01680190142006a016c8af00220014016874f080a10c43c08295004900b6000800d02520014004c07305060022007c00d0cee04a400284410c0a11d4631800f15e5004600080110059000e000800d000a06840e88031025209e409a80930142092c14a80028063000400682590eb2138c2f986130e3622741c98677006200cc363826080671c8c376871d115e00343c0889f07ea0152018c00103421d0a010c00b000a00c40198034801300bc43f8009004100d60008a790e3a22bc630801b852a1d3c218801a80670004109809b0062003453c871d115e318411081850e6a059c1fa8bdd020100c6000800d0046005600a802d865e1d64015c00d000a328c1bc80d912860e7c1f08af2802b00343ac8ca306f214b400a402384b21d62005c00b004600b4000874f005600c438e8a788063001420288af0f023282016c023001600b43ac82bb000100b600680050e9e1014016401598d2004c00a402d8002185c31c872f120e1ca448580d906f20f5c5ff8761011e00b2011c00d0046002c00280310e9e0004202867714f21c74457843112f61d943e583cd05a6064401c87d08063008c005802b817a0046006867708822fe418e8011007218a41a880350eb1008e0188023005500c600080230c2e002c006875906f214b406c87350e521cbc4858907005a004c0d3820914322ffc63484630f4500b6000852d0bf211c423d8435023228645b385ac8047002c00284050e9d005650c82088017000400682590066218c197800b002a051426d8023005a00dc1fa809b007a023403d8263006100f604d8b87006307e43fd402d8cee00540e8809b00ce04043d3815f01b6176c2ef85d7071204ec046814b005a0b7c19f8d0908f500b6000850f0a1204fc1b9866305b6062a011c001004600cc197800d001600540a284db04b2026c01683f5006e157c0218527008900b6005810102be176c01e402380161d0c00ac27d0045002e0008033065e003412c81d1013600b4018800b07ea105c00a80370faa24ac392871d11ce22bc65e8c2d00d205045c38268806f03ac3bb401580021f5c5ff871d115e25ec3c082950f95002e006867703a2026c00281010f4e057c2ed85d70712301c005801517fa) (ReplayFast.packedGroup 3 0x1e00582b50026001c00788010041003e0098019001e002c0018bbd002e0074015400780160ad4007800b0536001c3ac875b00320074309871d115e005c02b40238046181c567402b90e625ea003c025034a0004003400f8efe002e002800b0032007430987250d4e003c36b400980fe0022014c9f50011009e0f38008800300240d78000804b06f4004402383320022010ca7900010036067800c803f2ffc000401d8be6000200dc281001100662718000802f1014006401589ce0002001c003101d003e00683cb0002002400584e30be6184c3a3871b113a00a4363400b801600144de800f0027002c00289bd002a)) (q (ReplayFast.packedGroup 2 0xc01087250d4e1b5c00580090002008438d889d01560074057801b16aa194a001c001000e002c001852700421c744578909001d004600b8780801f0a7400b863c800300140038001002a07c458b801e80031d0c3ac800b0156009405780b50486000413180c3004e081c2d0801104061bac1a8843f0051) (q (ReplayFast.packedGroup 1 0x222417c82c3001a002c3a180250036008c001800b053e1d240008005000e0084392888919ea1d2a001c003000e0004010871d115e00443ad40038002) (ReplayFast.packedGroup 0 0x38001000a07d400c80210e4a1a9c0cb8007000200140fa80210e4a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2482595 : (runProg 6 (evenMask 217) (s2482595,get4 s2482595 0) p2482595).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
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
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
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
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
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
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h3 h28 h44 h58 h64 h94 h100 h124
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u9 := (R u3 (R u1 Z9 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u67 := (R u3 Z88 3)
  have u7 := Z300
  have u71 := Z301
  have u8 := (R u7 (R u3 Z303 3) 7)
  have u15 := (R u7 (R u3 Z311 3) 7)
  have u23 := (R u7 (R u3 Z312 3) 7)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u33 := (R u3 Z3911 3)
  have u97 := (R u3 Z3912 3)
  have u39 := (R u3 Z3917 3)
  have u103 := (R u3 Z3918 3)
  have u60 := (R (R u3 Z3933 3) u124 124)
  have u4 := (R u7 (R u3 (R u1 Z89 1) 3) 7)
  have u11 := (R u7 (R u3 (R u1 Z99 1) 3) 7)
  have u19 := (R u7 (R u3 (R u1 Z100 1) 3) 7)
  have u35 := (R u7 (R u3 (R u1 Z101 1) 3) 7)
  have good : Claims4 f s2482595 := ⟨⟨⟨⟨⟨⟨(R u65 Z21 65),Z4064,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1213,Z2345,(R u57 Z3015 57)⟩,⟨Z479,Z1434,(R (R Z2511 u17 17) u33 33),(R Z3311 u124 124)⟩,⟨(R u71 Z746 71),(R (R (R Z1632 u28 28) u30 30) u64 64),(R u100 Z2689 100),Z3784⟩,⟨Z958,(R Z2061 u103 103),Z2860,Z3962⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4140,(R u100 Z180 100),(R u100 Z180 100)⟩,Z1235,Z2371,(R u121 Z3132 121)⟩,⟨Z538,(R u94 Z1534 94),(R Z2567 u58 58),Z3509⟩,⟨Z799,(R u100 Z1753 100),Z2764,Z3861⟩,⟨Z1002,Z2148,Z2900,Z3984⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4161,(R u71 Z320 71),(R u71 Z320 71)⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2414,(R u94 Z3194 94)⟩,⟨Z593,(R u94 Z1552 94),Z2630,Z3577⟩,⟨Z864,(R u100 Z1867 100),Z2793,(R u3 Z3897 3)⟩,⟨(R Z1073 u69 69),(R Z2218 u108 108),(R (R u57 Z2929 57) u58 58),Z4012⟩⟩,⟨⟨(R u65 Z424 65),Z1378,Z2463,Z3258⟩,⟨Z652,Z1591,Z2651,Z3665⟩,⟨Z906,(R u101 Z1938 101),(R (R Z2829 u23 23) u39 39),Z3940⟩,⟨(R u71 Z1167 71),(R u101 Z2304 101),(R u121 Z2945 121),Z4041⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4073,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1220,Z2351,(R u121 Z3039 121)⟩,⟨Z484,Z1447,(R u121 Z2525 121),Z3324⟩,⟨Z754,Z1639,(R u101 Z2729 101),Z3823⟩,⟨(R Z967 u67 67),(R u121 Z2100 121),(R Z2880 u64 64),Z3971⟩⟩,⟨⟨⟨Z184,Z4145,Z184,Z184⟩,(R u121 Z1265 121),Z2376,(R u121 Z3142 121)⟩,⟨(R Z545 u67 67),(R u94 Z1538 94),Z2588,Z3534⟩,⟨Z803,Z1758,Z2770,Z3873⟩,⟨Z1017,(R Z2164 u108 108),Z2908,Z3993⟩⟩,⟨⟨(R u71 Z362 71),(R u94 Z1320 94),Z2421,(R u94 Z3204 94)⟩,⟨(R Z597 u108 108),Z1560,Z2637,Z3593⟩,⟨Z882,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2797,(R u3 Z3905 3)⟩,⟨Z1083,Z2222,(R u121 Z2933 121),Z4017⟩⟩,⟨⟨Z440,Z1390,Z2471,Z3262⟩,⟨(R u94 Z684 94),Z1597,(R u60 Z2658 60),Z3710⟩,⟨Z910,Z1957,Z2837,Z3944⟩,⟨(R u71 Z1174 71),(R u101 Z2313 101),(R u121 Z2980 121),Z4045⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z4078,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1224,Z2361,(R u60 (R u44 Z3060 44) 60)⟩,⟨Z491,Z1499,Z2541,Z3337⟩,⟨(R (R Z780 u8 8) u15 15),(R u94 Z1646 94),(R u101 Z2740 101),Z3829⟩,⟨(R (R (R Z991 u4 4) u19 19) u28 28),(R Z2112 u97 97),(R Z2885 u64 64),Z3975⟩⟩,⟨⟨⟨(R Z188 u67 67),Z4149,(R Z188 u67 67),(R Z188 u67 67)⟩,(R u121 Z1274 121),Z2380,(R u121 Z3150 121)⟩,⟨Z573,(R u94 Z1542 94),Z2592,Z3564⟩,⟨(R u65 Z840 65),(R u100 Z1845 100),Z2781,Z3877⟩,⟨Z1021,Z2168,(R u57 Z2919 57),Z3998⟩⟩,⟨⟨(R u71 Z368 71),Z1338,(R Z2433 u103 103),(R Z3233 u64 64)⟩,⟨Z631,Z1582,Z2642,Z3616⟩,⟨Z895,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2802,(R u3 Z3923 3)⟩,⟨(R u94 Z1110 94),(R u60 (R u44 Z2233 44) 60),(R u121 Z2937 121),Z4026⟩⟩,⟨⟨Z459,Z1421,(R Z2482 u108 108),Z3294⟩,⟨(R u94 Z698 94),Z1604,Z2674,Z3752⟩,⟨Z944,(R u100 Z2050 100),Z2845,Z3953⟩,⟨Z1193,(R u101 Z2322 101),(R u60 (R u57 Z3000 57) 60),Z4050⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z4135,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1228,Z2367,(R u57 Z3110 57)⟩,⟨Z525,(R u94 Z1530 94),(R Z2562 u58 58),Z3420⟩,⟨Z794,(R u100 Z1749 100),Z2753,Z3854⟩,⟨(R (R Z996 u4 4) u28 28),(R u44 Z2130 44),Z2889,Z3980⟩⟩,⟨⟨⟨Z287,Z4156,Z287,Z287⟩,(R u121 Z1280 121),(R (R Z2404 u15 15) u39 39),(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨Z578,(R u94 Z1546 94),(R Z2616 u19 19),Z3570⟩,⟨(R u65 Z851 65),(R u100 Z1857 100),Z2788,Z3882⟩,⟨Z1062,Z2213,(R u57 Z2924 57),Z4008⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z1364 u11 11) u28 28),Z2439,Z3240⟩,⟨(R Z647 u69 69),Z1586,Z2646,Z3632⟩,⟨Z902,(R u101 Z1933 101),Z2806,(R u3 Z3931 3)⟩,⟨(R u71 Z1158 71),(R u60 (R u44 Z2242 44) 60),(R u121 Z2941 121),Z4032⟩⟩,⟨⟨Z470,Z1426,(R Z2486 u108 108),Z3304⟩,⟨(R u71 Z739 71),(R (R (R Z1628 u28 28) u30 30) u64 64),Z2680,Z3776⟩,⟨Z950,(R u100 Z2054 100),(R Z2855 u103 103),Z3958⟩,⟨(R (R Z1205 u8 8) u23 23),Z2335,(R u57 Z3010 57),Z4059⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4070,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1215,Z2346,(R u121 Z3036 121)⟩,⟨Z480,Z1437,(R u121 Z2516 121),(R Z3313 u124 124)⟩,⟨(R u71 Z748 71),(R u94 Z1633 94),(R u100 Z2692 100),Z3789⟩,⟨Z961,Z2064,Z2863,Z3963⟩⟩,⟨⟨⟨Z181,Z4141,Z181,Z181⟩,(R u57 Z1239 57),Z2372,(R u121 Z3136 121)⟩,⟨(R Z540 u67 67),(R u94 Z1535 94),Z2577,Z3510⟩,⟨Z800,(R u100 Z1754 100),Z2766,Z3862⟩,⟨Z1005,Z2150,Z2901,Z3990⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4163,(R u71 Z321 71),(R u71 Z321 71)⟩,(R (R Z1312 u28 28) u58 58),Z2415,(R u94 Z3200 94)⟩,⟨(R Z594 u108 108),Z1553,Z2632,Z3579⟩,⟨Z875,(R (R u100 Z1868 100) u108 108),Z2794,(R u3 Z3899 3)⟩,⟨(R Z1074 u69 69),(R Z2219 u108 108),(R u121 Z2930 121),Z4013⟩⟩,⟨⟨(R u65 Z427 65),Z1384,Z2464,Z3259⟩,⟨Z653,Z1592,(R u60 Z2652 60),Z3666⟩,⟨Z907,(R u101 Z1939 101),Z2833,Z3941⟩,⟨(R u71 Z1169 71),(R u101 Z2307 101),(R u121 Z2977 121),Z4042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4074,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1221,Z2356,(R u121 Z3040 121)⟩,⟨Z485,(R Z1469 u30 30),(R u121 Z2529 121),Z3331⟩,⟨Z758,Z1641,(R u101 Z2732 101),Z3826⟩,⟨(R Z968 u67 67),(R u121 Z2102 121),(R Z2881 u64 64),Z3972⟩⟩,⟨⟨⟨(R u100 Z185 100),Z4146,(R u100 Z185 100),(R u100 Z185 100)⟩,(R u121 Z1268 121),Z2377,(R u121 Z3143 121)⟩,⟨Z546,(R u94 Z1539 94),Z2589,Z3548⟩,⟨Z804,(R Z1763 u97 97),Z2771,Z3874⟩,⟨Z1018,(R Z2165 u108 108),Z2909,Z3994⟩⟩,⟨⟨(R u71 Z365 71),(R u94 Z1325 94),Z2427,Z3205⟩,⟨(R Z598 u108 108),Z1566,Z2639,Z3613⟩,⟨Z891,(R u101 Z1891 101),Z2798,(R u3 Z3907 3)⟩,⟨(R Z1102 u30 30),(R u60 (R u44 Z2226 44) 60),(R u121 Z2934 121),Z4018⟩⟩,⟨⟨Z452,Z1391,Z2475,Z3263⟩,⟨(R u94 Z690 94),Z1598,Z2660,Z3713⟩,⟨Z911,Z2011,Z2839,Z3945⟩,⟨(R u71 Z1175 71),(R u101 Z2316 101),(R u121 Z2981 121),Z4046⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4132,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1225,Z2362,(R (R u60 (R (R Z3074 u28 28) u58 58) 60) u64 64)⟩,⟨Z520,(R u94 Z1527 94),Z2548,Z3339⟩,⟨Z788,Z1657,(R u101 Z2742 101),Z3830⟩,⟨(R (R Z992 u19 19) u28 28),Z2117,Z2886,Z3976⟩⟩,⟨⟨⟨Z267,Z4151,Z267,Z267⟩,(R u121 Z1276 121),Z2381,Z3158⟩,⟨Z574,(R u94 Z1543 94),Z2593,Z3566⟩,⟨(R u65 Z843 65),(R u100 Z1847 100),Z2783,Z3879⟩,⟨Z1022,(R Z2169 u108 108),(R u57 Z2920 57),Z3999⟩⟩,⟨⟨(R u71 Z369 71),Z1341,(R Z2434 u103 103),(R Z3234 u64 64)⟩,⟨Z638,Z1583,Z2643,Z3617⟩,⟨Z897,(R u37 Z1910 37),Z2803,(R u3 Z3925 3)⟩,⟨(R u94 Z1111 94),(R u60 (R u44 Z2235 44) 60),(R u121 Z2938 121),Z4028⟩⟩,⟨⟨(R (R Z462 u2 2) u9 9),Z1422,(R Z2483 u108 108),Z3298⟩,⟨Z700,Z1605,(R u100 Z2676 100),Z3756⟩,⟨Z945,Z2051,Z2847,Z3954⟩,⟨Z1195,Z2325,(R u60 (R u57 Z3001 57) 60),Z4056⟩⟩⟩,⟨⟨⟨⟨Z87,Z4136,Z87,Z87⟩,Z1229,Z2368,(R u57 Z3111 57)⟩,⟨Z526,(R u94 Z1531 94),(R Z2563 u58 58),Z3439⟩,⟨Z795,(R u100 Z1750 100),Z2755,Z3858⟩,⟨Z997,(R u44 Z2132 44),Z2894,Z3981⟩⟩,⟨⟨⟨Z291,Z4157,Z291,Z291⟩,Z1282,Z2409,(R (R Z3183 u30 30) u58 58)⟩,⟨Z583,(R u94 Z1547 94),(R (R Z2618 u19 19) u35 35),Z3572⟩,⟨(R u65 Z853 65),(R u100 Z1860 100),Z2790,Z3883⟩,⟨Z1067,Z2214,(R u57 Z2925 57),Z4009⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z1365 u11 11) u19 19) u28 28),(R u44 Z2442 44),Z3247⟩,⟨(R Z649 u69 69),Z1588,Z2647,Z3635⟩,⟨Z903,(R u101 Z1934 101),Z2807,(R u3 Z3935 3)⟩,⟨(R u71 Z1161 71),(R u37 Z2278 37),(R u121 Z2942 121),Z4033⟩⟩,⟨⟨Z476,Z1428,(R Z2487 u108 108),Z3305⟩,⟨(R u71 Z740 71),(R (R (R Z1629 u28 28) u30 30) u64 64),(R u100 Z2683 100),Z3778⟩,⟨Z952,(R u100 Z2055 100),(R Z2856 u103 103),Z3959⟩,⟨Z1209,Z2339,(R u57 Z3011 57),Z4060⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z4071,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1217,Z2348,(R u121 Z3037 121)⟩,⟨Z481,(R Z1442 u124 124),(R u121 Z2519 121),(R Z3316 u124 124)⟩,⟨(R u71 Z749 71),(R u94 Z1634 94),Z2700,Z3816⟩,⟨(R Z964 u67 67),(R u121 Z2093 121),Z2866,Z3964⟩⟩,⟨⟨⟨(R u100 Z182 100),Z4142,(R u100 Z182 100),(R u100 Z182 100)⟩,(R u57 Z1242 57),Z2374,(R u121 Z3137 121)⟩,⟨(R Z541 u67 67),(R u94 Z1536 94),Z2584,Z3512⟩,⟨Z801,Z1755,Z2767,Z3864⟩,⟨Z1007,Z2161,Z2906,Z3991⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4164,(R u71 Z330 71),(R u71 Z330 71)⟩,(R (R Z1313 u30 30) u58 58),Z2418,(R u94 Z3202 94)⟩,⟨(R Z595 u108 108),Z1554,Z2633,Z3589⟩,⟨Z877,(R (R u100 Z1869 100) u108 108),Z2795,(R u3 Z3901 3)⟩,⟨Z1076,(R Z2220 u108 108),(R u121 Z2931 121),Z4015⟩⟩,⟨⟨(R u65 Z430 65),Z1388,Z2465,Z3260⟩,⟨Z657,Z1594,Z2654,Z3668⟩,⟨Z908,(R u101 Z1940 101),Z2834,Z3942⟩,⟨(R u71 Z1171 71),(R u101 Z2310 101),(R u121 Z2978 121),Z4043⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4075,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1222,Z2358,(R u121 Z3041 121)⟩,⟨Z486,(R Z1470 u30 30),(R u121 Z2532 121),Z3333⟩,⟨Z770,(R u94 Z1643 94),(R u101 Z2734 101),Z3827⟩,⟨(R Z969 u67 67),(R u121 Z2106 121),(R Z2883 u64 64),Z3973⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4147,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u121 Z1270 121),Z2378,(R u121 Z3144 121)⟩,⟨(R u44 Z559 44),(R u94 Z1540 94),Z2590,Z3551⟩,⟨Z805,(R u100 Z1799 100),Z2776,Z3875⟩,⟨Z1019,(R Z2166 u108 108),Z2910,Z3995⟩⟩,⟨⟨(R u71 Z366 71),(R u94 Z1326 94),(R Z2430 u103 103),Z3211⟩,⟨Z599,Z1580,Z2640,Z3614⟩,⟨Z892,(R u101 Z1892 101),Z2799,(R u3 Z3909 3)⟩,⟨(R u94 Z1104 94),(R u44 Z2227 44),(R u121 Z2935 121),Z4019⟩⟩,⟨⟨Z453,Z1392,Z2476,Z3292⟩,⟨(R u94 Z694 94),Z1600,(R u60 Z2662 60),Z3733⟩,⟨Z913,(R u100 Z2048 100),Z2841,Z3951⟩,⟨Z1177,(R u101 Z2317 101),(R u121 Z2982 121),Z4048⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z4133,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1226,Z2365,Z3105⟩,⟨Z522,(R u94 Z1528 94),Z2554,Z3341⟩,⟨Z790,Z1712,(R u101 Z2745 101),Z3833⟩,⟨(R (R (R Z994 u4 4) u19 19) u28 28),(R u44 Z2121 44),Z2887,Z3978⟩⟩,⟨⟨⟨Z284,Z4153,Z284,Z284⟩,(R u121 Z1277 121),Z2382,(R (R Z3179 u58 58) u64 64)⟩,⟨Z575,(R u94 Z1544 94),Z2594,Z3568⟩,⟨(R u65 Z845 65),(R u100 Z1848 100),Z2784,Z3880⟩,⟨Z1023,Z2170,(R u57 Z2922 57),Z4000⟩⟩,⟨⟨(R u71 Z370 71),(R (R (R Z1362 u11 11) u19 19) u28 28),Z2435,(R Z3235 u64 64)⟩,⟨Z644,Z1584,Z2644,Z3619⟩,⟨Z899,(R u37 Z1913 37),Z2804,(R u3 Z3927 3)⟩,⟨(R u94 Z1113 94),(R u44 Z2236 44),(R u121 Z2939 121),Z4029⟩⟩,⟨⟨Z467,Z1423,(R Z2484 u108 108),Z3299⟩,⟨(R u71 Z733 71),Z1606,Z2677,Z3773⟩,⟨Z947,Z2052,Z2850,Z3955⟩,⟨Z1197,Z2329,(R u60 (R u57 Z3002 57) 60),Z4057⟩⟩⟩,⟨⟨⟨⟨Z178,Z4138,Z178,Z178⟩,Z1231,Z2369,(R u57 Z3112 57)⟩,⟨Z529,(R u94 Z1532 94),(R Z2565 u58 58),Z3447⟩,⟨Z796,(R u100 Z1751 100),Z2758,Z3859⟩,⟨Z1000,Z2135,Z2895,Z3982⟩⟩,⟨⟨⟨(R Z294 u69 69),Z4158,(R Z294 u69 69),(R Z294 u69 69)⟩,Z1288,Z2411,(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨Z584,(R u94 Z1550 94),(R (R Z2619 u19 19) u35 35),Z3574⟩,⟨(R u65 Z856 65),(R (R u100 Z1865 100) u108 108),Z2791,Z3886⟩,⟨(R Z1070 u69 69),Z2216,(R u57 Z2927 57),Z4010⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z1366 u11 11) u19 19) u28 28),(R u44 Z2446 44),Z3253⟩,⟨(R Z650 u69 69),Z1589,Z2648,Z3661⟩,⟨Z904,(R u101 Z1936 101),Z2808,(R u3 Z3937 3)⟩,⟨(R u71 Z1163 71),(R u37 Z2291 37),(R u121 Z2943 121),Z4034⟩⟩,⟨⟨Z477,Z1431,Z2488,Z3306⟩,⟨(R u71 Z742 71),(R (R Z1630 u30 30) u64 64),(R u100 Z2685 100),Z3780⟩,⟨Z954,(R u100 Z2056 100),(R Z2858 u103 103),Z3960⟩,⟨Z1210,Z2341,(R u57 Z3012 57),Z4061⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z4072,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,Z1219,Z2349,(R u121 Z3038 121)⟩,⟨Z482,(R Z1444 u124 124),(R u121 Z2523 121),Z3318⟩,⟨(R u71 Z751 71),(R u94 Z1635 94),(R u37 Z2703 37),Z3820⟩,⟨(R Z966 u67 67),(R u121 Z2096 121),Z2872,Z3965⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4143,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u57 Z1248 57),Z2375,(R u121 Z3138 121)⟩,⟨(R Z544 u67 67),(R u94 Z1537 94),Z2586,Z3515⟩,⟨Z802,Z1756,Z2768,Z3868⟩,⟨Z1009,Z2163,Z2907,Z3992⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z4167,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2420,(R u94 Z3203 94)⟩,⟨(R Z596 u108 108),Z1557,Z2636,Z3591⟩,⟨Z879,(R (R u100 Z1870 100) u108 108),Z2796,(R u3 Z3903 3)⟩,⟨Z1080,(R Z2221 u108 108),(R u121 Z2932 121),Z4016⟩⟩,⟨⟨Z436,Z1389,Z2470,Z3261⟩,⟨(R u94 Z681 94),Z1595,(R u60 Z2656 60),Z3670⟩,⟨Z909,(R u101 Z1941 101),Z2836,Z3943⟩,⟨(R u71 Z1172 71),(R u101 Z2311 101),(R u121 Z2979 121),Z4044⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4077,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1223,Z2359,(R Z3050 u124 124)⟩,⟨Z487,(R u94 Z1474 94),(R Z2537 u97 97),Z3335⟩,⟨Z774,(R u94 Z1644 94),(R u101 Z2736 101),Z3828⟩,⟨Z970,(R u121 Z2109 121),(R Z2884 u64 64),Z3974⟩⟩,⟨⟨⟨(R u100 Z187 100),Z4148,(R u100 Z187 100),(R u100 Z187 100)⟩,(R u121 Z1271 121),Z2379,(R u121 Z3149 121)⟩,⟨(R (R (R Z567 u4 4) u11 11) u28 28),(R u94 Z1541 94),Z2591,Z3563⟩,⟨Z808,(R (R (R Z1817 u67 67) u97 97) u103 103),Z2780,Z3876⟩,⟨Z1020,(R Z2167 u108 108),Z2911,Z3997⟩⟩,⟨⟨(R u71 Z367 71),(R u94 Z1331 94),(R Z2432 u103 103),(R Z3232 u64 64)⟩,⟨(R (R (R Z621 u5 5) u9 9) u15 15),Z1581,Z2641,Z3615⟩,⟨Z894,(R u101 Z1901 101),Z2801,(R u3 Z3921 3)⟩,⟨(R u94 Z1107 94),(R u60 (R u44 Z2229 44) 60),(R u121 Z2936 121),Z4025⟩⟩,⟨⟨Z456,Z1393,Z2477,Z3293⟩,⟨(R u94 Z697 94),Z1603,(R u60 Z2665 60),Z3746⟩,⟨Z915,(R u100 Z2049 100),Z2843,Z3952⟩,⟨Z1182,(R u101 Z2320 101),Z2999,Z4049⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z4134,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1227,Z2366,(R u57 Z3106 57)⟩,⟨Z523,(R u94 Z1529 94),Z2557,Z3415⟩,⟨Z791,(R (R (R Z1734 u2 2) u33 33) u36 36),Z2748,Z3837⟩,⟨(R (R (R Z995 u4 4) u19 19) u28 28),(R u44 Z2128 44),Z2888,Z3979⟩⟩,⟨⟨⟨Z285,Z4154,Z285,Z285⟩,(R u121 Z1279 121),Z2388,(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨Z577,(R u94 Z1545 94),(R Z2615 u35 35),Z3569⟩,⟨(R u65 Z849 65),(R u100 Z1856 100),Z2786,Z3881⟩,⟨Z1058,Z2207,(R u57 Z2923 57),Z4001⟩⟩,⟨⟨Z386,(R (R Z1363 u19 19) u28 28),(R u44 Z2436 44),(R Z3236 u64 64)⟩,⟨(R Z646 u69 69),Z1585,Z2645,Z3620⟩,⟨Z901,(R u101 Z1932 101),Z2805,(R u3 Z3929 3)⟩,⟨(R u94 Z1120 94),(R u60 (R u44 Z2239 44) 60),(R u121 Z2940 121),Z4030⟩⟩,⟨⟨Z469,Z1425,Z2485,Z3300⟩,⟨(R u71 Z736 71),(R (R Z1627 u28 28) u30 30),(R u100 Z2679 100),Z3775⟩,⟨Z948,Z2053,(R Z2853 u103 103),Z3956⟩,⟨Z1200,Z2332,(R u60 (R u57 Z3003 57) 60),Z4058⟩⟩⟩,⟨⟨⟨⟨Z179,Z4139,Z179,Z179⟩,Z1232,Z2370,(R u57 Z3118 57)⟩,⟨Z535,(R u94 Z1533 94),(R Z2566 u58 58),Z3472⟩,⟨Z797,(R u100 Z1752 100),Z2762,Z3860⟩,⟨Z1001,(R Z2142 u58 58),Z2898,Z3983⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4160,(R Z298 u69 69),(R Z298 u69 69)⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2412,(R u94 Z3193 94)⟩,⟨Z586,(R u94 Z1551 94),Z2627,Z3575⟩,⟨Z859,(R (R u100 Z1866 100) u108 108),Z2792,(R u3 Z3895 3)⟩,⟨(R Z1072 u69 69),(R Z2217 u108 108),(R u57 Z2928 57),Z4011⟩⟩,⟨⟨(R u65 Z422 65),Z1375,(R u44 Z2448 44),Z3257⟩,⟨(R Z651 u69 69),Z1590,(R u60 Z2649 60),Z3663⟩,⟨Z905,(R u101 Z1937 101),Z2811,Z3939⟩,⟨(R u71 Z1165 71),Z2299,(R u121 Z2944 121),Z4035⟩⟩,⟨⟨Z478,Z1432,(R u57 Z2490 57),Z3310⟩,⟨(R u71 Z745 71),(R (R Z1631 u28 28) u64 64),Z2686,Z3783⟩,⟨Z956,Z2057,Z2859,Z3961⟩,⟨Z1212,Z2343,(R u57 Z3014 57),Z4063⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2482595 ok2482595)
