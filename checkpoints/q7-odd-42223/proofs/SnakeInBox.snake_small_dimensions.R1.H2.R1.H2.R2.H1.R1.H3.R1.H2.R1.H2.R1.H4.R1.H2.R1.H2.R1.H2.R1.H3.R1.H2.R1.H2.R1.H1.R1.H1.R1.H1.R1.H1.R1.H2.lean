import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2478605 : Store4 := (node (node (node (node (node (lf 141839281831940) (lf 62125695672361) (lf 6107602973) (lf 141303419248833)) (node (lf 1745053) (lf 68723570745373) (lf 61029808136231) (lf 3457325)) (node (lf 12819095707) (lf 117111747322053) (lf 139104396091627) (lf 3342687)) (node (lf 127005875364007) (lf 123709085524113) (lf 2056419) (lf 1376296))) (node (node (lf 110512261177481) (lf 106114751733905) (lf 69825364451415) (lf 3227913)) (node (lf 118209782145171) (lf 69823216672815) (lf 62129454243881) (lf 3375425)) (node (lf 53328528744465) (lf 1646665) (lf 9298226494919463764140) (lf 3539303)) (node (lf 32438613270563) (lf 5973385299) (lf 16577650871) (lf 125359358771296))) (node (node (lf 1433759) (lf 93696104730989123407855654) (lf 6510223393) (lf 3490067)) (node (lf 32437673631771) (lf 140200551866527) (lf 1049465172316979368) (lf 3424585)) (node (lf 7084274890716363292816) (lf 1925339) (lf 132507192058031) (lf 3359091)) (node (lf 11068532865973856059404) (lf 9076798001593970114710) (lf 16980590828) (lf 11068532865973856059404))) (node (node (lf 7674638256168252833928) (lf 11584834534455804051498) (lf 6913024035) (lf 3391779)) (node (lf 10537361549) (lf 11806208975238779502624) (lf 1941613) (lf 3490133)) (node (lf 1876141) (lf 62127843418185) (lf 141303419314385) (lf 3441023)) (node (lf 12819243183) (lf 123709622493337) (lf 140203773386943) (lf 12819243183)))) (node (node (node (lf 4630618117) (lf 35737416572945) (lf 6510256157) (lf 3195139)) (node (lf 30238247673875) (lf 35738356244511) (lf 108203214782563297027211302) (lf 3408183)) (node (lf 14966841503) (lf 116561924391109) (lf 139104127639725) (lf 3514795)) (node (lf 57727649128487) (lf 5839167571) (lf 2023543) (lf 1409068))) (node (node (lf 24740957921293) (lf 8855301943827497320616) (lf 123710025195735) (lf 3244301)) (node (lf 1253401) (lf 106115691405487) (lf 57731139051561) (lf 3506497)) (node (lf 106113677910173) (lf 99135754527527676485861384) (lf 69826572574823) (lf 3539307)) (node (lf 102816082665643) (lf 52232775720983) (lf 16980598971) (lf 1867876))) (node (node (lf 5435957261) (lf 93696104730988573316399126) (lf 141302345441441) (lf 3424537)) (node (lf 10404369013426501156891) (lf 9371810785588751548590) (lf 7315742819) (lf 3195211)) (node (lf 1368227) (lf 663629) (lf 1080995317913796782) (lf 3449251)) (node (lf 1433647) (lf 48934106603545) (lf 1720444884563640414) (lf 1433647))) (node (node (lf 1237139) (lf 137451705688234) (lf 15369789603) (lf 3326247)) (node (lf 4228128799) (lf 140750441922736) (lf 59930565189677) (lf 3424599)) (node (lf 56627600613411) (lf 53331750363153) (lf 9445818464106941382832) (lf 102264782405656)) (node (lf 16040452267) (lf 1008925627771322520) (lf 9445881521099197104318) (lf 16040452267)))) (node (node (node (lf 40133852209157) (lf 106114751783085) (lf 8389304349) (lf 3350935)) (node (lf 47832447000599) (lf 69823350956087) (lf 9076843046387410583718) (lf 3522871)) (node (lf 35736342749209) (lf 56630687899719) (lf 139104396091565) (lf 3424613)) (node (lf 10920724719606218145800) (lf 14430150867) (lf 7986798679) (lf 109963645616186))) (node (node (lf 9887797112474236461060) (lf 3691405347) (lf 140202833862815) (lf 3244303)) (node (lf 10330573028833030774806) (lf 106115691372703) (lf 128108608659657) (lf 3342661)) (node (lf 123708011454623) (lf 7969930299079227113608) (lf 69826438291503) (lf 3309935)) (node (lf 1053937981860438178) (lf 103367511405016791359471638) (lf 16846250171) (lf 2064508))) (node (node (lf 82209907429036952849055752) (lf 135252682399894) (lf 1153045214564843680) (lf 3195163)) (node (lf 120409073868947) (lf 9371806279240076607646) (lf 13355938164705535475754) (lf 3342667)) (node (lf 15235113123) (lf 893005) (lf 13577312605488510992464) (lf 3391869)) (node (lf 7449485359) (lf 53332287332377) (lf 14093884494345342271550) (lf 7449485359))) (node (node (lf 14161207443) (lf 35738222026781) (lf 1876069) (lf 3457321)) (node (lf 4228112407) (lf 1613893) (lf 62129722662957) (lf 3195229)) (node (lf 10847144907794660253730) (lf 12396716465226405969936) (lf 974899) (lf 94568469331996)) (node (lf 8781505959783715651750) (lf 14967070931) (lf 141304359002337) (lf 8781505959783715651750)))) (node (node (node (lf 40134926082057) (lf 132504104607919) (lf 69825498701915) (lf 3522821)) (node (lf 100615582834835) (lf 34638576148511) (lf 62129454243941) (lf 3522875)) (node (lf 53328528777241) (lf 127008023060679) (lf 130307497500845) (lf 3359079)) (node (lf 89464347826477860678582280) (lf 14430134419) (lf 17114783959) (lf 123158724870216))) (node (node (lf 385041) (lf 1499191) (lf 1144036915530088606) (lf 3440913)) (node (lf 10805780631) (lf 105015911309487) (lf 132506789388489) (lf 3293511)) (node (lf 106113677861009) (lf 876635) (lf 132507192090855) (lf 3441009)) (node (lf 11068316686594672508940) (lf 8191327264458147414166) (lf 141304224768237) (lf 11068316686594672508940))) (node (node (lf 10805715081) (lf 35737953558553) (lf 6913040483) (lf 3359007)) (node (lf 18143888236557) (lf 35738356162593) (lf 15906726059) (lf 3375445)) (node (lf 1876131) (lf 13758931085) (lf 13577312605488242360368) (lf 3539325)) (node (lf 4228243495) (lf 119311441764553) (lf 141304358887615) (lf 4228243495))) (node (node (lf 14295474323) (lf 68723570860061) (lf 1603340847951945796) (lf 3244331)) (node (lf 10805829783) (lf 55530236715013) (lf 68726792429613) (lf 3244383)) (node (lf 100617059377319) (lf 132506252353741) (lf 1666396739890462770) (lf 123156577386536)) (node (lf 35737416622121) (lf 1126021967331868826) (lf 141304358772929) (lf 35737416622121))))) (node (node (node (node (lf 1335443) (lf 35737416605713) (lf 8389353501) (lf 1157564758318907584)) (node (lf 116558702772370) (lf 1564735) (lf 108203214782563847118798918) (lf 3522861)) (node (lf 14966579355) (lf 125907840344261) (lf 132507057873069) (lf 3440993)) (node (lf 819750800968704162) (lf 132505178546321) (lf 2056403) (lf 139649252048936))) (node (node (lf 92369178460297) (lf 132504104607913) (lf 69825364418591) (lf 3326217)) (node (lf 118209782210711) (lf 69823216672799) (lf 57731273269289) (lf 3408193)) (node (lf 53330676293657) (lf 48933703852103) (lf 1957999) (lf 3228009)) (node (lf 58827831877675) (lf 1531272257522516036) (lf 17114833147) (lf 1835104))) (node (node (lf 11678236816) (lf 93696104730989123407855638) (lf 12986944728738332016672) (lf 3522835)) (node (lf 32437539397651) (lf 140200551833775) (lf 1080992018976014504) (lf 3457353)) (node (lf 1335331) (lf 15705260236) (lf 140203907735727) (lf 3424627)) (node (lf 11068532865974057410572) (lf 1777753) (lf 17181941996) (lf 11068532865974057410572))) (node (node (lf 1204243) (lf 11584834534455804051482) (lf 13060772241828668530722) (lf 3211559)) (node (lf 87971467575436) (lf 11806208975238511067168) (lf 62129722712165) (lf 3539285)) (node (lf 125355869667490) (lf 62128917192781) (lf 9445818464107210014928) (lf 3473791)) (node (lf 16040468655) (lf 123709622395033) (lf 9445881521099734106334) (lf 16040468655)))) (node (node (node (lf 1170973287317045253) (lf 62126769446953) (lf 8389402653) (lf 3227907)) (node (lf 47830433718291) (lf 69823350956091) (lf 9076870068535266394310) (lf 3424567)) (node (lf 8191210140627843104918) (lf 125358017413317) (lf 139104396091621) (lf 3309923)) (node (lf 31338833174537) (lf 6107603027) (lf 8523800679) (lf 117659958689846))) (node (node (lf 42334217707533) (lf 8855234388183685070992) (lf 140202833862875) (lf 3326221)) (node (lf 18143619768329) (lf 106115691405471) (lf 62129453998121) (lf 3522881)) (node (lf 123705863954589) (lf 128107132035271) (lf 62129856897071) (lf 3211631)) (node (lf 102815948431523) (lf 52232641372183) (lf 17114816747) (lf 131956831289446))) (node (node (lf 2214731785) (lf 105015642742935) (lf 1153045214564909264) (lf 3473689)) (node (lf 102815008792731) (lf 9371810785588751548574) (lf 7315742763) (lf 3244363)) (node (lf 1400995) (lf 5436448781) (lf 1144046262788374702) (lf 3187075)) (node (lf 3288719403) (lf 53332287348809) (lf 1720444884563640382) (lf 3288719403))) (node (node (lf 1269907) (lf 137451705688218) (lf 15772475619) (lf 3375401)) (node (lf 6375612447) (lf 140750441922720) (lf 68726792478765) (lf 3473751)) (node (lf 30239724216359) (lf 62127843385361) (lf 9445818463007429755056) (lf 1245208)) (node (lf 12819226791) (lf 1794139) (lf 9445881518900173848766) (lf 12819226791)))) (node (node (node (lf 40134925950981) (lf 132503030849709) (lf 8389238813) (lf 3391749)) (node (lf 30238650327059) (lf 69823350956079) (lf 9076870068535266164902) (lf 3359035)) (node (lf 53328528793625) (lf 179226167279687) (lf 132507057627309) (lf 3457381)) (node (lf 10920940896786848227366) (lf 14698586323) (lf 7986798647) (lf 1523770))) (node (node (lf 112710479126669) (lf 3691405331) (lf 140202699612375) (lf 3260687)) (node (lf 10330573028832560988168) (lf 140200686117047) (lf 128108608659625) (lf 3211591)) (node (lf 106113677893777) (lf 8560226109437932765320) (lf 13503521126143666995246) (lf 3342703)) (node (lf 1053944579064422562) (lf 103367511432038939215052822) (lf 16846119099) (lf 2080894))) (node (node (lf 10805715085) (lf 135252212498582) (lf 9445746397715736690848) (lf 3277083)) (node (lf 981871590655615122) (lf 1581121) (lf 16040960235) (lf 3178833)) (node (lf 1384611) (lf 15906513101) (lf 13577312605488510992432) (lf 3416479)) (node (lf 3154468903) (lf 48933972287513) (lf 141304358985967) (lf 3154468903))) (node (node (lf 14161240211) (lf 68723839311931) (lf 13134568226422340206660) (lf 3506473)) (node (lf 6375596055) (lf 55530505183301) (lf 68727060930637) (lf 3277149)) (node (lf 10847144912193109418018) (lf 12396716473473078755344) (lf 811091) (lf 102265050841116)) (node (lf 1450033) (lf 14967070875) (lf 141304359002305) (lf 1450033)))) (node (node (node (lf 9740205143287027277828) (lf 106114751766673) (lf 69825498701911) (lf 3547567)) (node (lf 100615985504407) (lf 69823216705591) (lf 57731273498697) (lf 3277119)) (node (lf 35736342732817) (lf 14362935495) (lf 139104127393965) (lf 3424615)) (node (lf 10920940896786848227336) (lf 14698569875) (lf 17114783927) (lf 1638472))) (node (node (lf 148437157003280) (lf 34638307680279) (lf 1843297) (lf 3457297)) (node (lf 10805780617) (lf 105015911309471) (lf 132506789388457) (lf 3342663)) (node (lf 123705863905425) (lf 181426532859980) (lf 140203907735787) (lf 3457393)) (node (lf 11068532865974057410602) (lf 9076798002144061571222) (lf 140754468946156) (lf 11068532865974057410602))) (node (node (lf 11879587985) (lf 31339772715033) (lf 7181475939) (lf 3522847)) (node (lf 4093911069) (lf 96716463925156082222497824) (lf 16040943843) (lf 3391829)) (node (lf 1417385) (lf 15906480269) (lf 13577312604388730732592) (lf 3359103)) (node (lf 7449468967) (lf 123709622509769) (lf 140204578824415) (lf 7449468967))) (node (node (lf 1745043) (lf 35738221912093) (lf 15906676963) (lf 3326251)) (node (lf 12819112095) (lf 55531042086981) (lf 59930162339885) (lf 3277151)) (node (lf 127005875314855) (lf 123709085556881) (lf 2056439) (lf 125355600674856)) (node (lf 62126769446959) (lf 6510305365) (lf 141304224686305) (lf 62126769446959))))) (node (node (node (node (lf 1327250) (lf 62126769446957) (lf 6510256205) (lf 1157563658807279808)) (node (lf 1237015) (lf 35738356244535) (lf 108203214782563847118798886) (lf 3457327)) (node (lf 12819095703) (lf 125908377215173) (lf 139104127639781) (lf 3473761)) (node (lf 1035923583082487970) (lf 132506252353681) (lf 1859795) (lf 102266124582956))) (node (node (lf 1155085) (lf 132503030800529) (lf 12913153249393756520478) (lf 3178765)) (node (lf 819742003801809042) (lf 96114251522628260181950494) (lf 62129454227529) (lf 3440961)) (node (lf 87046200935750735069642768) (lf 99135754527523827993837576) (lf 62129856929895) (lf 3359083)) (node (lf 10994736874783114616866) (lf 118761551708356) (lf 16980599019) (lf 126459138850916))) (node (node (lf 1187857) (lf 93696104703966975552176150) (lf 123710025113761) (lf 3375385)) (node (lf 50031738724379) (lf 140200551833759) (lf 1925227) (lf 3490121)) (node (lf 2886000675) (lf 1679437) (lf 140203773485287) (lf 3539315)) (node (lf 15906218155) (lf 53332287348821) (lf 2089087) (lf 15906218155))) (node (node (lf 1812127763) (lf 11584834534455803985946) (lf 15504023779) (lf 3227943)) (node (lf 1302559) (lf 11806208974138999439392) (lf 68727060930667) (lf 3359063)) (node (lf 1368103) (lf 62127843418129) (lf 9445818464107210014896) (lf 3539327)) (node (lf 11745452199) (lf 1008925627905638552) (lf 9445881521099734106302) (lf 11745452199)))) (node (node (node (lf 1122313) (lf 62125695639569) (lf 8389304397) (lf 3252619)) (node (lf 30238650343447) (lf 35738356211759) (lf 9076870068535266394278) (lf 3473719)) (node (lf 1318945) (lf 125358554316997) (lf 132507057823949) (lf 3375461)) (node (lf 57728185999399) (lf 5704933395) (lf 8523800663) (lf 1490998))) (node (node (lf 24740957888517) (lf 8855301943827363070096) (lf 140202833862871) (lf 3162383)) (node (lf 10330428900450345598984) (lf 140200686117051) (lf 13282160193960349040712) (lf 3547567)) (node (lf 106113677910169) (lf 128107668906183) (lf 69826572574767) (lf 3260783)) (node (lf 129205167038635) (lf 103367511432038939215151174) (lf 17114816731) (lf 1884262))) (node (node (lf 5435957257) (lf 104465886920854) (lf 1013431976446263456) (lf 3490073)) (node (lf 102814874558611) (lf 9371810785588751483038) (lf 7449960491) (lf 3260747)) (node (lf 1859747) (lf 630853) (lf 1144045712696983726) (lf 3219847)) (node (lf 3288719399) (lf 53332287348761) (lf 1720444884563509310) (lf 3288719399))) (node (node (lf 1728659) (lf 137451504222362) (lf 15504007331) (lf 3408169)) (node (lf 2080595991) (lf 1153027620231053472) (lf 68727060930661) (lf 3490135)) (node (lf 56628540153895) (lf 62128917192721) (lf 974947) (lf 138548666662936)) (node (lf 16040452263) (lf 778331) (lf 9408965512754617893054) (lf 16040452263)))) (node (node (node (lf 22541666230281) (lf 106114751783081) (lf 12839492374438240419868) (lf 3482023)) (node (lf 47832446984211) (lf 69823350956063) (lf 9076870067985174806694) (lf 3391803)) (node (lf 18143888220177) (lf 179227241021511) (lf 139104127590605) (lf 3506533)) (node (lf 10920940892388331929608) (lf 14295916691) (lf 7986667575) (lf 138550948364346))) (node (node (lf 112711552966797) (lf 3959840803) (lf 1008928926708973726) (lf 3293455)) (node (lf 84628054252200188107210760) (lf 140200686117039) (lf 132506789404873) (lf 3227975)) (node (lf 123705863938193) (lf 8560262142083443753096) (lf 13503584177088541573166) (lf 3375473)) (node (lf 1417261) (lf 118211661586583) (lf 2072701) (lf 1417261))) (node (node (lf 11879456909) (lf 1107989974220062870) (lf 1153045214162190496) (lf 3326235)) (node (lf 981886983952621714) (lf 35738356260921) (lf 15906726115) (lf 3211601)) (node (lf 1417379) (lf 14027432077) (lf 111225344864161882050265136) (lf 3441021)) (node (lf 4228243499) (lf 53332287234073) (lf 141304358985919) (lf 4228243499))) (node (node (lf 1253523) (lf 33539064438813) (lf 1603340847951945826) (lf 3522857)) (node (lf 86441664369572614550798358) (lf 55531042054213) (lf 68727060930605) (lf 3162463)) (node (lf 100616656707747) (lf 123709085556937) (lf 811059) (lf 1277980)) (node (lf 26941189365801) (lf 14698569883) (lf 141304358904033) (lf 26941189365801)))) (node (node (node (lf 9740205152083120300036) (lf 132504104607917) (lf 53332690001951) (lf 3383707)) (node (lf 118209782161559) (lf 69823216705583) (lf 57731273498665) (lf 3326271)) (node (lf 53330676293661) (lf 15436677319) (lf 8855504637150434525356) (lf 3457383)) (node (lf 1400875) (lf 981902380739747986) (lf 16577781975) (lf 1736788))) (node (node (lf 1302673) (lf 34638307581975) (lf 6510338129) (lf 3358995)) (node (lf 972865490711134344) (lf 140200551866551) (lf 132506789159081) (lf 3375433)) (node (lf 123708011454617) (lf 1794253) (lf 132507192090799) (lf 3482023)) (node (lf 11068532859376786292748) (lf 9076770979996205891734) (lf 140754468946156) (lf 11068532859376786292748))) (node (node (lf 14027071633) (lf 35737953443865) (lf 6778806307) (lf 3178785)) (node (lf 10478020867438799962124) (lf 11806208975238779568176) (lf 16040943787) (lf 3424597)) (node (lf 15369347241) (lf 1062963875027648652) (lf 141303419363565) (lf 3383707)) (node (lf 91277957943850287122169894) (lf 123709622509721) (lf 140204578824383) (lf 91277957943850287122169894))) (node (node (lf 1286297) (lf 68723839311917) (lf 1062977070778040516) (lf 3375405)) (node (lf 14966595743) (lf 55531042021381) (lf 68726792233005) (lf 3293535)) (node (lf 100617059360931) (lf 132505178579089) (lf 2023651) (lf 126455112319016)) (node (lf 35737416605737) (lf 6510305309) (lf 141304224686273) (lf 35737416605737))))) (node (node (node (node (lf 872488965) (lf 62125695672337) (lf 8389402709) (lf 3187075)) (node (lf 17044108140563) (lf 35738356244527) (lf 108203214755541699262988326) (lf 3359031)) (node (lf 14966579351) (lf 125908377247941) (lf 130307900350637) (lf 3490145)) (node (lf 1384489) (lf 1728595) (lf 137455464104146) (lf 109962706092076))) (node (node (lf 24740152582149) (lf 132504104607889) (lf 12913288357932669026334) (lf 3195149)) (node (lf 963857191877664914) (lf 106115691405495) (lf 62129454227497) (lf 3473729)) (node (lf 87046201075363972919820304) (lf 99135754527527676485877768) (lf 69826572574827) (lf 3457387)) (node (lf 10994736881380318601250) (lf 1761367) (lf 16980599003) (lf 131956697071716))) (node (node (lf 1140957193) (lf 93696104730989123407757334) (lf 141302345490593) (lf 3408153)) (node (lf 10404368998033204142098) (lf 7084410014100092207262) (lf 7449976939) (lf 3162443)) (node (lf 10699552943005631823907) (lf 5436448837) (lf 140203773452463) (lf 3252619)) (node (lf 1062946280693907596) (lf 48934106603593) (lf 69826438225983) (lf 1062946280693907596))) (node (node (lf 10109185075051814371347) (lf 104466155389082) (lf 15772459235) (lf 3309863)) (node (lf 2214846487) (lf 141300197744801) (lf 62129722712109) (lf 3408215)) (node (lf 30239321546787) (lf 62128917192777) (lf 9445818464107209818288) (lf 92369177608216)) (node (lf 12819226795) (lf 977398781112287384) (lf 9445881521099733975230) (lf 12819226795)))) (node (node (node (lf 22541666164741) (lf 62126769446929) (lf 5704884253) (lf 3285391)) (node (lf 47830836387863) (lf 35738356211743) (lf 8781695141208057757862) (lf 3506487)) (node (lf 35736342749213) (lf 1630279) (lf 139104396091597) (lf 3391845)) (node (lf 57727112241161) (lf 5839151123) (lf 8523800631) (lf 139650191573046))) (node (node (lf 42334217805837) (lf 3959873587) (lf 123710025162911) (lf 3211535)) (node (lf 10330573015638421454856) (lf 106115691372719) (lf 132506789404901) (lf 3227973)) (node (lf 123705863954585) (lf 8560262142083443769540) (lf 69826438324327) (lf 3285391)) (node (lf 129205167022243) (lf 103367511432038939215151126) (lf 17114816699) (lf 1966192))) (node (node (lf 5436088337) (lf 135252682399910) (lf 1153045214564909216) (lf 3522841)) (node (lf 120409073885339) (lf 9371810785588483047582) (lf 7181459499) (lf 3293515)) (node (lf 11476983971) (lf 5167947789) (lf 1974385) (lf 3375485)) (node (lf 4228259887) (lf 48934106505241) (lf 1720444884026638398) (lf 4228259887))) (node (node (lf 10403111059) (lf 35738222026797) (lf 15772442787) (lf 3424553)) (node (lf 6375596059) (lf 140750441808032) (lf 62129722662989) (lf 3539287)) (node (lf 56628540137507) (lf 12396644407632368042000) (lf 974931) (lf 92369446043676)) (node (lf 16040583343) (lf 6376087579) (lf 141304359002353) (lf 16040583343)))) (node (node (node (lf 40133852274697) (lf 132503030849705) (lf 1826911) (lf 3514795)) (node (lf 47832447049751) (lf 34638576148527) (lf 1908841) (lf 3440955)) (node (lf 35736342732825) (lf 179227241136199) (lf 139104127590573) (lf 3539301)) (node (lf 10920940896786378440712) (lf 14698602707) (lf 17114783975) (lf 1572928))) (node (node (lf 253969) (lf 3959840787) (lf 1144037465621479582) (lf 3326223)) (node (lf 10330573028833030774792) (lf 140200686117023) (lf 128108608430249) (lf 3260743)) (node (lf 123708011454621) (lf 876621) (lf 13503584177088541540398) (lf 3408241)) (node (lf 59926672416781) (lf 9076798002144061571270) (lf 208915598770236) (lf 59926672416781))) (node (node (lf 14026940557) (lf 35737953558569) (lf 1859683) (lf 3391773)) (node (lf 1286173) (lf 35738356228145) (lf 16846266603) (lf 3342673)) (node (lf 15369347235) (lf 15906480325) (lf 13577312605488510795824) (lf 3473789)) (node (lf 7449468971) (lf 123709622509781) (lf 141304358887647) (lf 7449468971))) (node (node (lf 1286291) (lf 68723570860077) (lf 1603338648727339076) (lf 3195179)) (node (lf 10805829787) (lf 46734143692805) (lf 62129722466349) (lf 3211615)) (node (lf 127004935774371) (lf 114912724066449) (lf 679987) (lf 139648446742556)) (node (lf 35737416622125) (lf 16846119067) (lf 141304358904001) (lf 35737416622125)))) (node (node (node (lf 110511187435657) (lf 132503030833297) (lf 69825498701855) (lf 3211529)) (node (lf 118208171532435) (lf 69823216705567) (lf 62129454243913) (lf 3350935)) (node (lf 35736342700049) (lf 15436792007) (lf 9298240007368015970476) (lf 3506535)) (node (lf 32438747504683) (lf 1744981) (lf 16577781943) (lf 1753174))) (node (node (lf 1433745) (lf 93694038668630720082395158) (lf 53332689952801) (lf 3424531)) (node (lf 1269787) (lf 140200551866543) (lf 1080992019110461608) (lf 3408201)) (node (lf 123708011454609) (lf 1925325) (lf 140203907735783) (lf 3539313)) (node (lf 90673421238059478307651596) (lf 9076798002144061472918) (lf 17181942010) (lf 90673421238059478307651596))) (node (node (lf 14027202705) (lf 1531963) (lf 7181492323) (lf 3359011)) (node (lf 10805813403) (lf 11806208975238779568160) (lf 9224444023324234498218) (lf 3473749)) (node (lf 1876137) (lf 1712209) (lf 132507192107217) (lf 3408255)) (node (lf 11879702695) (lf 123709622493385) (lf 140204578693311) (lf 11879702695))) (node (node (lf 1745049) (lf 68723839311901) (lf 1892455) (lf 3391789)) (node (lf 10671579287) (lf 11953868503918762827780) (lf 132507057873125) (lf 3318163)) (node (lf 127005875298467) (lf 132506252353737) (lf 2023635) (lf 131952670539816)) (node (lf 26941055115281) (lf 8389353557) (lf 141304224555201) (lf 26941055115281))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9bc142820505b9 0x1ed63c987890f5e 0x90a3dbc3050749 0xa3c3dcc3af0aee) (w 0x1220ec097083a 0x54c00247bb8296 0x4d409580428f7b 0x1efe34382428257)) (q (w 0xcec30587470d95 0x1d4c36d47c18002 0x1aae30d86aa8f87 0x1c4a3e2c3970781) (w 0x183430547c78e7a 0x1d34317460b8002 0x1836000803b0c12 0x58a3e4c7490d49))) (q (q (w 0x1a412947cb8006 0x1a1a3e6c005030a 0x1f4635087cf8eba 0x7f40b682db0482) (w 0x1c623e9c59304ae 0x121438687d58eba 0x164c22c816d08ea 0x1f661c284508faf)) (q (w 0x1a8c3a8c7530ea1 0x1f763a986a28fb7 0x1b823efc7db05bd 0x184431b46178c2e) (w 0x1b8635d86378076 0x10a3f0c7410af1 0x1d4c32347e38276 0x1f9e1c883b68fcb)))) (q (q (q (w 0x1ba23f4c75d0d41 0x1fae3b086e98e92 0x1d84345c7490d15 0x1fbe1c883ba8fdb) (w 0xb923f8c1590009 0x1bc05247f3822e 0x16a42c347f581fe 0x1c6c3a487608fef)) (q (w 0x1fee12e82e28ff3 0x1a423fec75d0eb5 0x1d2438d46918c36 0x1d6e3f4875a8e37) (w 0x17243f4c7fd0e69 0x1d4439b47ff8aa6 0x1c1e38487069003 0x29a401c7db05c9))) (q (q (w 0x20161278253020a 0x18bc403c74d0d91 0x1912404c03b0676 0x1732343c6870eba) (w 0x1d7439a480b8536 0x203e3e7866a901b 0x15a23e9c2850fa5 0x1d2438848118446)) (q (w 0x204e1f187a28e23 0x19da40ac3890af1 0x1f7438746778e9a 0x19fe3a9867e8fbb) (w 0x1d3432848178d46 0x20662cc83ba8ca3 0xe8a40dc0750fe1 0x1d4c387481d8712))))) (q (q (q (q (w 0x11e440fc7370e1f 0x85402148218ab6 0x1d5c39e8680842b 0x78407d80428d03) (w 0x1c4c39e86de9047 0xaae15580428dbf 0x16da412c73d0ead 0x9aa340c1c30d02)) (q (w 0x16da413c2510af6 0x16741de482989f2 0x1cbc35b482b8632 0x20b61ab85ba8d6f) (w 0x20be2cd82c504a1 0x11f232bc7530cad 0x203438c483188ca 0x17343fe874e8e33))) (q (q (w 0xdfc1f18454901b 0x20d62d383429067 0xaf412848378b4a 0x20ee20d85cc9073) (w 0x1b42154c2a90555 0x160c1dd42ab8c22 0x10b42cc85e68c23 0x10a41fc5f1107b)) (q (w 0xcea420c2bf0582 0xc641e048438d92 0x211e2d08250908b 0x11f2424c5290aa1) (w 0xa6c121484b860a 0x1d2436e484d8b1e 0x213e2b885cc8dbb 0x10da428c389075d)))) (q (q (q (w 0x20d2429c10307e6 0x170c2df85010a1e 0x7bc0f48268906b 0x156a42ac4d30a96) (w 0xcea42bc20f06da 0x10a42cc6070d8e 0x10a42dc05b03c6 0x864021485d8706)) (q (w 0xc041d2485f844e 0x85e10b804290c3 0xeda431c29105b9 0xd0a432c429072e) (w 0x16942d38867860e 0x10a434c583074a 0x1cbc34d486b80b6 0x1a6e01d82a50c66))) (q (q (w 0x1b4c092801906dd 0xec31686070cba 0x13c0c9819b03b2 0x181e3ae86e483b3) (w 0xc4363874b0c49 0x1b1e1b1836d0676 0x1b9609188030b6d 0x200e0b684a3032d)) (q (w 0x99c2d980ff01a5 0x5b40c9426784d2 0x1f6c16e486d893a 0x21c614285b710df) (w 0x21c2406c80d0b6d 0x902439c20509ea 0x124243ac59302da 0x11942ce83190962)))))) (q (q (q (q (q (w 0x21e604e825290ef 0x21ee2558367064d 0x19223f1c12f0fc5 0x2c416d887d8f92) (w 0x94c12780850506 0x22062c085ba90ff 0x352326c7090c99 0x53c0d9488381fe)) (q (w 0xa5c12041b383ca 0x183c366488582d6 0x9bc16e460f8676 0x5d60ba824e8d9b) (w 0x218641b858310c1 0x38a443c03301c5 0x2da444c0bf021a 0x22361e9888b8032))) (q (q (w 0x2072447c09d04a1 0x15cc1d1489185ea 0x13c423a489388ee 0x1bc441489588b2) (w 0xf4409180b09107 0xbd42528478912f 0x1b643ae87409133 0xe242c883a3102a)) (q (w 0x1164239474188b2 0x226e387866c902b 0x192a36dc7e50db5 0xb7a3f2c6710e7a) (w 0x1b2c19d489d822e 0x227e2d187b28d97 0x94a44ec2711139 0x1f2436048a18142)))) (q (q (q (w 0x1f263e4866e9147 0x19ba452c19b05c6 0x1f240cd466f8e92 0x94c0f58250914f) (w 0x15ec00180690f9a 0x22a60bd824e8f9b 0x18b243fc17b10fd 0x22ae01d86d30e96)) (q (w 0x1efa30ac6150ce1 0x187630e85950122 0x120a338c10301a9 0x22b618887bf88b2) (w 0x193a317c62f0075 0x1d24324461b8c36 0x193e27685b68c93 0x10a389c8250e25))) (q (q (w 0x121a412c21b0422 0x165412148af8622 0x20042ad48b18122 0xbd440a48b38b6e) (w 0x21c61398870902b 0x22d604680890c19 0x8bc16d87d11161 0x11ca45bc259050a)) (q (w 0xf1c17a83a30dbe 0x13842e048b98712 0x21b444d84749177 0xb92436c459093a) (w 0x95245ec0b510fa 0x1b4419d48bf82ca 0x16405d80228da3 0x16623685868047))))) (q (q (q (q (w 0x2ca05dc7470c41 0x24405946218112 0x1abe3a386ae9183 0x161a461c4dd0361) (w 0x12e423e48c58b42 0x2326232848a918f 0x232e27c84f50f4d 0x17a2466c3890761)) (q (w 0x10a2f4c5eb0af6 0x8522f5c2c3058a 0xabc02142158442 0x148c2e542af8562) (w 0x234618c83b6919f 0x10b41ed86110bcd 0x140c2b346118b32 0x14fc2b448d38a76))) (q (q (w 0x144c2b348d5896a 0x18ce397863291af 0x23662ce8319077d 0xee61dc857f077d) (w 0xefe316874b0cb9 0x125246dc5230929 0xea46ec4650b3a 0xbd423943bf877e)) (q (w 0x108c210880891bf 0x16c40d6826891c3 0x239604e83b891c7 0x19ea473c42d0bd9) (w 0xaae0d2833b0556 0x14cc364874d0e55 0x10416446c98676 0x16c413442c98596)))) (q (q (q (w 0x6ae0d582688597 0x84e10f82130085 0x208a395c75d0fc1 0x1d74349405b80b6) (w 0x1a6635686988d27 0x156c293820d1011 0xbd419245518aa2 0x630480008fc3)) (q (w 0x182619d88070ded 0x18cc01d4807884a 0xe2404883ae8c67 0x167418c848a9047) (w 0x23ae22c848491d3 0x7a446148ed8a52 0x2136117884c9187 0x208a477c39307f1))) (q (q (w 0x12743eb48238792 0x1f4e13787d28faf 0x1072439c27d10e5 0x15742a5441d8b2a) (w 0x2a478c5d909a6 0x186400546138c26 0x1866318803a8017 0xea316c62d0075)) (q (w 0x18ec028403b8c6a 0x14631c80508c63 0x19a31ac64100cd 0x18f403346398c7e) (w 0x19e32180668c77 0x3d231ec65901e9 0x19840a340f58cb6 0x51e32f81468c7f))))))) (q (q (q (q (q (q (w 0xcea0eec68503b9 0x1c2c231433b8d9e 0x190639384d088c7 0x1342321c72909a1) (w 0x1d0c2bc44d18e4a 0x15e63a285788cb3 0x18f231dc75d0c75 0x1d740a3463d8eba)) (q (w 0x13463ae84d0828f 0x1c7232dc73d0d85 0x1cf439d465f8e7a 0x18c639e86308cc3) (w 0x19020eec73d03b9 0x1c2436246418e7a 0x1b0e38486ec8d0b 0x1a5231ac7090c69))) (q (q (w 0x1d4c30946958ea6 0x18fe3a9863e8c27 0x18e2360c7490d81 0x1d2432c46398e92) (w 0x1a0e35686828cb3 0x2a33ac6ad0ce9 0x1ab4033400b8d5a 0x3d635680f480cf)) (q (w 0x18b2356c74b0de9 0x1d34313462d8e96 0x1b163a686f08c4f 0x210a000c74d0001) (w 0x1d1c35a46cf8e9a 0x19963a386648d6b 0x1cb2376c7470e45 0x1bfc35c46f18e5e)))) (q (q (q (w 0x1bd637f86fc8d73 0xcea01dc6ff0075 0x1a7c311433b8dfe 0x18ae34f862a8c47) (w 0x19a232ac69f0ca9 0x1a7c33d46698d3e 0x1a7634f869c8cf7 0x23ba34fc1ef11e1)) (q (w 0x165441146fd8b4e 0x1c2611787d28dff 0xd0a074c0e903b1 0x34400241d98a06) (w 0x123c2be84928e17 0x124e22d872a891f 0x15f615e85af04d1 0x1c2e2d9870b04d5))) (q (q (w 0xc7238ec4670b0d 0x1c8e1dc83bb0b3a 0x2022392c5b307f1 0x1152393c1fb09ca) (w 0x982394c3850bea 0x902396c22f033e 0xf4115472f8b1e 0x9042b6863e8457)) (q (w 0x8bc45a81670342 0x543c387910e5a 0x2c405b800f0032 0x1a943e786930c92) (w 0x18fe16f86a10d46 0x1cee172887d016d 0x1e143c881fd0032 0x45c31fc63f050a))))) (q (q (q (q (w 0x9c413d87848e7b 0x1dc413787728e87 0x9643b347438e86 0x163c2e6474584ae) (w 0x1d1e20b842d0f66 0x17c4042884d0f65 0xc643a3844f0772 0x1ec43cf87a30f5a)) (q (w 0xf4c14287090f36 0x1ff43e783d10792 0x7f408b82e50d42 0x1d26102855a8e13) (w 0x1ce2370c6e1062d 0x156a3a5c55b0cde 0x1b0c1d8474d8402 0x1a1c42647538d1e))) (q (q (w 0x13c43eb46878166 0x22d23b3c5290ebb 0x67c306477182ce 0x1e1620487a28ee7) (w 0x22dc3cf878787b6 0x1e4c3ba81170e7a 0x96c1e1874303fa 0x66c33a87648e7b)) (q (w 0x6422884ab0e8e 0x96c1f3879b07d2 0x1dc60b587708f23 0xb417b80130c25) (w 0x169c28d83428027 0xbde2df85c30b4a 0x1f4e00c83d510f5 0x1e7c3d6882b0f35)))) (q (q (q (w 0x21d4446806d00d2 0x1a943e786491162 0x55444e80050d42 0x1dd41178285022e) (w 0x1d143ce876b0f26 0x1e7c3c3879a9047 0x1f3c32488b1111a 0x45c44e86a10d4a)) (q (w 0x1e4c3ba822f050a 0x1d14411879d0ed6 0x21343b882408f0f 0xa6c2c7822f04b6) (w 0x21d440781929047 0x23be3fe85ca9087 0x1a8a366c1fd0d99 0x9bc16e82630d2a))) (q (q (w 0x940e148f183fa 0x2fc35180e30cfe 0x7f413788f105ba 0x18c41b6842491e7) (w 0x1bdc2998015023e 0x194c32886f10c66 0x68c07180c7004a 0x23c413080bf07de)) (q (w 0x1bc606b81fd04de 0x122c47ac585076d 0x23437848f78632 0x21342e585cd0112) (w 0x8bc43a88b10b1e 0x1bc6142826f0e5a 0x35247cc1231119 0x227a06ac0e300ee)))))) (q (q (q (q (q (w 0x1f3c35385bf0de2 0x1b3435087fd0d26 0x12a43f048fb850a 0x23f618780190fc3) (w 0x1247fc4f11131 0x240e0aa890180ee 0x68413047878f0e 0x3c00a88b5120b)) (q (w 0x1cb41178897016e 0x48c349826f050a 0x17c43d1872d87a2 0x1a9c47d86f10f66) (w 0x1a843fe86930f9e 0xa1436686a50c92 0x1e8c3a383b88de3 0x2c43968319010a))) (q (q (w 0x1dd408b87090c7e 0x1e7c3d686f10e7a 0x1ff432488b110ea 0x1b3435086a50f9e) (w 0x1d143c3878904de 0x8bc3b5879d0f62 0x172a1dcc793050a 0x5ac29682410fda)) (q (w 0x149c3e0463f8b1e 0x54106819a8de3 0x129c23c82fd1046 0xa40e1470984b6) (w 0x22431d472d83fe 0x11840a3463b871a 0x10f42a841478342 0x1d842e683fb083e)))) (q (q (q (w 0x1c2423c868b05f6 0x8bc12d863f0b1e 0x1cd4386866b094e 0x2c400a88b488c3) (w 0x1dd22a8c25b016e 0x1024384c7891206 0x1cf63cb85ff0f46 0x240c3a2c4090ee9)) (q (w 0x122c18c879a8e8f 0x1e1e2ce84970956 0x59c007843f0aa1 0x1e1c0c9819b0ab6) (w 0x14a43cf87ad08ca 0x17342e5841b0a46 0x19ac322858f04b6 0x12ac0cd443f8e6a))) (q (q (w 0x21dc3cd88978032 0x9043cf87ad02ca 0x1d9434888b110ea 0x163c23087a9087e) (w 0x8bc12d863f07a2 0x1b4221fc2010cd6 0x23431b8461880a 0x1f0245ac25b109a)) (q (w 0x192c318802b004e 0x54090836d016e 0x2241e888b50402 0x1064293825b109a) (w 0x9042e685cb02ce 0x163c21f87cf0ffa 0x9e117825b0c7e 0xae00a8121016d))))) (q (q (q (q (w 0x106620c841f1011 0x1b8443b887b0f35 0x1eb40468165001e 0x213412088230f3e) (w 0x1d9434888b110ea 0x18fc2c784190b9a 0x1af4015822f04b6 0xeea21fc25b0c8a)) (q (w 0x59420b887707d2 0x17343cf87ad010a 0x22c443a884d0482 0x15ec21f87cf0ffa) (w 0x13dc2e087a90b06 0x9c27084f109ce 0x1ebc12d822f0e7a 0x17cc3d9858f0bfa))) (q (q (w 0x1e5c2ff87a307a2 0x1e2221fc79d0ed6 0x13842e1463185ee 0x22c2013c631004e) (w 0xf6c3b0879f0d16 0x115420b87910b9a 0x169c1a1835308a2 0x8bc2df85c30b4a)) (q (w 0x9c3d1858f04b6 0x1dac17b87890402 0x11943c340278f3a 0x169c2df46bd8f52) (w 0x1e4641a87ae8e7b 0x227c2df4027804e 0x9e21f80271047 0xa6c3d985f305d5)))) (q (q (q (w 0xee43cb80270506 0x116424340278f26 0xee62c9816d093a 0x10fe30c86b50629) (w 0x49c21386ad0cb9 0x1bfc1f6801501d6 0x193436180b30162 0x2441e4825b0d1e)) (q (w 0x9e01387b081d7 0x19762c585290b95 0x1b3a356c58d1075 0xd7c228483b8a4e) (w 0xb743ad865c90f7 0x118247dc28b116b 0xd9c410446187f6 0xeb2410c20109e2))) (q (q (w 0xc92483c5c90fd6 0x5240c1418b8316 0x119443b848b03da 0x97447c49098632) (w 0x20a47cc6a50c92 0x1c42c3490b8006 0x207e40f855280e3 0x1912486c70f08e9)) (q (w 0x23e4171490f8c0e 0x244612e820b0246 0x414489c069014d 0x1ab248ac24f04a6) (w 0x16342e649178516 0x246e38b84769233 0x247614982950c31 0x122e18785230915)))))))) (q (q (q (q (q (q (q (w 0x21e06180870c69 0x18d60b2808504a9 0x227248fc0c30001 0x17c43d149218516) (w 0x48c492c7b31247 0x97436682e50516 0x23c31b492784de 0x1cb401780b10da2)) (q (w 0x38c1e48775022e 0x9741cb83f50f3e 0x161a494c3eb004a 0x68c494847b88f6) (w 0x70c0dd8343033e 0x13842dc85150a0a 0x1924351867f04de 0x16e610589270d4a))) (q (q (w 0x169c23e83030685 0x16e42e085810b4a 0x1a9433788970f36 0x24a612e820b124e) (w 0x1ecc495c8fb0f59 0x1702496c59b0b3e 0x1eb447d889f0b72 0x225c3cd89290962)) (q (w 0x24b449386a50cde 0x16e612e820b04de 0x170247dc19d037d 0x1e8a494c5a50a0a) (w 0x16e43c4492f889a 0x1dac3c9879d02c2 0x1fa63f485528b73 0xa2c498c5290cba)))) (q (q (q (w 0x23c17d88089267 0x2dc05883a3002a 0xe1c1cb879f0792 0x115c23a438787d6) (w 0x149c29683870b0e 0x10243d185f10f66 0x142428d85530686 0x1f0c25385c109c2)) (q (w 0x1a9432486a30e1e 0x45c17286a70cc2 0xe1e105825d04e2 0x172c49ac58d0f3d) (w 0x123424885230632 0x24e60b28192926f 0x11343cf84171231 0xeda48cc32d0632))) (q (q (w 0x163420b879f07b6 0x125429185cb0b9e 0x24ac49c89371232 0x180c1a1828b06ea) (w 0x168c2d285a7113e 0x1e6c1c385810b06 0x1ff4324866f111a 0x24b417286a10d4a)) (q (w 0x240c3ba8271022e 0x97416987930f3a 0x129c105854f0ed6 0xc21c3c5b90f52) (w 0x189c000803b010e 0xbf40b986630cce 0x67c2ba857308b2 0x156c1a580490342))))) (q (q (q (q (w 0x6ec23a84790326 0x1c3c33786610386 0x1a9435386a90cfe 0x9bc49384f10d46) (w 0x1ea425383870f12 0x1e4c3ce820b0b72 0x21e3b5825d0f1a 0x12741c3c46d0f59)) (q (w 0x161c22b84751202 0xd0c20483970eea 0x142c280850f0f52 0x17042fd87a309c2) (w 0x24660ac89008b73 0x24dc24888fd0f35 0x66c00c879a91fb 0x5fc47e8497096a))) (q (q (w 0x14c400a841891fb 0x172c2e6819b0a5e 0x23f43d6858b093a 0xd1448c87a91202) (w 0x16042d285a70686 0x168420487750b72 0x19bc36089170f3e 0x1a8c35287fd0e1e)) (q (w 0x1e240fe89270d42 0x1ecc1e8828b0e8e 0x1ebc2fd85ef0f46 0x1dac3ce825d010e) (w 0x1e8a043c78d0f26 0x1d7a2dcc5ff0e8e 0x1eb432e8459121a 0xa0c34f83b5092a)))) (q (q (q (w 0x1ea41278253094e 0x5640a488050b0e 0x13844808077029a 0x1b423d8162876b) (w 0x1b61da80830006 0x106c25085290ffd 0x16842cf879f0f5a 0x1704270806d0b12)) (q (w 0x221a036c7890402 0x93c12982af1106 0x11f21dac9010292 0x1d1223dc3030962) (w 0x16942d38343076a 0x1ebc2dc806d0af6 0x17fc2fe87b30f46 0x1e7404387970be6))) (q (q (w 0x247c3ba406d8f1a 0x5cc47988f10cc6 0x6840cf80090aea 0x6ec23c84750326) (w 0x19fc387866f0386 0x24cc36686a30d4a 0x80412e828b04de 0xed44854087894e)) (q (w 0x1ea4043879702c6 0xbdc27085150f12 0x227c2bd878d0b86 0x16fc2d285a70686) (w 0x21e3b5879300da 0x1e420b1c303118d 0x1732036c06d010e 0x138c2a94087853e)))))) (q (q (q (q (q (w 0x116c23a43b58a4e 0x1252271c4e30b73 0x1d1e3cd869f8632 0x5ca013c02700d9) (w 0x23e4172406d8cca 0x1ffe105825d0246 0x1ec2441c2b110bd 0xa2c32e4027804e)) (q (w 0x231e0b288da910f 0x1b3a013c0270f01 0x236e271847905f6 0xa74478c52d0b95) (w 0x154c1b1883a853b 0xefc09343638ab6 0x21e0798086824f 0x3ce08880f30161))) (q (q (w 0xb7a41dc5170b81 0x2422479c1110512 0x109247cc59d0962 0x1bcc20a48fd87da) (w 0xd341d146f38c1e 0x1b32484c6cf069b 0xd34379490b8516 0x47416f490d87da)) (q (w 0xdb4317491f84e2 0x2da1b1c55b06c6 0x22fa493c015023e 0xa8431748bf8506) (w 0xc40de492b8546 0x24b628a8342837b 0x24ce00a8115016d 0x66a49bc37908a1)))) (q (q (q (w 0x48c16f41ff83fe 0x24f629188e89277 0xdba49fc4170b99 0x13bc36748ab9156) (w 0x90a46dc4e311b6 0x18d40cc49418532 0x540b981989287 0x2516007819a82e7)) (q (w 0x90a4a3c11f0c31 0x64a3b8c2410ee2 0x2514305494982ce 0x220c175494b9292) (w 0x1674422488385de 0x25361ed844e908b 0x98a4a7c45d08e9 0x47c172495181da))) (q (q (w 0xbf444949538412 0x12324aac70f0f86 0x255e2cf846d02fe 0xa4c16e4959896a) (w 0x10b44a6495b83f2 0x1b2c22e860a929b 0x8bc046894088bb 0x221611788849283)) (q (w 0x2ca4aec45b08e5 0x7440c940e781ce 0x7f437241db83b6 0x25863f6865c92bf) (w 0x22c24b1c71108f1 0xa6c11786ad0fda 0x1fce10587f292cb 0x20aa40ec3c91039))))) (q (q (q (q (w 0x1a3a4b3c0a10732 0x80445949698d86 0x45c446496b89ea 0x1954368496d84ba) (w 0x98413184cb018e 0x2ca32ac26300ca 0x11d236dc3a30db6 0x64401496f89f2)) (q (w 0x25c612d89649007 0x1ff41d6848b0b91 0x1722245c58d0c0e 0x16da4b9c58d0836) (w 0x13e43e3c7c70eae 0x874176497592de 0x16dc400855292ef 0x15602a80d492f3))) (q (q (w 0x235a4bdc25b1005 0x246bc21f06fa 0x16e2000c2310466 0x3c05b45b989d2) (w 0x25fe18583a492fb 0x2924c0c65f0d19 0x7b42a4498381f2 0x85e1128216930b)) (q (w 0x1bfa112c14f0361 0x9aa4b4c8b112d2 0x79411240cd819a 0x261e3ed85b6844b) (w 0x1c8a453c8a705c9 0x6624c4c085082e 0x141449647c98f92 0x55e0ab80048a0b)))) (q (q (q (w 0x262e12e820b112d 0x25ca32dc65b0e09 0x1f4417147058fd2 0xebc48780b08fa3) (w 0xb8c2e38442931b 0x198435287030ab2 0x12ac05b864b0c92 0x48c105801906ce)) (q (w 0x19d444b498f84ba 0x7f443649918e2e 0x88611082ee9327 0x120c38d876112e5) (w 0x1fee09187fa8e37 0x120a4cac4f10aa5 0xc3c1d949978622 0x158c0f1854c9333))) (q (q (w 0x15dc1d741e38ad6 0x153604883cd1162 0xeb24cdc3910749 0x1894018499d8712) (w 0xc2423e46258c5a 0x1a2c3b086ac933f 0x233e3fe88ce9343 0xedc08380690149)) (q (w 0x5fc12a40a5877a 0x9f416e43bd8b3e 0x16dc14887de9347 0x163429488ac8fbf) (w 0x23b624c88ec915b 0x12642c585290f7d 0xd9c24f88488f7f 0x14b429388089093))))))) (q (q (q (q (q (q (w 0x1c9e39385b6934b 0x19b24d3c4e50b6d 0x203c12349a98ea2 0x1fa42e5480f8332) (w 0x172c3f682468fd3 0x26b62bb83b09357 0x197c1228575090d 0x164c37786eb0d22)) (q (w 0x9144c08486935f 0x26bc1d885770ae6 0x164c04883cf0622 0x5ac0b3860c890f) (w 0x156c330864a8c1b 0x836090820d016a 0xb9249dc75b1275 0x13ac2db49818246))) (q (q (w 0x5b42ba8484935f 0x4242f249b190ea 0x26ce29f85970bc6 0x26d621685f50bc5) (w 0x217646a89b310b9 0x1232094c1290085 0x4a24dbc53908d6 0x12bc41841298266)) (q (w 0x151c15a85e49373 0x116c22e49bb8b2e 0xe8c2b9847288bb 0x26f613a826288e7) (w 0x26fe00c83d5016d 0x140628785010685 0x25fa287c25910c5 0x241a4bfc39107ae)))) (q (q (q (w 0xf2c20d871b0ae6 0x224a1e5c3110b1a 0x94a38dc7c30e1e 0x16b42f3489382fe) (w 0xcb424a49078856 0x3fc053432d891a 0x48c12e89be9383 0x8bc14d82489387)) (q (w 0x27163a888288493 0x11d2476c58b11d9 0x17324e3c4590932 0x163c495862f083e) (w 0x272e27689c69393 0x6c24e6c2a705d1 0x1ec00241e783ce 0x13b43e389ca939f))) (q (q (w 0x274613e88289397 0x25e24e9c5a904d5 0xd5c2b549d589da 0xa4c29885ca93af) (w 0x14a438245318b16 0x1bc4e047058932 0x270627a85b680df 0xf0238cc7190aa5)) (q (w 0xbe43e049d98212 0x116445749db85e6 0x2841e048af8936 0x68c26849dd8732) (w 0x277e4e2875e89a3 0x278624f85290795 0x2ba4f1c0690009 0x168403740af810a))))) (q (q (q (q (w 0xa9e153824e93cb 0x9b24f3c2f50745 0xc1a0870b03ce 0x2bc12941e781a2) (w 0x116424d8474815f 0x1e741c8879e8e17 0x1fce12e87f293d3 0x27ae31b8701084d)) (q (w 0x121e0b684a3090d 0x64a4f6c87d0161 0x185c1d149ef8cea 0xbd423b89f18e2a) (w 0xf1c1c484590936 0x22c4348857893e7 0x26e628589b893eb 0x22824eec5a113b9))) (q (q (w 0x14340b148a18b42 0x11ee232847a82c7 0x9224dac5991369 0x126c40a42498b1e) (w 0x79e2d981e6902b 0x18ea243c25b090d 0x8d40a3463b8466 0x249e12e8926828f)) (q (w 0x22b24a9c25d12a5 0x144c0ec48ad8932 0x27de0c3802683b3 0x15324d8c5931361) (w 0x16543dc454d8b2a 0x208625588208f73 0x252a3b8c25b0ee1 0xdb4106494b84b6)))) (q (q (q (w 0xdb61078726841b 0xfe114803f0459 0x832114c3d5131d 0x33c392420d802a) (w 0x140c29c84de845b 0x1b8c1d141ad835a 0x1c9e254819a8e4b 0x1e4a4c7c84f10e9)) (q (w 0x226c44c49f98b5e 0x172c293890c93f7 0x4961df812493fb 0xefe28684ff0685) (w 0xb2a34fc5230d3d 0x33c13542cb89b2 0x55400249ff8b66 0x48400a80b49403))) (q (q (w 0x1a0627c86808243 0xf02501c0cf01c5 0xd4c2b24a05863a 0xd40e345658ad2) (w 0x208617a8820838f 0x1cba40fc529103d 0x82c29a472f8536 0x14d601d87310326)) (q (w 0x1ecc3d185f50f5d 0x28262768478940f 0x1dec3bf84990ef9 0x127425387aa8ef7) (w 0x1e9425087a68efb 0xd0a3bdc77b0efa 0xc7a283c5070a32 0x1ec2195c32b091a)))))) (q (q (q (q (q (w 0x14663d487af09da 0x24723bec0910849 0x5fc12747a580da 0x125418c839c8f4f) (w 0x1eae2d884d30b0e 0x8fe1238571047d 0x91e25382fd1411 0x20a22b8c81f138d)) (q (w 0x1f6e13e89a30fb6 0x218a40fc6950d11 0x80c4044863930e 0x1cbe117872e923b) (w 0x1142505c16d047d 0x23d424a4a0d821a 0x223e2d0888e91eb 0x12507c27d12e9))) (q (q (w 0x9321cac159072a 0x1fca4f2c24f13ca 0x18341224a1184fe 0x285610582dc9427) (w 0xeb21b2c3650ab5 0x13d44bc4a178622 0x14442e04a19840a 0x1ec43c487af0b52)) (q (w 0x28761a484429437 0x1e7c3cd88770f51 0xf4c3cd4a1f8f5a 0x288e25384749443) (w 0x8b22b6c56d09e2 0xf643db422d872e 0x11ac2d881ac944b 0x289e2368004835b)))) (q (q (q (w 0x161c2d885b30685 0x2892183c465060e 0x14fc2464a258722 0x1b603686289453) (w 0x161a314c2051301 0x12d42b14a2b8b5e 0x5fc4024a2d8a7e 0x234e4698342900b)) (q (w 0x161a517c53f1369 0x219c4cd4a318722 0xe642c34a3387ae 0x28de15e8254946b) (w 0x1eb251cc5ef0b7d 0x1251dc79f0b22 0x18540cc407980f2 0xb7445f8190947b))) (q (q (w 0x10d621a85ec917f 0x124200fc01f0085 0x7643c44a3f82fe 0x1e9e3d3800483b3) (w 0x29062d684330bd9 0x1252417c09b105d 0x24d43d94a4388da 0xe0018804926b)) (q (w 0x1952402c46d147d 0x14042e0465592a2 0x28fe2c1839712a3 0x1d6e48f875b122d) (w 0x12389c71308f1 0xc244dc491f80ea 0x224e2cf88929373 0x16fc2e085110c05))))) (q (q (q (q (w 0x1ae635c86668a23 0x2916087811b0c31 0x95413481e50309 0x9540a78268830b) (w 0x142c3014185830a 0x1dd20f2c5c10b7e 0x1fc3ce4a4780fa 0x14c429784189493)) (q (w 0x54c48f4a4b8b96 0x293e32c8696949b 0x1dd2528c41b075d 0x1f43a24a5384fe) (w 0x12744b74a558f3a 0x1fc52a4a5788b2 0x28741fe880894ab 0x295652a87a294b3))) (q (q (w 0x247a52dc3f50739 0x137a04ec09d1126 0xf143ce44df88ce 0x94c04c87bc878b) (w 0x1e3252ec59f02f6 0x1ff44c74a5f8522 0x7240c1498f8f9e 0x59424741838d92)) (q (w 0x13c0924a618a46 0x4960fe89a2809f 0x1e324d1c40d1349 0x1e04531c79704ae) (w 0x299e0aa891e94cb 0x9ec16e4a698f12 0x148c47a4a6b83fa 0x59442785cb082e)))) (q (q (q (w 0x29b62ce823f0486 0x213c2e788c70481 0x29b2463c4170b0a 0xc6446c8a6d810a) (w 0x180a537c7fd0f9e 0x5843c44a718a02 0x23ae0b688ea94e7 0x19744b087f91361)) (q (w 0x34a4b0c5290942 0x26942e54a758202 0x1836119860c94ef 0x29b6415831914d9) (w 0x1ff412189890b99 0xd5c28e49898f9e 0x9a453a826c94f3 0x95c148896094eb))) (q (q (w 0x47413d82de92c3 0x13c41b3874894f7 0x56c3c44749894a 0xc2e185899a94fb) (w 0x1f7a53fc0fd086d 0x146c2e04a8189f2 0x2a1620f89a49507 0x31a0eec52d03b9)) (q (w 0x2472063c38b071a 0x2a142e6491d935e 0x16a42df4a858b96 0x188e31186d6950f) (w 0x1daa544c5150b81 0x12d44744a5594aa 0x2a3648187889517 0x48c12e82e303fa))))))))) (q (q (q (q (q (q (q (q (w 0x7f43934a8f94aa 0x148c54587ac9523 0x1e7c2c085cb1496 0x75c20c4a4b8836) (w 0x9bc13285cb0346 0x8b41fc8793017e 0x170428885010f12 0x106c3cf8a3f1496)) (q (w 0xac3cd85cd082e 0x1ff432489c3080a 0x2a3c35086a50d26 0x1e0452a825d07a2) (w 0x9960af87a88057 0x25462d4822d12a1 0x28fe0e18047016d 0xac525c0770f79))) (q (q (w 0x2a141378a3e8057 0x2a1c2e1879309c2 0x19fc32483fb080a 0x1a8435186a50ffa) (w 0x81409183d105c6 0x2a163de8780947f 0x28fc12e8a8b80ee 0x180c3d782f70f12)) (q (w 0x1e02015ca550056 0x5843d44a3f82b6 0x2a3e1058a3e94ab 0x1ef2015c02b0e89) (w 0x1c312474580d6 0x17040678a709527 0x1dd42d489d30b7e 0xa2c14184090f26)))) (q (q (q (w 0x1d144e9402b8056 0x60008770819f 0xb8a015c02b0f45 0x243c059474593da) (w 0x24f6c8cd121f 0x19ac33687cf12aa 0x109437a86668003 0x1bd620387b08ccf)) (q (w 0x102c3d8402b8056 0x94405087bc94e3 0x2a5e51f8788952b 0x2a661cc80a10775) (w 0x26aa3f5c7eb109d 0xaa0e8c1cd03a2 0x1dd2015c5c505a6 0x9743b549ab9202))) (q (q (w 0x2a7611787929537 0x18ba54fc02b0f45 0x29a43b54aa1823e 0x22a62cf88a89547) (w 0x2a9622c849d08e9 0x167c128807d04cd 0x6ec52b819d0f5a 0x1d643aa86830e22)) (q (w 0x1fc43d4882909f2 0xb5416b828b0f26 0x1dba133c28300ea 0x1f4208800502a6) (w 0x1dac551826700ea 0x13c42b8415394be 0x9a403587ba84cf 0x1db42d482d593a6))))) (q (q (q (q (w 0x52c13442d78ed2 0x1ec43b4c91f0b52 0xa2c14182d70f26 0xf1c50b415382a6) (w 0x103436742d78712 0x1dbe13e89c08edb 0x285e3b58411148d 0x22ba52fc4a30f01)) (q (w 0xf743cf83110316 0x24fc472418b8786 0x1a140c589f30f3e 0x1c3438a87d50ffa) (w 0x1ea422c82f508ee 0x11fc190831d153e 0x54c40d878114be 0x29343b5418b8ed6))) (q (q (w 0x112a0c5c18b115f 0x43441948e58bf6 0x17343b286ab05c2 0x17ec1bf88e5082e) (w 0x1ea424e82670f5e 0x1f43ba827b07c6 0x299c3c4878103fa 0x1ec4526879b1036)) (q (w 0x54c54f8a170316 0x1f1c504418b8ed6 0x1c4a3e3c2f509da 0x1252389c9d109f2) (w 0x22440bf86d9119e 0x115c1e3859f123e 0xe241e389f108ee 0xbd4190879f0636)))) (q (q (q (w 0x1e043d4809d0952 0x1eb223bc81b0f5a 0x11de23b883394ba 0x1eb2467c4110ee9) (w 0xfd4136409d813a 0x23962d487f714ea 0xb4305823704c5 0xb840e18a4501b2)) (q (w 0x9ec35586990d06 0x3643b285cc81b3 0x1ebc278844d082e 0x7bc24a89590656) (w 0x23943c982cd0392 0x11b404d80b90296 0x1e9c0a1889302fe 0x1f403a891f0eea))) (q (q (w 0xf8c2cf85c505a6 0x1e240fe8a670f12 0x1ea43cd87b114ce 0x11dc54f87ad0f02) (w 0x1dac0c58a17013a 0x20cc3b5881b02a6 0x11f204dc76b0316 0x17ec25d850b1102)) (q (w 0xcfc1bc81e281b3 0x17ec28580d90612 0x126c24f87a90f5e 0x3663d68321092e) (w 0x29920a9c2051329 0x205204dc09b05a6 0x274427c87550e22 0x26e457809a8317)))))) (q (q (q (q (q (w 0x1e220f1c59d11ed 0x12943e342cd84fa 0x9740af878085c3 0x9440ba89e28613) (w 0x1dd2195c7810506 0x12ee3c084111496 0x142e04d87b104ba 0x2a123e3c5a11529)) (q (w 0x1a43de4881819a 0x2c48d489384a6 0x20d2005c02d0022 0x23de3d780118bf6) (w 0x1ea427884990ae1 0x56c3c4815f040a 0x224a48dc25d0f02 0x1eb42cf889382f6))) (q (q (w 0x9643c687af1236 0x26e04d825d0f02 0x26a48dc82d0619 0x26e54f850b0022) (w 0x2862285c20b1169 0x128413348b584fa 0x24fe22c8a0e84cf 0x27c608f80171179)) (q (w 0x22ae00a80191155 0x14bc20683ff100d 0x282c2e58091011a 0x1a843e787fd131e) (w 0x263c3be8a0a900f 0x128c189477d8f9e 0x282c4d884890122 0x1d943b186910cbe)))) (q (q (q (w 0x202426384c90b96 0x1df43a785b7081a 0x18dc35d870107fe 0x256c16f89530222) (w 0x26c54f843b100e 0x2b2244c16d0522 0x1a94324866f1286 0x132608f8953002a)) (q (w 0x22aa35dc0190331 0x1e940cc43498692 0x129c4a788b30692 0x19d414a82930522) (w 0x1aac4a987550e22 0x13b410585b70eb2 0x1df64fd898a8ec7 0x182c04482330485))) (q (q (w 0x1f3c3878247129e 0x22625386a10d46 0x1b54044817306dd 0x1b4436786cb0cd2) (w 0x26c54f843b0efa 0x14b41ff840d0a4e 0x253c352866f0fd2 0x19842ad86a30e1e)) (q (w 0x22610584a70d4e 0x44408f83ff1345 0x5c20b9c7e905c6 0xaaa123c261028a) (w 0xfbc44c84ef09e2 0x98413185cd02ce 0x19841da872f110a 0x1f3c34987fd0e1e))))) (q (q (q (q (w 0xb7435086a30d4e 0xaae117820b0136 0x19b2334c5750ee1 0xf4c17a898b0e36) (w 0x108420a471b894e 0xe241e483ad069a 0x251a20ac6ef0dc6 0x23843dc47718222)) (q (w 0x13ac0b587cf0c0e 0x203c4f886a109fa 0x640fe812510c6 0x23841d747b98122) (w 0x1fb63f6884c875f 0x22c411f823102e1 0x199630c87cf0cca 0x27440e882030e9e))) (q (q (w 0x74604882910fb6 0x201e4b6887d1241 0x203e136806b14e9 0xd2c00d862306dd) (w 0x70c0cd855b005a 0x19fc33786610e5a 0x1b3435186a50d4e 0x7f414584a709e2)) (q (w 0x19743fc88ac8037 0xf1e1e388908697 0x187636c85750c39 0x11ca311c1111541) (w 0x11ce1e982f5094a 0x13e40e881110fbd 0x1b3608b874483a3 0x1d7e3af87c31039)))) (q (q (q (w 0x21e23efc7ed110d 0x82c2b847ed8b42 0x1dec3d4878109da 0x15c63d887af08fe) (w 0x14a425088b514e5 0x1ec42b887af0f02 0xa54208804e8ae3 0x1d6435582dd05ca)) (q (w 0x27542db88b30a5a 0x1c22027c4a70416 0x13c3bdc27d04fe 0x2a7c21d87a90a32) (w 0x2643f8404f8136 0xa443c6859f04a2 0x1dbc38440998506 0xb7435187510822))) (q (q (w 0x1eb404c877b0136 0x15c4105804f0ed6 0x9f4384404f8f02 0x5ca04cc4110ec6) (w 0x146425380990112 0x26c54f843b0f52 0xd240cd40898416 0x5ce3ac867512d6)) (q (w 0xe2c3cf83c90915 0x148c2e389a50f0e 0x12ac24b836f0aae 0x171e06687f08917) (w 0x122c1a283430b62 0x254c31b86d702e6 0x1d643ab86ab0cc2 0x13d42cf89ff0e9e))))))) (q (q (q (q (q (q (w 0x1c243c6827d0ede 0xa4414982950f26 0x1dd410582830516 0x5ce3d684650822) (w 0x29ca245c1250e11 0x122c35187510ede 0x26c54f843b02e6 0x18d405a448b8822)) (q (w 0x15c424580888c6b 0x1ec43d78781009e 0x2261028a7c809f 0x1dba245ca470ed5) (w 0x9f42b8c20510de 0x9f44e582648daf 0x104445487ad0e12 0x13c14882830f1a))) (q (q (w 0x1b5c53e804e8ec7 0xb8a027c09b0ec6 0x20223b1c11f041e 0x1eba079c0f307da) (w 0x45c058404f809e 0x1e1e02787b08edf 0x1dac3c982830ed1 0x10a3b4c28b0f0e)) (q (w 0x167c3d647f98146 0x1ea4472826710c7 0x247c3f887bb029a 0x35c10280750f02) (w 0x1dac526878714d2 0x1eee2cf8804829b 0x28da402c59b1071 0x166452048398b36)))) (q (q (q (w 0x21e62d08a9890df 0x28e2442c59b1455 0x164416b48918b46 0x22d624e88ea85af) (w 0x1e9a3adc28b0eb5 0x11c54947a78b3e 0x18fe150863e808f 0x27d2005c2f90015)) (q (w 0x163c53742f98b2a 0x1eae1a087aa91c3 0x20d2472c27d1239 0x167c00148eb8bfa) (w 0x22d62c988b48007 0x99a4a3c5a11461 0x11ac3d5495b8402 0x23960fb88e48f57))) (q (q (w 0x29a440d801b0f51 0x1dac54f843b08ee 0x1e4c13887690a16 0x1e0404d854f029a) (w 0x35c533874288ef 0x81453e84768a17 0x142c04d876905ba 0x142e2a7876b029a)) (q (w 0x1ff43c988871065 0x53423b850b0d42 0x536245876b0a9e 0x82c23bc8af0f01) (w 0x153c3b4809b05ba 0x1d0e2d4883a8a17 0x11dc10580db05c5 0x142c2a787690136))))) (q (q (q (q (w 0x10042078a7681b7 0xbc0d381be8a17 0x1fc219bc33709ee 0x20ce28284f783ce) (w 0x20ee35087fd0a15 0x170413684e111f5 0x3762d480dd017e 0x90a08dc11b0052)) (q (w 0x1f3c07780ed109e 0x24c31c40ed8ffa 0x154a049c233071a 0x18f2378c9490de2) (w 0x1af231ec423012e 0x138442a86f1094e 0x103c01684010b82 0x153c2e280dd0126))) (q (q (w 0x1fc2049c66f0b52 0x167423286bd946a 0x18f4049879e8de3 0x46c41d810f01da) (w 0x1a94351867f0cae 0x1eb410586a70cc2 0x1e343c3847712c2 0x1da406d86a1029a)) (q (w 0x66a049c09b0a9e 0x1704270855b009a 0x26c10585a90a16 0x1e1c3a187a9094e) (w 0x22641b7404d8a9e 0x216427086d30ab6 0xdc200840f0b82 0x1ea425383b5009a)))) (q (q (q (w 0x10ec04987890e86 0x1a8c38785a9153e 0x1a9c33086a50cde 0x1da406d86a10ffa) (w 0x153c3c384770416 0x24e3fe88f0809b 0x1dac026827b14d1 0xea44aa860a809b)) (q (w 0x23840d2879f0cf2 0xaac3cd801b07c6 0x18fc3b58a9f0876 0x59c35189610f5a) (w 0x1f3c42680650e5e 0x1a4c13084cd04c6 0x172c0a6878d045e 0x1a843fe85cd082e))) (q (q (w 0x9c404d820b05ba 0x153c3b4804d0f26 0x10c022850a8037 0xfc0f887e30216) (w 0x5940c3854f036a 0x173420b8087010a 0x1a843fe85cb0a46 0x6a032c7a914e6)) (q (w 0xb2454f8065094e 0x1cbc3b585c505a6 0x9840ce87cf109a 0x8bc3498263017e) (w 0x26c10582dd0d42 0x1e4c2a7876904e2 0x11dc0a6878d009a 0x8bc123872e8037)))))) (q (q (q (q (q (w 0x6e00d848a809b 0x1963c6809d1269 0x6c2c7858b0b8a 0x101c04c401b8ed6) (w 0x1e1c3d8858b0f52 0x21e00d825d0a9e 0x5cc27a827d0dc9 0x82c2c580870e12)) (q (w 0x1e1c3d8841104ba 0x1c22043c01b0a9e 0x104412e80870dae 0x1462043c01b0f62) (w 0x22843de409982c2 0x21c3c0809d82f6 0x162c2e289350f5a 0x163c3c6854f0f0e))) (q (q (w 0x12043c54f0f0e 0x99c3c481ab00d6 0x82c2d489d30f52 0xeb206dc0870506) (w 0x249c1a680f3087e 0x1eb2079c38904ba 0x24a41a140db81b6 0x42e2d489ff1512)) (q (w 0x1cfc13d86ab0fe5 0x138428b85530f12 0x42c3ba85c10416 0x6c3d685290942) (w 0xa0c06d80870b52 0x42e500878881b7 0x36e14580db0f25 0xbd40cc86750e49)))) (q (q (q (w 0xf2412e820b0032 0x43e25383890036 0x28f20a6c25d13dd 0x3cc404864b002a) (w 0x1cfc1a683b50802 0x97410586e30dde 0x6c25383890792 0x129c00d820b029a)) (q (w 0x1bc1de890081e7 0x43c079414d93a6 0x11fc14982950f52 0x1cc52d410f81b6) (w 0x534087877480e7 0x1bc12a81650f3e 0x161c232801b0152 0xe7c14189d300e6))) (q (q (w 0x36c2cf80870b52 0x28c08188d8821f 0xf6c4b3886501a6 0x35c38d879b0632) (w 0x1252069c7a90b3e 0x1e6c18c8173944e 0xd0c54182250efa 0x170427082cb10aa)) (q (w 0x34c3ba80cd13fe 0x274c2cf854f0f52 0x16a437885a904d2 0x21c2e2810f019b) (w 0x36c1418a9f0036 0x24c2069c28b0f26 0x34c10585c109c2 0x21c2d487ad0942))))) (q (q (q (q (w 0x1414214822c81b7 0xb8c08689f6821f 0x1e4c44387650d56 0x2a41cf87ad01b6) (w 0x97410580870b6a 0x3ca06dc0d30036 0x1a9c047871b03ba 0x119417187450f52)) (q (w 0x9542c3811702ca 0x1bc039819d0eea 0xe7c4e98269029a 0x34c12e820b0152) (w 0x16a406d859f08fe 0x6c3cf83c9010e 0x1d14047850a81e7 0x82c17186a10ffa))) (q (q (w 0x6c12e83c9022e 0x147419e839c829b 0x11b40bf87ab0fee 0x1df43cd890100ee) (w 0x167c2a7839f0f52 0x6d42d485c109c2 0x5fc19683e6834b 0xfc44808057089a)) (q (w 0x119428287f71406 0x17043848855034a 0x1140a687750256 0x3cc15d82b90086) (w 0x153c2e2839f0f3e 0x34c54f801b0152 0x21c2d480db0b3e 0x89452181b080af)))) (q (q (q (w 0x215426c83430a36 0x219453a85c10b52 0x1e6c18c83db12ce 0xb8c352864912da) (w 0x167c12e80d7022e 0x2402079c2b90b52 0x259c0b9414d82fe 0x5ce2cf831907b6)) (q (w 0x1e6c3be810f0f51 0x138442a814d02e6 0x33407987750b82 0x17142d4805701e7) (w 0x82c043801b0a9e 0x15e06d80d3153e 0x1ff432489330a15 0x1d1435086a5011e))) (q (q (w 0x9741058117113a 0x2432087c01b0792 0x17342e585270f86 0xb8c35086a30ffa) (w 0xe2408789f7021a 0x2a41cf879f0792 0x97410580870b6a 0x1e4c54f843b0036)) (q (w 0x161449c8494821f 0x148c0f183b7092e 0xf6c2e685cb082e 0x1e6c3fe866f0632) (w 0x227440386a10d4a 0x2a7c00d825d0416 0x15c08787930b3e 0x23d20b9c0d301b6)))))))) (q (q (q (q (q (q (q (w 0x1e6a0d2c31907b6 0x105c29181a5111a 0x19242e685cb034b 0x60435086a50ffa) (w 0x27dc086812b05c6 0x15c08781730eea 0x2a41cf80db0b3e 0x97410580870b6a)) (q (w 0x15e0698a9f0036 0x16a406686030b7d 0xb4c141828b0f26 0x24d4043801b0a9e) (w 0x15c2c587ad0b8a 0x153c2d480f2819b 0x15b408540d38416 0xf6c4b387f10f52))) (q (q (w 0x201c351879b0e1e 0x1e4c12e8775113a 0x162c3d680cd01a6 0x171400d8087126a) (w 0x21e450040db80ae 0x3ce17b8449088e 0x1e242b6888d143d 0x1a94387864901e6)) (q (w 0x4ac17181810d46 0x34c06d89f7021a 0x21c2da80a9073e 0x163400d825d0416) (w 0x162c3d685c5126a 0x287a069c0cd00ae 0xbdc3c4856d029a 0x1a8c38784090eea)))) (q (q (q (w 0x1e8c30189110ff6 0x16343d680cd01a6 0x171416980570b16 0x82c043801b0a9e) (w 0x8cc033841480af 0x10fc36280011296 0xb3c0e486230ee2 0x9a413680bf0202)) (q (w 0x129c3be8111023e 0x13843d487450296 0x16a42e087f11202 0xe244b085b50b8a) (w 0x1b343ba82d300ee 0x1e3414883c90122 0x6c105825d00ae 0x4343e84001810e))) (q (q (w 0x43c989f7109a 0x16d4054839f0122 0x6c12e820b010e 0x15c3c682910876) (w 0x23844638a6c8003 0x25b43cd831907b6 0x1a943e787fd0c92 0x82c08b82e30d42)) (q (w 0x1674148801b04ba 0x1d1a066c9610f5a 0x1ea423681490efa 0x1bc448084e110aa) (w 0x16742a785a90b82 0x5940d240d38eea 0x192439785cd0b96 0x1a8435287cf0ffa))))) (q (q (q (q (w 0x1e4c4fb810d05c6 0x1e7c2ce80cd01a6 0xa444b087ad0002 0x2a42e2839f0f1a) (w 0x97410580870b6a 0x1e32000c0570036 0x15c00080cd8b1e 0x40668a9e8003)) (q (w 0x33c3c9400180ae 0x99202bc2830516 0x14a42e783ab0f7e 0x1eb42cf887e819b) (w 0x1a843ea87fd019a 0x45c13d86cd05c6 0x15c0ad8789040a 0xf2404380010f02))) (q (q (w 0xf6c18e40cd8036 0x105c3de89dd10f2 0x224c3d685290b9e 0x1e7c35085a10ffa) (w 0x26c54f80cd05c6 0x15c0ad8789040a 0x1e045258775022e 0x33600d80870002)) (q (w 0x16242c588930f59 0x3360008781019a 0x1e6a067c58f11dd 0x3641af82f10666) (w 0x342ab875f092e 0x2cc102865d1262 0x1e042e2839f0e12 0x170427087350002)))) (q (q (q (w 0x33c322876f0b52 0xf2414887ad0a52 0x2a7c00d82590122 0x21c066878d0b1e) (w 0x34c3ef879281a7 0x24412c87ad063e 0x3343c6801b0f3e 0x1914211866481a7)) (q (w 0x1dbc4c6820f03f6 0xa4412c81170d9a 0x2441c483c90b1e 0x18741e340d98036) (w 0x125c25987a91172 0x1e7c3cd831b091e 0x1d844fe85cc81b7 0xec437386e90f86))) (q (q (w 0x36c25b848f061e 0xf242c7890102ee 0x1dd43cf80910712 0x16a42e084e110aa) (w 0x36e2da854f0b8a 0x10fc3d484ef1131 0x1ed414e815d14ee 0x1a843b088cd0ec6)) (q (w 0x1084211870f0d86 0x1a2434787cf0d16 0x1e4c117884d12d2 0x34c23f80d901b6) (w 0x153c3cf83c90122 0x9640008781010e 0x2a7c21d82910036 0x34e066878d0b1e)))))) (q (q (q (q (q (w 0x197206cc34d0c11 0x22417140db8522 0x33406d878c81e7 0x1d9435580f281b7) (w 0x964000878101b6 0x3343d6878d0522 0x1dd206dc01b022e 0x406d80f39516)) (q (w 0x1be405d801c81b7 0xb42e688fd08e6 0x413d80dd0052 0xe9c2c78a9f0876) (w 0x1b34046808701a6 0x1c3c3e1867f0cae 0x1a9432480b70d46 0x96408b829105c6))) (q (q (w 0x2ee00d80cd0f1a 0x1e6c22b84a511bd 0x10a41cb88450fee 0x1e24284851b0686) (w 0x2a7c04384e10176 0x34c06d859d0b1e 0x1a8c38786cd010a 0x1e3412c829105c6)) (q (w 0x170400d8117019a 0x173a043c0870b52 0x29b420b8585127a 0xf4c3cd84b711c2) (w 0x57c3d480870786 0xb8c35087cf0ffa 0x96400087810112 0x3343c6858f0522)))) (q (q (q (w 0x6c08b80db01a6 0x314333804c810f 0x2504131829d0b9a 0x1a843e786930ffa) (w 0x1e4c117889d04e2 0x6c12c8001010e 0x163c54f843b0522 0x34c1d380cd0f1a)) (q (w 0x407980db08fe 0x6e20887b08003 0x2a7c50b80110f61 0x2a12026c0010f5e) (w 0x1943b5408780ea 0x1714026858b0b1e 0x19624e893e809b 0x1360268a490ed5))) (q (q (w 0x22614185230fd1 0x11e205dc1fd0fb5 0x129c2788a6b0fba 0x16cc43383a4819b) (w 0x1e9206dc5830b62 0x1eec00240dd8526 0x43e183831c8203 0x536294849f0905)) (q (w 0x17020aec17d0499 0x298411f41738b52 0x5de04887cf019e 0x97413e84f912bd) (w 0x60613e8a8082fb 0x696221865b064d 0x82c3e988a30ff5 0x7764d688b08393))))) (q (q (q (q (w 0x270a0f1c1fd114d 0x144c2b541f18c92 0x1f3c30381dc83f7 0x1c7451941dd8122) (w 0x36e06d839110ca 0xdca107c7130e11 0x1c22123c62d0da6 0x26a4393424d822e)) (q (w 0x97416c824d13a2 0x83a126c04d0032 0x83e25482f50822 0x1e24132c155139d) (w 0x1e7412681e304cf 0x9743d8877b041e 0x1e0400c87a90952 0x1e72126c79b009a))) (q (q (w 0x1e243cd820f04ca 0x13412e824d0176 0x83e3c087a90f62 0x2ec126c4110e11) (w 0x218c0bd891484cb 0x1d54388870b0f5a 0x56c3c484f913a2 0x1ec43cd804d0152)) (q (w 0x1eb40c5824c82f7 0x1ec542418b813a 0x5ec0c5879d0557 0x1ea40c387b10f36) (w 0x13e4385417b841e 0x62e4e887550e22 0x74429983390849 0x172c39886fb0316)))) (q (q (q (w 0x1ff401d86330b9a 0x1d3c088811f03ee 0x27440c086d70fb6 0xa44026825904fa) (w 0x1ec43d48a7d0b1e 0x5ec3c681870876 0x1dd201dc79b041e 0xae608b818b8102)) (q (w 0x162c49a809d0f59 0x1ef204ec5c50136 0xb263ce82bb80f6 0x1dd43ce815500f1) (w 0xb3e0f886a480f3 0x1e7217bc40b0e11 0xcb63ba83078102 0x1e3412c818114f9))) (q (q (w 0x1e8c091820f02f6 0x1ec402687a90076 0x19d44a180b28077 0x24643ba417b8c36) (w 0xec107c4110303 0x1cea199c79d0f62 0xf3c00c825d022e 0x7f43cd804d0f3e)) (q (w 0x55e03d81568673 0xe444cd810f01b5 0x1dd419c85a107ae 0x1e243d8877b0102) (w 0x260206dc03b02ae 0x36c13e87a3059e 0x1ec40ab878903fa 0xec3cd804d04ba))))))) (q (q (q (q (q (q (w 0x223206dc7810666 0x13ac368410f84ba 0x218c464415789fa 0x113429885610f5a) (w 0x22340868623089e 0x108429183510d9e 0x172c2db89af082e 0x1ff43a886490b9a)) (q (w 0x242c35086a30d4a 0x43d7879b0076 0x97413984070f46 0x36c3c9828b0f02) (w 0xf9c539804d0f62 0x17143cf89350636 0x1343ce803b0152 0x67c4278260859f))) (q (q (w 0x43c0888623084a 0xd441ff86cf0dee 0x1d4432485b7135e 0x1a8c35286930ffa) (w 0x9cc203890b0d42 0xe9c539828b04ba 0xec3cd879d059e 0x36c3c9804d0f02)) (q (w 0x5644e740db8f62 0x57c06d803b021f 0x125c3dc40db8076 0x96409286a102ee) (w 0x29cc1e7858f0522 0x1dec3c084870f5a 0xb3e02687b10f1a 0x7740bb83110f59)))) (q (q (q (w 0xb3a0bbc3cf0b1e 0x1e6c3cf831b02be 0x60a167c0db0076 0x11942ce848d02b2) (w 0x1eb425784fd07fe 0x122402785b7135e 0x1a8c3a8877b0002 0x1a843fe85cb0a46)) (q (w 0x13412c8781024a 0x1e3414887b10b1e 0x12bc0e487ae809f 0x237424687a3061e) (w 0x5941eb84650b3a 0x21d412089890f5a 0x13412c803b0f36 0x172c29187cf059e))) (q (q (w 0x1e34148858f0ffa 0x5ac0c8418381b6 0x1b2c4a58a5f0d92 0x16dc4d7835107da) (w 0x27a40c182330dae 0x17342e5804f0f3a 0x1a943fe87510cde 0x7f409286a10d46)) (q (w 0x9643d8803b0ef6 0x36c3c6858f0522 0x1e0400c82cf074e 0xec539879b009a) (w 0x55c212880c809f 0x7dc31986370df6 0xb7c16e8111023e 0x57c02740db880e))))) (q (q (q (q (w 0x24ec48b403b8076 0x447b8a9e809f 0x1c620c1c03b0f3a 0x273a0c8c8ad0a52) (w 0x5da0e4c7ad0f76 0x724335878d0522 0x1eb424781650332 0x130c270820b0322)) (q (w 0x442e088550f5e 0x6412e831b0f3e 0x1e6c3c084a9009a 0x171449a81830f52) (w 0x6620bbc03b0b52 0x1ff433785cb14c2 0xb8a0c8c6a10d4a 0xd2c3d681910572))) (q (q (w 0x1e7c3d784c30416 0x13400c825d0636 0x1ea43cd87810952 0xa2c2e289350306) (w 0xec00881770f26 0x1e04114879a82ef 0x29640c54191809a 0x694297870306d2)) (q (w 0x1eb418883cb03e2 0x106c3cd8019079e 0x6963c0804d0246 0x1bc0d283bd139d) (w 0xa5414989d30f1a 0x1e7c05482830522 0x22920d2c03b009a 0x69450d81c983fa)))) (q (q (q (w 0x12a400c825d0b6a 0x24d40c181910f52 0x134091879b0b8a 0x1e040bb87a30076) (w 0x1e4c3ad818a8323 0x1e0412e879f0322 0x1e8c2e289350306 0xb220bbc04d02ee)) (q (w 0x5dc00887af01a6 0x1fac2a641838076 0xb220c8c9a11162 0x24d40c187a30056) (w 0x17020bbc1770b8a 0x16a40bb87431066 0xc2402641838076 0xf3c44541a582ee))) (q (q (w 0x1a94324879b0f3e 0x13408b81a505be 0xaac0c187930516 0x1e4c13780d30f3a) (w 0xec00887af0306 0x1ebc069879d0316 0x5dc539803b0022 0xac3ad832c81a7)) (q (w 0x24d43cf80d30f46 0x6940c187930b8a 0x13e145804e8057 0x163c3d688930f19) (w 0xaaa069c5890b16 0x13c423c417784ba 0x1e6c3d484a505e2 0x5dc44e86a30e1e)))))) (q (q (w 0x16a43c9828b009a 0xe944bf83570b82 0x1e741eb80810eea 0x443d7800113d2) (w 0x60e01583a70076 0x273c0c181550f11 0x443d780010f3a 0x1fd439141558076)) (q (w 0x219c4a384290dfa 0x554494886908d2 0x27a41eb89cf074a 0x443d780010f3a) (w 0xac1d3804d0152 0x1558076 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,69826572361793),(1,1040449173949014168),(5,257522057164194992526507319301),(8,16980517089),(9,126033652970105136648265733),(13,16912130077),(15,905319193217540233),(17,11275608201),(19,7822257249153256194172),(21,117661166985281),(29,138551887913025),(31,1080969475564863656),(35,2804112281281264459785),(38,8523358232),(39,314466089639638480372413956121),(40,126940162754778232313184264),(42,65893320155017815553974417),(43,1139503622980640831),(44,1126035162276708515),(45,12819243169),(50,4612149944718706712617),(51,15975249690491451785235),(54,9924807708507631837218),(55,117658147291287),(56,1126035161940680851),(57,117661972979867),(60,11610521628),(67,1253416),(68,591793069672302851552785006640),(73,15237582626915535536175),(76,138554572644461),(77,572022029566877753),(78,6752269509139414655033),(82,74356907868128918665347224),(87,693320777689975230534252699656),(93,37782658398028115437002793),(99,10404346509172259651611),(102,2292162369654711694153813472911389),(103,1860056472474861623),(105,11342438519),(106,8043618173639590125708),(108,106095784934584877006364754),(109,29231449014098956457680059120728054793250995019801),(110,314467599985247248916530085904),(115,84628054252200738265702408),(116,402911604345648235855822991653678874894364),(117,51676294157459449485213300933339086873),(118,1022576860198207726905341501467),(121,327708),(122,130869688240410236721250326),(128,1044962120432017554),(133,1196076),(135,1876181),(141,49851810672715961867109540743935664145),(144,693275741697817789794676293649),(146,96718677547956825762406441),(147,29016581061176261829951504),(148,106114550341789),(149,123706736386205),(163,15237474508084322025507),(166,886403455877045606088843010118),(169,111225344864159682825560109),(170,123708480938049),(171,1837537374759501869),(174,855784546259722390),(177,1085493419445952713),(185,16980476091),(186,1107989974220087459),(187,117102350901273),(189,589409937122046747065170631034818573574152),(190,37782658542144952042070041),(192,1875996),(194,619044377066954497796020174998),(197,1744924),(200,314466089897991977695460122649),(213,1126004372998037667),(214,1085496718316232877),(217,128655344099495),(222,49851485795126143728871316107359813636),(227,8707786537483153784989),(228,257511175503576326363987312648),(232,11602063203519176969556097957082674483819043946521),(236,132507057733676),(237,10920972448373055807529),(238,8376927346756989315111820814901273),(241,257511175429789350069149106184),(242,9372085537604500193472),(243,120409074008211),(253,77380144830929271703077037),(255,89464347826476211410968584),(262,18777536198219978954535994059783323665),(263,15368953941),(265,132503030833310),(266,106114751733918),(267,132503030800542),(272,1153027618821636241),(274,128654404575399),(277,8855234388183685071007),(278,999919528229429405),(287,11437260579666835849238),(291,33853465088905123471802384),(292,11437553315291882373142),(294,8389304364),(306,37782658488101757654597673),(307,1744940),(334,14093884494345543311407),(339,1107991623756079270),(340,106115691405456),(341,1744936),(343,106115691372688),(348,117102350704665),(349,1745065),(356,1384532),(357,130307900031163),(358,94566389129277),(362,139104999686331),(363,12618036868861838139465),(368,4612194980716322824252),(379,8389402668),(380,242662544862056434120058617881),(387,1286228),(389,8412688193342863409352),(405,135252211654696),(406,688156),(411,408388356340072090387031234929552987013149),(413,222658218901580),(420,29017208250479166001192969),(422,1531272257522516045),(433,61147063951932887628704169165414842398),(434,111225344855152481960067089),(438,7707625168552931266524532009476126),(451,15235047526),(458,15369674963),(471,465527381835863706676182555875416408768528),(474,111225861386506195044180016),(476,13208332683067693391913),(479,132507057823962),(482,116554742833239),(483,1531279404482338889),(524,38387305919409498479771664),(526,6937351636592926365221033232228383),(538,5172633493308538213648956292317342),(543,3763460089245669244944),(558,3726688208735562776580),(560,224307486400597),(561,14905446649199623692322),(571,327704),(573,1062976521022054601),(579,3800421132487614603289),(581,229400),(583,1071984270166769830),(585,15237542088470770106418),(605,8389304360),(612,334869421927041808443627556064606980087825),(616,124825649645354268595019821),(623,9224444023324234522794),(625,1603343596932366437),(635,125908779753644),(640,139104396091610),(642,139104127590618),(643,130307497607341),(647,96718751334932021021900825),(648,9372085537604164386989),(652,138554573095021),(666,3300681810140649012377741940929723768064163856),(678,6937351636593147726148268479406105),(680,5679292583093809250455823604457476),(690,9445818464106941358256),(694,13134617770966043172905),(696,37783101119885884734767149),(700,1945619916787433522),(702,140200283398314),(732,1603340298196131885),(739,1126025813676220573),(756,1153061708313116862),(757,140200551833744),(771,3383639),(772,192971404951628),(773,218255339962372),(774,16624611772265696738803716),(775,220459195646028),(776,77380661308241986201305238),(777,1878038428814213125),(778,3481897),(779,3514709),(780,217706389553168),(781,3547417),(784,84628054252212832490905608),(786,22971287808256118655918084),(787,3219725),(788,792315780876008606474164346905),(789,3350797),(791,215507366297616),(792,17181941804),(793,220455168622608),(794,46527969795707080394128591874676695048),(795,224853215133712),(796,15532527832722422546451),(797,15237393441090730926099),(800,15680227917992938979370),(801,15938482335024872701994),(804,3449113),(806,3514649),(807,1711436585461653564),(808,3219739),(810,52174409840056924993158278359130800151),(811,3416349),(812,1896080320886358066),(814,1720444884228038718),(815,3481959),(816,3481969),(820,6287839160904490860616257321959428),(823,3449129),(824,1004422576154566802),(826,3547433),(827,3219755),(829,3350827),(831,3416365),(832,4612140914978322751500),(833,3547437),(834,3514697),(835,314463368523486144181328592904),(837,3449143),(840,3547447),(841,3383611),(842,3416379),(844,3547451),(845,38083487868852574695440400),(846,3350847),(847,74357461319993474833236079),(853,3547457),(854,1720444883154165822),(855,3252549),(858,3252551),(859,3285319),(860,2679079),(861,732891938021731965830582026265),(862,1126035162142621911),(864,3449161),(865,3514711),(867,279806488991789448598548226052),(869,217710416576588),(871,216061149134924),(872,224307486343244),(877,217903139613466042903239507976),(878,3449173),(879,2924885),(880,3763523139640452431888),(886,3252585),(888,137454457495767),(889,4575269964623068626972),(890,16912228437),(895,12617996332616766644249),(898,314470926117851349313292787760),(899,3514721),(900,360476),(903,3416421),(904,3449189),(908,13245271212161739063344),(913,8191327264458147430550),(914,1945603423240601668),(915,89464237222579010602868744),(916,9408924968811622563985),(917,1860051523867394098),(918,90673421238057828771667985),(919,11437553315291949621286),(926,17181941979),(928,31133566493744192247332914),(932,111225344823623436009480237),(933,10957874945921974403120),(934,111225344855152482161369129),(936,3416445),(937,93998336303003415255498774),(941,38386973832963681618952221),(942,34156213151735780934524969),(945,96718234826099056733003793),(947,38387564200851425303306281),(950,1769983380147617877),(951,84628054292745779161538582),(953,146090526637718666236546646020),(957,8389140541),(962,15033081885),(968,17181941872),(979,127006345191570),(987,1031443076219551945),(989,1044962120432017571),(990,1384594),(991,13208440776058035019846),(992,3911115109376611991556),(993,3416405),(994,9076798003793328914582),(995,118210252169385),(996,97020134199069293020495880),(997,125355869667475),(998,1130529962589487251),(999,3383607),(1002,3383655),(1003,4058770141607484645417),(1004,9445818456959444320401),(1008,812119194395164532798566768648),(1010,2433305),(1011,9076798002144061595846),(1012,314472437459624837383008534576),(1014,118209782268057),(1015,9076798002144061595798),(1016,1876114),(1017,96718234826097956214775833),(1018,100065961246871),(1019,1139545960823275707),(1020,968374536876777616),(1022,3383679),(1023,279803768465896887926265290777),(1024,3121521),(1025,89464311009555305910837273),(1026,140200283398294),(1028,3911115109377417396240),(1029,14093884494344268242999),(1031,1126019766160801948),(1032,77380144857964063808299177),(1033,119310501748832),(1034,13134568225872584286281),(1035,2629933),(1036,9408839395470833500310),(1037,1876121),(1038,1531271707766587417),(1039,2580791),(1040,34155881083312061513310249),(1041,17181941886),(1042,106114751766686),(1043,855786745819775126),(1044,1711436584656011309),(1045,8523368657784919367830),(1046,1153060609606656197),(1047,140200014766233),(1048,1062977070912282820),(1050,17181942001),(1051,16980598988),(1052,1148520721598955670),(1054,9445881521098324631742),(1055,9408979025751650787518),(1056,140200551866512),(1057,2109625633168282999515621548695590),(1058,8523395679382683590806),(1059,118210252169366),(1060,111225861386506744732852297),(1061,8707908163813708046537),(1062,11437553315291949621270),(1063,1720444882952634419),(1064,103367511432038939215175702),(1065,139653010940059),(1067,111225344855152483302383633),(1069,131403519107230),(1070,633902378359572664730294550702),(1071,132504104607902),(1072,1139548708931281097),(1073,16577388646),(1077,97318457319582),(1078,32644797613768524266078249),(1079,1148548761561784510),(1080,37782916652443498103365680),(1081,37783101119884235198881837),(1082,93695551328666912121307177),(1083,1040457422434017446),(1084,999917878961954963),(1085,1153045214564450385),(1086,2629913),(1088,1126004372997906472),(1089,1153054008711504032),(1090,1148542163887808695),(1091,14093884491596093202491),(1092,86321058291739),(1094,84627943648310134728556569),(1095,118210252169369),(1096,17114833137),(1098,13134590744420611301421),(1099,89464679944436779632107545),(1100,13134590746619500208201),(1101,2924841),(1103,16980598910),(1107,257511175429789351718416547848),(1108,127006345191593),(1109,237708971094752496350132379657),(1110,108203546837467422882717769),(1112,93694961032856553415655449),(1113,37783101313563759798091824),(1114,13208364209366676987945),(1115,215421214094099937019488895001),(1117,16980590701),(1118,1785012995462407642489164067422216),(1119,435610616084571169010222894370474061799432),(1120,84628054391824972708519944),(1121,131403183644834),(1122,1126024166086688951),(1125,1080989263283986477),(1126,103367511405016791560798230),(1127,10470006869),(1128,74357461301979627019452617),(1129,633902378027427675967910707373),(1130,77380661380308376802107568),(1131,9445818464105129156753),(1133,118790096367881736891875413),(1137,129205368479917),(1138,940872212109508208661860032542),(1139,77078245480485829981429950),(1140,8781695141208057897161),(1141,16980517057),(1142,13208440776058035019814),(1145,96716463916148333211803673),(1147,16980385904),(1148,8523427204579471048872),(1151,13134590742770135670829),(1152,1327261),(1153,1417373),(1154,94902964506261946789896227),(1155,9445881518899301408958),(1156,118789506040538483340779602),(1159,12654862782119964491784),(1160,279803768465896887926399508505),(1161,117658348617879),(1162,1108003168359596184),(1165,9445872513899271192773),(1166,63140865323836139482021928706895093790),(1167,1327257),(1168,96718751334931471333040153),(1169,141304359002208),(1170,141304223744096),(1171,10330573033781437079569),(1172,16980467941),(1173,1765480877145907216),(1174,1139541013557977306),(1175,999917878492004448),(1177,84628054252205136177995793),(1178,17047404663),(1179,9445818456959444689056),(1184,93696104717478324525588505),(1186,89464347826477860678475781),(1188,89464347826481709439066147),(1190,9445881507353758081184),(1191,1603340847951945763),(1192,9335137990867450028189),(1193,11806208974137992618001),(1194,15385052987366256058373),(1195,1071984270166646947),(1196,8892402627246401446051),(1197,4685981958111746170921),(1198,13134568228071808999492),(1201,1896074823731028036),(1202,38386973832960382882734105),(1203,8523368657784315240595),(1204,232759024658453856363122933785),(1205,37783101295536165806776361),(1207,13134644787616005505069),(1208,38386973832960382815510553),(1209,1720444884026662999),(1210,4612154448320548798509),(1211,9445818439365110898848),(1212,37783101322573159686701104),(1213,10920936402533539455001),(1214,84628054252205136379322373),(1216,96717644530287598515912729),(1217,819743653069250706),(1218,1080995317913796775),(1219,176480005750844),(1222,2393557092557860895834081910267926),(1224,107900798693559874546376729),(1225,267426182052032283734584959017),(1226,111225344864159682825420845),(1227,886400735498763035597200875593),(1228,103370499912668569821437974),(1229,118761685950660),(1230,103367511432038939215175750),(1231,71335183677961896250147016),(1234,38387564236874176417480720),(1235,1711436585461702716),(1237,1327132),(1239,1711436585058664493),(1240,7261870194180952373618037546737705),(1241,9445881521099398504607),(1242,9408965510005838848215),(1243,9076883580983483097254),(1244,76473450461726245536760008),(1245,9445881521098727104687),(1246,94902964501753399024525338),(1247,84628386370167903757795353),(1248,1711436585461317677),(1250,1878069770868719661),(1251,1603343596999467109),(1252,118488824206716455900004368),(1254,1153027620029784240),(1255,1745058),(1257,139100973129882),(1259,77380144830929271703249072),(1260,74356870952116175569674390),(1261,32040260867454665727688722),(1263,1724947383538122797),(1264,4685981958111478079561),(1265,1327255),(1266,855784545655677080),(1267,12544240882069076066377),(1268,14160674900),(1269,38084705520614416947855376),(1270,2393542236975084175347634990661640),(1276,17114816570),(1279,120409275457693),(1280,1417362),(1281,986391133470040204),(1282,74357424408490929508909206),(1283,141295700803680),(1285,93695551328666912121233430),(1286,1153045214564843553),(1288,96718677764131256136867865),(1289,421969742230852648525610293257810217140228),(1290,96718234826099057001693225),(1293,102812659613740),(1294,12986944728738331992096),(1295,747653619948109896),(1296,109957136162841),(1297,13134590746619500314665),(1298,125908511531209),(1300,77078097884011944036024486),(1302,77380661380311127124738249),(1303,9408965510005369086167),(1304,1126035161941205205),(1308,140204713132273),(1309,15436791927),(1311,1417256),(1315,1253404),(1316,1253460),(1317,1384605),(1318,1384601),(1319,1418698760385085490),(1320,846789374619841371450957774870),(1321,85770296107069),(1322,1417316),(1323,13134644787066249257001),(1329,105565330546729),(1332,1253420),(1334,4259864321440170894869544279904479809655734327),(1336,16912228381),(1337,1876012),(1340,8855504637150434468012),(1341,96717644530288698027515933),(1342,1384492),(1343,1144037465621479585),(1345,139104999809197),(1346,1196072),(1347,17181941947),(1348,139105000005837),(1349,1286184),(1350,1286188),(1351,95115339636785),(1352,732891031327407791653662302216),(1355,360488),(1357,83567246254121),(1358,12482699315),(1359,1008876143438897217),(1361,360472),(1362,1603340847884836905)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2478605,get4 s2478605 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2478605 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e343c0809d0f39 0x13412c825d02ee 0x1c9430d888c813b 0x1e8c1ea812305ea) (w 0x29fc01341838f02 0x1fc437888790b52 0x60c3d489b9067a 0x162c2c787ad0f1a)) (q (w 0x454f87af0ade 0x2a42e2879d07d2 0xac3cd85b5009a 0x60e04e81550076) (w 0x2a1c42989510c05 0xa0c3c9877513a6 0x78c0e4826f04f6 0x16a428841a585a6))) (q (q (w 0x1a9432489be8393 0x1e240e487931242 0x1e6c00c84a9034a 0x1e8c091809d0f02) (w 0x13401d802b02aa 0x1ea40c582d30b8a 0xae0c1810f0306 0x5543ce80d3153d)) (q (w 0xae01582bb0056 0x54a01dc04f0f25 0x13bc1b2404f8a52 0x108421186190d96) (w 0x8c442782330c16 0x19844588527128a 0x1ff406780930cde 0x1a8435286a70f9e)))) (q (q (q (w 0x55623689ce81a7 0x2022069c4a701a5 0xc041a1418392a6 0x6ea0e4c3a5034b) (w 0x6420f1c981102e 0x2ac45f41918836 0xb9421f88cd010a 0x181c355867512a6)) (q (w 0x194414874f0eb2 0x1dec208870903fa 0xac19082950526 0x26c3cf804d0792) (w 0x9920f8c5c5126a 0x171449a81f78136 0x8ce032824c8453 0x12ec11481f110c6))) (q (q (w 0x1e0405d8a8c83e3 0x1e3414884110eea 0x2ee2e289350136 0x33c0ee8481047d) (w 0x20a40e8874f0f9e 0x134048829104fa 0xf2405d81870e12 0x1343c684110f3e)) (q (w 0x7c42e289350136 0x12d4080409b8f62 0x1e0205dc31912ce 0x1eb411981018f8e) (w 0xa0c148878d0176 0x1e7400087af0f52 0x7da0e8c02b07b6 0x10443ba8a8b0b16))))) (q (q (q (q (w 0x1ebc3d480bb0f5a 0xac1ed879d0002 0x96413241f183a2 0x36a0fbc04d0f1a) (w 0x20a43ac86ab07fe 0x163c026825904fa 0x1e340fb878114fa 0x26c1d381d103e2)) (q (w 0x26e3ce87a90f62 0x13406dc17d05ed 0x2a2c205877482fb 0x1ea404d87a302fa) (w 0x1ec43ce820f0f62 0x26c0bb804c8137 0x7f415c82e482fb 0x26c02682ab04fa))) (q (q (w 0x20a43ac86ab02fa 0x7220bec7b104fa 0x273c0d585830b66 0xa0c145879311c6) (w 0x99a0d5c02b07be 0x23420bec09b02fa 0x105c3d681d193d2 0x16242c5858d126a)) (q (w 0x7c62e285cb0b9e 0x1eb20bec17d0f51 0xe543db41f79056 0x5f4087809a8453) (w 0x26ac00887848137 0x1eb425a83190f76 0x4454f83e50b16 0x26c015804d0152)))) (q (q (q (w 0x5f63ce80010f5e 0x43d780110135 0x24d405d87ac8467 0x1e7205dc5c50b16) (w 0x2ec54f42338466 0x43d7802b0466 0x2a7a05dc17d0f3a 0x2ec3c6858f0022)) (q (w 0x1e7400087af0136 0x67433f81ba8003 0x13c43f982690d46 0x1e042d4827b040a) (w 0x6ac02b87930f12 0x26c02682830516 0xd1c45540578002 0x156c3c080cd114e))) (q (q (w 0x1a9c3308497096e 0x2ee278811705be 0x21820bec1d10f3d 0x255c4e741ab87be) (w 0x105c0be84230176 0x17343d688630a46 0xe7c14e888703e2 0xac00083df0876)) (q (w 0x15c17186a10ffa 0x2ee13d804d022e 0x6741d28393101d 0x1e0406681bb05e2) (w 0x13c413d80d70576 0x27a42c340cd8f52 0x1eb4431858d02aa 0x3343c988870176)))))) (q (q (q (q (q (w 0x40d583df073e 0x1a843fe802b0136 0x15c17186a30cfe 0x2ee02681170f52) (w 0x273c3d6886300b1 0xd0c2a983930a52 0x1384284851b094e 0x1e240ad85c10f02)) (q (w 0xb8c35386610176 0x40d5804d022e 0x1ea402b802b0136 0x82c1028a9680af) (w 0x1640bb805680b3 0x26c47b8001009a 0x106406e85cc80af 0x13c0eb8145005e))) (q (q (w 0x15b40c983b50aa6 0x198439681e30386 0x1ff433f870f0cde 0x1a8c35286a7094e) (w 0xaec31487810d42 0x13413d84f1013a 0x1ebc02c82390002 0xb4c30186310f46)) (q (w 0x172205dc09b0b8a 0x1b3c27081bb099a 0x28741b886d502e6 0x1c1c08d844307fa) (w 0x1aa43fe86570cfe 0x7f417286a10d46 0x1d6c3c982bb0f02 0x1e7c49a841b013a)))) (q (q (q (w 0xc842e283c307b2 0x45c04d80010056 0x33613d854f009a 0xbc43d6849d08f1) (w 0xe4c4e783a512b2 0x37627085010aba 0x20d406e88610b81 0x1a8c38782bb0f02)) (q (w 0xaec3c081fd05ca 0xac13d80cd013a 0x13408b809b0002 0x1e4a066c0bb0f46) (w 0xf643cf875b1436 0x153c00085b50056 0x144206ec09b013a 0x1e2406e811b90c2))) (q (q (w 0x171416980bb019a 0x1e8c04d80010056 0x40c587a900ae 0x2ee0a4891480af) (w 0xea066c3df0451 0x28940f2879f0b52 0x15c06687a30b8a 0x134015809b0002)) (q (w 0x62c04e827b05a6 0xee02b8a730002 0x198c33b83370d9d 0x8c442781710842) (w 0x8fc293852d0a52 0x22dc06788b101a6 0x163c14882590122 0x19fc35087fd0f9e))))) (q (q (q (q (w 0x1e34102850f0d46 0x15e02681170076 0x29b2027c499009d 0x2762c7879f13d2) (w 0x1eb404e80570315 0x1f3c3fe8661009e 0x81428786a10d4e 0xa440268259073e)) (q (w 0x1ebc1ef803b0f1a 0x26c000802b0022 0x99a008c00104ce 0x44040877504f6) (w 0x264c54240118002 0x1f3c3fe809d0f5a 0x1ec3ba8a7b0d42 0x46c3c4839f0102))) (q (q (w 0x17042e282d309c2 0xf644cd8301106e 0x443d181910f3e 0xec3c682590522) (w 0x26c000802b009a 0x17041c985048023 0x13e1ef81ab0f6e 0xa4402682590321)) (q (w 0x1e8a01dc03b0f1a 0x28943cf803b009e 0xac00887a90136 0x8403040018002) (w 0x8611a89048023 0xae493887d12a5 0xee1ff834d1011 0x1eca026c4170dfd)))) (q (q (q (w 0x166c3c5404f8b5e 0x15e2fa89b50bca 0x1e8204dc15f1195 0x13e404d805702be) (w 0x1de402b877e8137 0x11c0e040578136 0x2760ce80b70137 0x33622d845f143d)) (q (w 0x196411d809b0159 0x33432085370b26 0x89404e83d30742 0x1b440ab819d098a) (w 0xffc0da828304d2 0x13c31b8733081a 0x26c4f586fe8137 0x1d5c303861b0d06))) (q (q (w 0x24743a787590eaa 0x420383ff081a 0x9340e78203040a 0x22043ba409b851e) (w 0xdec3cc409d809e 0x702066c06106ee 0x7430f86270062 0x760278269033a)) (q (w 0x67400e80070381 0xd0a003c04f04d2 0x27fc07080df019a 0x7a426e80430106) (w 0xf4c006800700ae 0x186c34180b1015a 0x9a41cf80a90eb2 0x13c13587b300d6))))))) (q (q (q (q (q (q (w 0x184c1c687c0800f 0x184178800d0746 0x37c1a1837b06ba 0x10c04189ff01c2) (w 0x230c0f484dd0286 0x16dc27081b700ae 0x2a405886470f86 0x9a40f981b5073e)) (q (w 0x1e8c4d7826b00d6 0x4d439487ae803b 0x15c0f480430106 0x1e8c00e83c30b6e) (w 0x394078806b000e 0x1ecc13582690d36 0x101c1ff840d009e 0x97c141839f0152))) (q (q (w 0x81400081cf03e6 0x26c12681fd0406 0x53c41c878c800f 0x9a403787b31356) (w 0x1c1d3804f04d6 0xa0c00080a90136 0x760658774800f 0x15e00082830139)) (q (w 0x18ac4be80310371 0x27641e879e8137 0x1e8c3d980ad940e 0x101c1418001009e) (w 0x1bec00a8632819b 0x1bfc0488427117a 0x181c000828d051e 0x33e17283c90d42)))) (q (q (q (w 0xa9204dc09b0da1 0x26c34e8039006e 0xa0c134819d0da2 0x4067804f04be) (w 0xffc35286490cfe 0xb943518751135e 0x15c1268007081a 0xe620380cd0792)) (q (w 0x1e8c3cf859911cd 0x26e304842680af 0x1a8c3a889c10071 0x1044126800705ca) (w 0x1dc0ba8004800f 0x16bc3c1878f0eee 0x9643c640398af6 0x27940a789aa819b))) (q (q (w 0x104401c826b04d2 0x1c12c825d019a 0x1e14180010152 0xe63ac86830375) (w 0xe41ff89af0ed9 0x33c1ff8156819f 0x18bc0278269033a 0xa0c000828d0c6e)) (q (w 0x1c16c811f0222 0x75401c85b6819f 0x1ea201cc25f0d36 0xe427c87750b8e) (w 0x40678283009e 0xb6408f8111022e 0x1c08b8709000e 0x294c48182cd000f))))) (q (q (q (q (w 0xcc06a4007800e 0x14ec09580430686 0x1bc43d440398a86 0x40425084a70f5a) (w 0x15c29180cf8aa6 0x68c01d40d3874e 0x1a0c08f81bb0077 0x16dc3aa86dd0eb2)) (q (w 0x1fc43d440d584e6 0x37645487ad0932 0x16dc3ab8661019d 0x2b429184f5040a) (w 0x1e2421d83a700ae 0x4610b801080af 0x1ea4286830306b9 0xf9c008878100ca))) (q (q (w 0x10c1bc803308aa 0x10c43d6812b0686 0x241c29f85430a76 0x281c3d785e70bca) (w 0x1c406e40118876 0x148c2a4855309b6 0x28ec42884170bda 0x1e040bc80851152)) (q (w 0xb9412e824f04a2 0x1d5c30386ab0cc2 0x16dc06a874f0eb2 0x442a784f5040a) (w 0x15c3cf83890792 0x41cf80a90f12 0x34a008c59b04e6 0x1462019c5b71002)))) (q (q (q (w 0x17d410580330302 0xe9c41e8101015a 0x10ec06b85b50002 0x241c21880388067) (w 0x281c3d785e70bca 0xffc40440398876 0x13cc272802b8056 0x22cc1a4817a80af)) (q (w 0x82c2db87590792 0x129c52a406584ba 0xe451f805700ca 0x44019879f0792) (w 0x1e4c13980010876 0x1e8a008c78d0b36 0x233c0088033880e 0xa1414482870506))) (q (q (w 0x43d980070f26 0x139407488b28023 0x1e32038c7590cea 0x2b60038793050a) (w 0x15ec0ba84111355 0x33e14180ad0022 0x15ec2c186111409 0x4ac3ec40d3885a)) (q (w 0x34c3fc88cf01bb 0x281c2f4853f0a86 0x10b421d80010f5e 0xffc4d3818281a7) (w 0x19b433787510d4a 0x1e6c25586ba81bf 0x95440c816507b6 0x386216857b0b06)))))) (q (q (q (q (q (w 0xa2425080710055 0x1d6435582e50822 0x9cc105825d0b6e 0x1324404402b850e) (w 0x1a8c3a883ff134e 0x1eb408684a105ca 0x1e6c1ba8319089a 0x160c1e183d3076e)) (q (w 0x82c12e83450af6 0xac3d387ac80e3 0x384050807100ae 0xd1412e820b01be) (w 0x10b41a1878101a6 0x442d585ad0506 0x1e4c144828704e6 0x10ec06780ad000e))) (q (q (w 0x1e2428981c680e3 0x662069c1f303fa 0x58c05587a9093a 0x115420b83e710a2) (w 0x19d4172810d08a2 0x1d3c3ac86070d56 0xf242c0839f0152 0x2ae1bc825d0f3e)) (q (w 0x10c0ab80450c6d 0x159c10981df0f12 0xd0c1bc84310bb6 0x37e27085ad0b56) (w 0x17a422885430255 0x1eb451d80aa81d3 0x138406a87888157 0x2ac46a8a2d0426)))) (q (q (q (w 0xb94086845507ce 0xe7c05487590d56 0xf241bc825d04e6 0x16ac1a1879f0712) (w 0x37c2db40ab8b5a 0x6cc06980ab07fe 0x16ac1a1827302ca 0x1e4c20887750b5a)) (q (w 0x144c3c440ab8862 0x7cc0fe856701a7 0x2ac489825481bf 0x10443ba80e90862) (w 0x1e043d78a0706f2 0x16b42bd80a90686 0x2ae21d80010b56 0x11ec06a85070f11))) (q (q (w 0x1aac3d4879b05ca 0x1d6425384ab0f5a 0x15c2db80650056 0xe241e4825d0416) (w 0xd0c3cf8781068a 0x9cc2d585ad0af6 0x33c03880ab0876 0x1e4c1438289015a)) (q (w 0xcc14180070022 0x461bc80e8800f 0x159a015c5f5085a 0x10c42ed80578426) (w 0x1c3d940658bea 0xac1a140078002 0x16b43d7879f0eea 0x87c0fd402b8b56))))) (q (q (q (q (w 0x16bc3ca407186fa 0x1c3d840ab8b46 0x1c05582d4815b 0x2ae3c980ad0506) (w 0x1e8a067c4330459 0x5a40a340d5907e 0x227c51c87ae81d3 0x1dbc3ba40f18002)) (q (w 0x46e42380851496 0x1af209ac4a70325 0x516544834308ce 0x1e040a281350f51) (w 0xe5c4228984828b 0x5141a0843310de 0x153c2cc825502ca 0x51404280b0828b))) (q (q (w 0x1ffc3cd81230cde 0x1a94324811b0f02 0x20fc3d180591302 0x3c43c68001113e) (w 0x2b40558283050a 0x3c62f888228157 0x1e7a055c0ab0f3d 0xf443d8889f01aa)) (q (w 0x1c14180010156 0x2ae048878c800f 0x208a06ac8910f5d 0x11c0df411b8002) (w 0x81435188bd0cfe 0x2a0c27087890c52 0x48c1a18173068a 0x11c0d789aa808f)))) (q (q (q (w 0x674204877513fe 0xa34147879304d2 0x17c43c687a3050a 0xf2414180ab0236) (w 0x11e06a8001113e 0x942055c7390aa9 0xa0c023859b010a 0x260435286490162)) (q (w 0x46c2f887a30246 0x11e1e480d500b2 0x35626e81e90a91 0x5440d88a830685) (w 0x1cc26e81e90fee 0x5164e9826913fe 0x1e00380470159 0x227c134814b1201))) (q (q (w 0x11e05682830002 0x1e4a0a3c8bb10ad 0x51421a4047808e 0x53e1378a8c828b) (w 0x2802023c007008e 0x27fc0a2406b80d6 0x1e8a0a2c9d30196 0x17c4318415191ee)) (q (w 0x55e3ba87a304f6 0x1e4c3c4806b13a5 0x11c3ba827104f6 0x1e05680070506) (w 0xcaa023c0691509 0x1c12e80cd0b36 0x20b428a8830800f 0x2b600087b280d7)))))))) (q (q (q (q (q (q (q (w 0xcc3d84007800e 0x1e7c41e803282b7 0xffc47241698f62 0x13d40dd4175881a) (w 0x101c0ce8a07040a 0x1a8c33f87b10f12 0x81450341778002 0xffc1b641798f12)) (q (w 0x48c0bc417b881a 0x5a40bb82df05ba 0x9a448180070002 0x21ec2ab41698eea) (w 0x13d416e86a70cc2 0x3743d78709040a 0x10b409585e30a46 0xcc3cf85990eea))) (q (q (w 0xafc3d88841000e 0x281c2b8870882ef 0xcc21d80070002 0xce0b481770f62) (w 0x1e4a0b4c3d10f45 0x2c2019c9f90066 0xffc2db83510caa 0x1a9434987510c92)) (q (w 0x1c16f86a10d46 0x31c01d8a8c82ef 0x9840e5862f0ca2 0x1d5434986dd04c6) (w 0xd0a01dc7750e9e 0x14ec49b831d0f8a 0x5ec3d7894d145e 0x10b42f180070076)))) (q (q (q (w 0x74c11f403b8b32 0x132c20688090caa 0x1f3c349826107fe 0x8bc16e88710d42) (w 0x1c0bb811f0076 0xee3ba812b045e 0x41401d83c3089d 0x7bc163812b01ca)) (q (w 0x1e7c2cc842d0bc6 0xee12f82d30eea 0x1e32063c39707f1 0xee019809d0076) (w 0x1aac131888905bd 0x2763a787590d26 0xd404e80990b6d 0x153c4398789006b))) (q (q (w 0x16b43ba802b0686 0xcc003822f0b56 0x41601d878d0133 0x1aac1aa8a0d05bd) (w 0x159a04ec759013a 0x16e49b837900b6 0x1ebc28c887314e5 0x2742db84e100b6)) (q (w 0x1c11787750686 0x4142ee85df0f1a 0xcc01d85ad0b56 0xee3d884070f46) (w 0x1d3c16e88f302f5 0x28fa02dc0070d42 0xd0c2a287ad10ea 0x166404c85ed018e))))) (q (q (q (q (w 0x1e2401a879f085a 0x1dd43d185f510e6 0x1a4c13180bf0f9e 0x42038a0700b6) (w 0x1e3411780070076 0x2a3c16e40998066 0x137c28c409d8f12 0x1a8c3a885b709c2)) (q (w 0x17640638343013a 0x2fc0ce80990baa 0x16c349826304c2 0x17d44398789006a) (w 0x1e8c503822f085a 0x43ba878d0f3e 0x1c01984070076 0x37402140338f62))) (q (q (w 0x165c26e81e90a92 0x1c2201ac5e70bd2 0xb7c16e811102ea 0x1bbc37386ab0ea2) (w 0x32c01a403b800e 0xd62d7826b04d2 0x18dc38083ff084d 0xb7c16e8111039a)) (q (w 0x1d643e786ab047e 0x24400380010e9e 0x13d43ec87ae80b7 0x105c21d805b0b6e) (w 0x21040958709008a 0x1bfc20b8035057e 0x1d8a01ac7750076 0x1c3ac805b0d56)))) (q (q (q (w 0x13d4384405b880e 0x26402d85b68133 0xec01a86ff140e 0x101c3d180010f26) (w 0x103408f8808806b 0xb7447981cb099e 0x1a8413083ff05be 0xbe434487cf0d2a)) (q (w 0x1e3401a822f1162 0xce0198389000e 0x3bc26780d9084d 0x1f0c131826107de) (w 0xd617c86890d2a 0x1fc2019c0330f61 0x16dc07085190142 0x1a8c35287510cde))) (q (q (w 0x4042a7820b05ba 0xae3cf883d0056 0x16dc27a8a730a31 0x82c16e86a30ea2) (w 0x17ac06e803b8f5e 0x1dd4545802b0586 0x29ca015c79f085a 0x1a8c3a885b709ea)) (q (w 0x1464003820b05ba 0xb7435187510b6e 0xac50385f50416 0x2a2c00380010876) (w 0x892015c0330eea 0x9540c2888508d6 0x240c135806f00e6 0x166c2d7857d057a)))))) (q (q (q (q (q (w 0x1eb202dca8b030e 0x58c257879b05ae 0x158c3c484f90f52 0x1d442db84e100ca) (w 0xb7435086a30c0e 0xde420b85db01be 0x16042d583430022 0x46483854f0072)) (q (w 0x1e2201cc0070075 0x4940f980df11a6 0x1542b3403b85ba 0x1a8c3a885b709c2) (w 0xe1421585e10076 0xb0c2f5812b01ba 0x2a2c2cd8011058a 0xe9c02d80390bea))) (q (q (w 0xe7c054815b0056 0x1dd454580070002 0x140c3c440118066 0x4600887b08057) (w 0x8bc121803512d1 0x16541e483890122 0xd63e482da8067 0x149429580150a69)) (q (w 0x282c4d88035011a 0x1c000816d0942 0x48430640358416 0x244458841d047e) (w 0xee25088948073 0x15600080f10021 0x11d202dc59503b9 0x196253856d0cd2)))) (q (q (q (w 0x51c500878909e2 0x1e7c47c87a9094e 0x1dc3cd80390f5a 0x1e043ff897d006a) (w 0x192433786611496 0x1f3c30387d50e1e 0x1a8435186a50d4e 0x1e343d7812305be)) (q (w 0x1c44881690f46 0x4402a8001113e 0x149436381c2806b 0x1be250855b0aa6) (w 0x1ce2c3839b0fe1 0xfac03787ad08ca 0x166c2e088bb0a0a 0x2a2c2f787af0f46))) (q (q (w 0x29cc0b48a8b12fa 0x76c036803080df 0x4d40a981c3129e 0x2a3425384f10076) (w 0x1bc3d484a7028e 0x19bc330897d080a 0x1a9c33f870f0c92 0x16416f86a30d4a)) (q (w 0x1e8c3d78a8b0246 0x8e408d85ef02d2 0x444f8007006a 0x463ba801100aa) (w 0x3ca018c35b0685 0x6a008c01104ba 0x1e1201ac0110236 0x4401a801b0be2))))) (q (q (q (q (w 0x1dec008c0010f66 0x148c45a40358f62 0x1dd413d8a7c80ab 0x1a7a02cca4b0022) (w 0x1eb40b2855308ae 0x2a9409a84a708ea 0x1b654488bb0f52 0x21043c6804500c9)) (q (w 0x136416587a90afa 0xd0c0b989291176 0x1f3c488879b00da 0x19bc351870f0d42) (w 0x19244be86a70cc2 0x1c10582e30d4a 0x1e0444f88910f5e 0x1e8c091816900b2))) (q (q (w 0x33c2cc800101e2 0x19606b8709006a 0x194036c14f0f25 0xaf40a240658022) (w 0xe43c6806d0b36 0x19244be80650f3e 0x1a8435287cf0c0e 0x1ebc091820b05c6)) (q (w 0x3c444887a302d2 0x227c0088007073e 0x1643c08001006a 0x1dd42048156800f) (w 0x1e01a8011000e 0x9c43c980471009 0x1c12e80cd01e6 0x1e00087b30022)))) (q (q (q (w 0x93a008c7810592 0x3e405340358292 0x11e254896e8073 0x19740b28283049d) (w 0x1663ea87fd11da 0xf1a032c2010269 0xd04290406d8dbe 0x165c514406f867a)) (q (w 0x47413d82e48133 0x98c07785cc813b 0x167451840a1853e 0x31e1c18568814f) (w 0x32e2bc86910489 0x284a066c4a30d75 0x32a067c22f1282 0x11e2065c45902da))) (q (q (w 0x36627d81c3069e 0x3762c2846f0391 0xbfc0d3867b0d61 0x2e4034898281bf) (w 0x3864ef86ac8173 0x98406080c30ee5 0x4e415440ef84c6 0xc32078c2ef05d2)) (q (w 0xfcc338410186b2 0xbac1588214820b 0x1c3c2b6411185de 0x47610c82e88237) (w 0x225a036c06d11fd 0x294208fc88d0fca 0xa8404941218122 0x49610089448127))))))) (q (q (q (q (q (q (w 0xaa2095c4f50e99 0x4d617582ef044e 0x4cc09482a90239 0x86c154411d826a) (w 0x5c2094c2ef05d6 0x158a09ac3150d72 0x12bc3d6413989fe 0x51e23f831c828b)) (q (w 0xc7a0a7c47f097d 0x11943d6415388fe 0x56e29f87ac82af 0x1eb20b4c4910f59) (w 0x123c3d64171891a 0x5d624a87ac82e7 0x1eb20bbc47f0a91 0x12c43d64179896a))) (q (q (w 0x5f623f84c082f7 0x1eb20c0c4b70f59 0x165c3d641838b3a 0x64e29c87ac830b) (w 0x1eb20d5c5450f59 0x15043d641af8a8e 0x6ce18c87ac8363 0x1eb20bfc17f0f59)) (q (w 0x11fc3e641b790ee 0x6fe4ab87ac8373 0x1eb20e0c9590f59 0x26cc3d641c788f6) (w 0x7364db87ac8397 0x1eb20e7c8e90f59 0x26ec3d641d190ba 0x75642287ac83a7)))) (q (q (q (w 0x1eb20d6c1ad0f59 0x11fc51d41d79062 0xe00187ac83b7 0x1eb20aac1550f59) (w 0x2643d6406b80d6 0x29e05387ac8133 0x174206ac47f01a9 0xf641db41dd882e)) (q (w 0x3be13a80ee83c7 0x4a4078812d1049 0x77c07c886a81e3 0xdac370412985d6) (w 0x77e154826a825b 0x7da077c02101dd 0x56c2f141e587b2 0x7c64c8889883d3))) (q (q (w 0x28520fbc6450169 0x56c2f241fb84ae 0x55c04c4203830a 0x217c0e84205828a) (w 0x82e117872a83a3 0xa9a109c52302e9 0x6cc052421790c6 0x3dc41342198306)) (q (w 0x2441d940f781f2 0x6cc0b440f9879a 0x14540e3421b8306 0x87e1ef87a2838f) (w 0x1e8a112c5ff0f45 0x17e43d14137826e 0x8b62fd87a28453 0x1e8a118c3e10f45))))) (q (q (q (q (w 0x17d43d142338c02 0x8ee1ba87a2846b 0x1e8a120c3790f45 0x10ac3d1424d885a) (w 0x96621887a284af 0x1e8a132c42f0f45 0xe043d1426f86fe 0x9ce22287a284e3)) (q (w 0x1e8a143c3850f45 0xf743d1428987b6 0xa361eb87a28517 0x1e8a09ec13d0f45) (w 0x4c43d142918852 0x4be09787a28263 0x1e8a09fc13f0f45 0x11543d1413b8276))) (q (q (w 0xa5622587a28527 0x1e8a14fc44f0f45 0x114c3d142a588a2 0xae621d84368563) (w 0x218215ec43b0c09 0x163c40542c7843e 0x3de07d80f68597 0x3b207dc58b0299)) (q (w 0x163c04940ed8b1e 0x32e2c980ca8127 0x3ba067c25b019d 0x6c42b4414d84ea) (w 0x4fc166c04310be 0xb3e14a829301fa 0x15aa163c2c70b7d 0x17414a42d584de)))) (q (q (q (w 0x6cc0f1405d853e 0x5ec0ab884a83c7 0xb66120829485af 0xb7e1fa83f70b0d) (w 0xb8e2d385a51259 0x1e5a020c0410455 0xbde44f822b8002 0x1e34100825b023d)) (q (w 0x1e043c487af0ed6 0x1a4128879d0f36 0x170c013810d05ce 0x141a180750606) (w 0x16042da847d11d6 0x169c2d285a90af6 0x5640af82e3021e 0x43c3ce402782c2))) (q (q (w 0x5b412d8842823f 0x1e32171c22f0536 0x1ebc10082e30372 0x1d40bd84b90ed6) (w 0x1fc43c087890f36 0x57c44f85a90f26 0x5ee013849702c2 0x68c29384e70c85)) (q (w 0x5342ba84010f82 0x19d434980130042 0x8040ca866b0cda 0xabc0b287af008a) (w 0x94c0a282750506 0x1a40dc89ab04a2 0x6403184970af6 0x1163c080750ed6)))))) (q (q (q (q (q (w 0x26ac49980130299 0x19ac349866d07a6 0xa6c11786730c9a 0x1dac12d85a90f26) (w 0x8043d7401380ea 0x4c401819b028a 0x64022878d04b6 0x1e2403a83450ed6)) (q (w 0x1e4c3f888370f02 0x5640af889f0b52 0x47c013849702c2 0x4fc157401382f6) (w 0x1161208292804f 0x49a009c01305ed 0x554053404b8096 0xbfc35786ca80d3))) (q (q (w 0x60c1c881e2814f 0x5160c281e8824f 0x1bea09cc1930271 0x218c2c3414d8d6e) (w 0x57e1c987b682ab 0x8cc09f81310599 0x5e414482ce82f7 0x9bc0bd419384de)) (q (w 0x6e61f982b8832b 0x10a0f1c4bd05a9 0x1620f4c131027e 0x1542b340598b42) (w 0x4c410a40558cbe 0x1f02129c2e905d6 0x442166c0c3018a 0x1892167c2af027e)))) (q (q (q (w 0x2405089a50806 0x25e42ba8049053a 0x1a042b680d908f2 0x804253896b12ea) (w 0x1ff4349827709e2 0x12622b81748013 0x512050c1d303a1 0x3dc42f414584ae)) (q (w 0x200a07bc883139a 0x74612d8a571136 0x12e058804b0165 0xb3c098821505d1) (w 0x2022058c2250222 0x5ca059c1a3033e 0x4460b2823d1332 0x9bc0e9c17b0549))) (q (q (w 0xa761378292847b 0x9bc1f342cf843e 0xa4a16ac2a5053e 0x9c402142e384e2) (w 0x4ec097804285cf 0x2f609d80bc825f 0x202209dc57504c5 0x26a062c0c50182)) (q (w 0x2b204dc34d07da 0x7c05e40ad905e 0x2f612581eb0086 0x2aa0f5c31b02e9) (w 0x443cb40ab86be 0xfe2043c0870ed6 0x105c15840ff81fe 0x1ec420480b08497))))) (q (q (q (q (w 0x2a1403b87750822 0x1e041648781010e 0x190c34c8260810f 0x3ba058c52f0346) (w 0xa60168029045e 0x1d5434187110011 0x9dc327874f0eb2 0xe9c4f080028013)) (q (w 0x80e11a820281df 0x80a05ec8130179 0xa344cd42038b5e 0xbfe231872a85ef) (w 0xc261198137059d 0x217a0f1c23303c5 0x4a4174430d8262 0xabc02f82928253))) (q (q (w 0x4f440982eb05de 0xbac18682e880bf 0x40419a42af8466 0xc3600985be8203) (w 0xe9218cc85f05d9 0x170c2c185a514f2 0x175c149431d8b7e 0x40c0dc431f925e)) (q (w 0x3b420f80f48207 0xa3c121408d811a 0x3d610f815e81db 0xb9a0afc195059d) (w 0x7a414f829304b2 0x6e611282c6832b 0x862147c97d0aa1 0xa8c04642c78722)))) (q (q (q (w 0x16042df408d8226 0xb9e043878c8227 0x1daa195c74b112d 0x7040f5433387aa) (w 0x7061c3817f10c6 0x9d44de80210599 0xcde14687e683d7 0xce609e822505d5)) (q (w 0xca21a2c7191169 0x12941e987e1025a 0x8743c4412d8032 0xd263e183c6868f) (w 0xd2e117829b04c1 0x121a2c4a70689 0xf244f6434f870e 0x2641c3891e86a3))) (q (q (w 0x125c3d484a70f5e 0x1e5a1aac16d02ca 0x9fc4d540a18142 0x1e5c3d88123117a) (w 0x281c2fb85ef079a 0xd663b587af0b8a 0xf34091805b03ed 0x87c0e4405b8122)) (q (w 0x1c3ce805b04ae 0x178c0e582830142 0x1dac04883590bca 0xc3c0d9879f06aa) (w 0x16042c2838702e6 0x1e6c04c815b039a 0x1ea425384a90f5e 0x6240c6849702ca))))))))) (q (q (q (q (q (q (q (q (w 0x16e0b68185031e 0x2440c7818d121d 0x1ebc2558a1f079a 0x16c238816d040a) (w 0x233408f409982ca 0x5a418783cd0132 0x165424b818502ae 0x1ebc2558a1f0122)) (q (w 0x16c238816d040a 0x87c0ca409982ca 0xd443ce40a18452 0x24404c80a1023f) (w 0x5a4187818f031a 0x6140ab8171035e 0x16543cd8797092e 0x8143d784ab143e))) (q (q (w 0x59402d847102da 0xac412c801e8133 0x48e40d876a8143 0x1e4a04cc05b0132) (w 0x4343ba80251406 0xb9404e81c3050a 0x656355868305ba 0x71c1a185d300e5)) (q (w 0x6140ab81710356 0x26416982bd092e 0x8143d784ab0f36 0x1ce0b2816d00b6) (w 0x1dec3d885a30b7d 0x267421e85568393 0x1e240ca86ef0e7e 0xd0c2dd84e10a2e)))) (q (q (q (w 0x165429185a300d6 0x43c1e281c90f3a 0x6240b881ab00e6 0x11c42558a1f031a) (w 0x125c0ab8169061e 0x16c10287af030a 0x1ce04c816502da 0x43c0cac4070f39)) (q (w 0x1ec20e5c05b0393 0xa7a039c1cb00e6 0x1c3b5812f1026 0xd0c07a82570f3a) (w 0x1ae2d1892300d6 0x1dac4098257053d 0x28419a41cb800e 0x204c09783030476))) (q (q (w 0x2840e583428143 0x286003876b025e 0x1394350833b05fd 0x8bc43881fb09e6) (w 0x6340b68167050a 0xb7c13541678312 0x16541f581670f26 0x11c450f83890ef6)) (q (w 0x1ec405085d30bb2 0x12ac3cd807300d6 0x6bc04c82050f5e 0x16c0ab81710356) (w 0x125c0b6818502ca 0xd0c11d892e80d7 0x204c05085d700d6 0x1cc003876b025e))))) (q (q (q (q (w 0x8143d784ab0f36 0x55c0b881ab035e 0x5b424b818502ca 0xc7a035c09900b6) (w 0xd0c1a983350046 0x87c07a82d7060a 0x1e6c039806b0f3a 0x5c40d587af0956)) (q (w 0x61402d8157040a 0x125c0b68165030e 0x4e4137899e8047 0xf9a02dc157067e) (w 0xa9414982651036 0x9042b5885f02f6 0x16c1a181630466 0x125c3d78233077e))) (q (q (w 0x16e0ab80010f2e 0x1ae0e3820f0f61 0x1f43b5809106a1 0x5cc18784110eea) (w 0x59428284d30f62 0x1ce3d9858f092e 0xf2404883890db5 0x11c450f80750ed6)) (q (w 0x1fc40eb82f102ca 0x1ac1a18073092e 0x5942388a1f0f36 0x43c3ce805b0956) (w 0x1ecc0c7818d02da 0x4c2e0405b8046 0x1e7420387b10a0a 0x1e4a02dc10f00b6)))) (q (q (q (w 0x1fc43b581e712ca 0x16fa035c7b31036 0x4c0008797044a 0x58403540738f62) (w 0x1ebc2558a1f00e6 0x1ecc0c6816d02ca 0x23ac238805b0046 0x1ecc00087970f62)) (q (w 0x1ce0e4806b8046 0xa9204cc0910245 0xa340f4899f0abe 0xa440b883bb0362) (w 0x1e7c0c181b7072e 0xcf40ab80850132 0x38c3ba40998466 0xa6c01280290143))) (q (q (w 0x3d609b8774804b 0x43cb8029004a 0x273c4cf40258536 0x1b2c37684ad0642) (w 0x70c27084fd02b2 0x98c0d180bf004a 0x2134344869504c2 0x5843c482770132)) (q (w 0x63424b81650cfa 0x11c400087970312 0xfac19e816d02ae 0x1cc2a7806b00b6) (w 0x8c3d9829b045e 0x404c8796804b 0x59401287cf109a 0x16c0b6818d092e)))))) (q (q (q (q (q (w 0x9601187b300e6 0x29cc3c981b509ed 0x1e72012c05b004a 0x6d428f884b041e) (w 0x1ebc255879b14e6 0xd0403585b5004a 0x5b40ab805b067a 0x278c0f24025892e)) (q (w 0x44202dc3870b0a 0x106c1e689730a46 0x20d43d8406b8b1e 0x244040811e80e7) (w 0x5a43b5879f061e 0x16042bd807d0436 0x98a040c7b30b1e 0xa6c13b884d103e))) (q (q (w 0x4743c94099845e 0x43cb80bf0132 0x1bc26c80308133 0xe0c099856b01c6) (w 0xc60ef826d044e 0xb54361804d0f39 0x38434781370612 0x1e4c14d8277109a)) (q (w 0x1dac04880990062 0x6d43d480010f2e 0x26aa018c79f0b6a 0x204018821b070e) (w 0x1cc3d9807d01ae 0x1e74205815e8063 0x1cc00087970822 0xc63d980310eea)))) (q (q (q (w 0x1ec41198407060d 0x1ecc00087970bfa 0x17f4538404d8eea 0xc400087970466) (w 0x1e6c0c784a70f5e 0x1ecc01287a90952 0x5b424b818d0046 0x594018804d02ca)) (q (w 0x63c0c6849702da 0x1e6c25387af0046 0xc601287a90952 0x8cc205840700f1) (w 0x752026c5fd0f62 0x160413587f50206 0x1e22039c21b0732 0x43cb8031009a))) (q (q (w 0x943d484a70f5e 0x9b2026c0230f66 0xd0c2d980d1038a 0xe0c038856b00f3) (w 0x1e5c0d6821d0552 0x1532038c7890002 0x1f3c30387fd00d6 0xf3404880b50c8a)) (q (w 0x1cc086879f0836 0x59411c807105da 0x1e5c078876b043a 0x1ae3c487b30002) (w 0x9bc2b5851300f1 0x1e5c0d6821d00d6 0x28043c487b30002 0xf243a9406b8f12))))) (q (q (q (q (w 0x1c61c480911162 0x1e72039c0310215 0x163c187807100f6 0x105c20d823c80f3) (w 0x1e40b985230ba2 0x163c458868b0ec2 0xa6c11780010f2e 0x77203cc7b30f26)) (q (w 0x21432283c10ffa 0x163c0868687016e 0x27c4ec407d8536 0xf4403e82ed05a2) (w 0x1e740c985230362 0x6cc1cc805b02e6 0x1e43cf81830436 0x1e4c03980750ed6))) (q (q (w 0x5b40b2823900d6 0x1e6c0c7818d092e 0xc43c4821d0952 0x8c3d980010f2e) (w 0x943d484a70f5e 0xa044e24023809a 0xc646b8788804b 0x136137817902f5)) (q (w 0x265202dc22d1069 0x594109406b8402 0x1f3c3fe872f0b96 0x1d60d4878880e7) (w 0xe3c03386ef0761 0x7fa03cc2370186 0x8443c4407d802a 0x26641287888103)))) (q (q (q (w 0x1f2a01fc1b5007d 0x6d4037409f836a 0x1060da804080df 0xc7202bc0570f11) (w 0x25dc3c440b7836a 0x3461ab83a4817f 0x1a1a070c2f50259 0x1f02071c25b0122)) (q (w 0x253c4ae840d0c42 0x1c3c4aa864d07fe 0x641e9866d0ce6 0xbcc12340f185ea) (w 0x128c4cb408f811e 0x18608080608207 0x4ba04bc09701d9 0x2f43f640ed83de))) (q (q (w 0x12205ec0ad111e 0x1ac51181650a46 0xe440f2404980ca 0x8cc0f480be80cb) (w 0x40613c85b6817f 0x6ec26683fd014d 0x251406c847900d6 0x1c25384f10e92)) (q (w 0x1a8c387867f04f6 0x1a9c33086a50cde 0x276100825d013a 0x87c053c04d0539) (w 0x43648d832e8217 0x9844de819f0189 0x6840d187c0818b 0x159c0be81b08223))))))) (q (q (q (q (q (q (w 0x16b40a2411d8ad6 0xa141018792823f 0x8ac3d987970506 0x15fc2c280728247) (w 0xe4c2d3815480e7 0x8cc1448292825b 0x1ea2026c26f009a 0x2ca09bc79b0952)) (q (w 0xbe0e181bb005e 0x42a059c2770f25 0x1fc3b5410b8466 0x51647587968273) (w 0x5563d784a70f51 0xaba017c72d005d 0x9e1198883004e 0x1203bc0770ee9))) (q (q (w 0xa840254005837e 0x10443ce41578546 0x58600c876a82bf 0x19620b1c4e909a1) (w 0xd0a0b3c595045e 0xd0a0b4c0570482 0x5f40ad40318062 0x281c14380570ad6)) (q (w 0xf63d7803d0f66 0x1ebc503811f03b1 0x2714336411f8f66 0x1e5c13e80191522) (w 0x5ce12687b282e3 0x156a0bdc2350f65 0x11042308559098e 0x636112873c8313)))) (q (q (q (w 0x9420c7c24113ad 0xeea094c24f0252 0x28e2d080a304ca 0x78a0c9c2570f65) (w 0x129c03541a18446 0x25e2ca809680d7 0x1c2081c5910205 0x22c03c40718b2a)) (q (w 0x22e11981d280f3 0xa205bc30d016d 0x1c075402984ea 0x3c612d80f081d7) (w 0x1fba062c2750189 0x166c3d941a987b2 0x6b62cc87b28357 0x1eca0d8c5ab0f65))) (q (q (w 0x6143d941b58b5a 0x6de2f987b2830b 0x1eca0e1c5ef0f65 0x17843d941c58bee) (w 0x56e0ad87b2838f 0x1eca0e4c53b0f65 0xab43d941cb8566 0x6be0d787b2839b)) (q (w 0x1eca0e9c2c50f65 0xad43d941d78586 0x77e15b87b283bb 0x1eca0f1c2c10f65) (w 0x8a43d941e5857e 0x7de12c87b283cf 0x1eca0fdc5e90f65 0x179c3d941ff8bca))))) (q (q (q (q (w 0x8162f187b28407 0x152a107c5c50871 0x171415c42118b8a 0x8762e282d08427) (w 0x20a099c1330ee9 0x35c0a0408381ae 0xae015805681af 0xa84151861b0095)) (q (w 0x64073888c8283 0x41c10940e787a6 0xe44068830a8427 0x19b4012818a81a3) (w 0xf3c46040258e4e 0xc441e78324844f 0x105c04281d48453 0x5cc0d4872283ab))) (q (q (w 0x6a61c8828d035a 0x49a063c179018d 0x20a032c0650426 0xf641634083813e) (w 0x3fe08380fe824f 0xbba059c0b30f61 0x6c41a1410781ea 0xf243b54213836a)) (q (w 0x9c3c6422d8f3e 0x1e0412e825b0f2e 0x5ec0d58204846b 0x9bc119881082f7) (w 0x7740214237897a 0x1c3cb41dd83be 0x28843b5423d8ed6 0x5cc0d68336848f)))) (q (q (q (w 0x5cc0d68204849b 0x6ac0eb81fe84a3 0x7ec0fb885e84af 0x31614d80c484b3) (w 0x9a212ec28d01a1 0x7140ff407580ea 0x12943cd426582b6 0x992136c7af0f52)) (q (w 0x9960c281dd0426 0x1d213bc01d04d5 0x9da03ac04f03ca 0x2820f1c04f03c6) (w 0x1de03b82a5020a 0x882050c3670655 0x2040f44105827e 0x4a20f2c2e905d6))) (q (q (w 0xbb2110c1cb0356 0x78c04c80430266 0x3540c2413380ea 0x13c0fd82690406) (w 0x7407a831881ab 0xbb41398566803b 0x186c4a4828e83c7 0x77417642738cea)) (q (w 0x9e6144820e84ef 0x9f626a84d3039d 0xbaa147c1f70131 0xa7607a81e7039a) (w 0x5e4063856504c9 0x24942df40c7838a 0x996003876a838b 0xcb20e2c89f0389)))))) (q (q (q (q (q (w 0x80a11eca47047a 0x5cc128829f01da 0xd0a076c925113e 0x6c40e9805701a6) (w 0x15e0bd81fb036a 0x942015c02b0061 0x35a018c1b10392 0x6d407f829f00ba)) (q (w 0xa3416c80310686 0xc60b981a90722 0xd0c0d280d306b9 0x64c029802b0392) (w 0xb3c13780fd01ae 0x1e74208823c80a7 0x34e1af82b080bb 0x148c0f78555025e))) (q (q (w 0x5cc14582510406 0x1ce4036879f035a 0x1b627888ff0e22 0x161c48f814f070d) (w 0x10c1ce827100c2 0x95c0c9812f003e 0x27c0d58813040a 0xb8c021401f94d2)) (q (w 0x204c0d7812f00c3 0x1c44055810c81af 0x35c01d814f02a6 0x7f4056801f0a46) (w 0x16c3d784f1113e 0x7e4098a690f52 0x1f3c3418097005d 0x9ec0fe870d0e2e)))) (q (q (q (w 0x1a5c09d402f845e 0x182c16680950c72 0x288c23c86cb05fa 0x8bc017894f09c6) (w 0x103c5438793050a 0xe2400f878d0802 0x1b43cd84f10f3e 0x9ec44f805b0f5e)) (q (w 0xbe3d48a6903fa 0x204c01781ad01d9 0xfc0aa806d0f36 0x7f444f805b0f5e) (w 0x1e5c11e8a690f62 0xbe02e87a90f3a 0x8f401789250035 0x2f400f402f8f3a))) (q (q (w 0x227c492806d0f36 0x129c01f84110f62 0x298c3ce87a90a9e 0x8f40178a6903fa) (w 0x16c00d401f8f2e 0x1e7411e801f0f5e 0x1e5c3ce80070ed6 0x1ec200fc07f0037)) (q (w 0x261c508402f82a2 0xee13f84ed0ed6 0x25ba01fc2670035 0x8e11f85750046) (w 0x1a8c3e7870f1162 0x1e7c16d80910d42 0x21b43d780310246 0x9fc01f81fd09f2))))) (q (q (q (q (w 0x6c01d876b022e 0x8f43cb801f0f52 0x56c0e089ce807f 0x281c3d7803100bb) (w 0x1b611e801f0036 0x6c40fb81d902d1 0x2560ff81fb036a 0x244c01c81f70561)) (q (w 0x87c137825500f6 0x40c242879b02ca 0x1e7c0d587af140e 0x18d4066403983b6) (w 0xd0a03dc019079e 0x14c16c8203036a 0x19d403d879b043e 0x72401c87210c36))) (q (q (w 0x1dac08b80950a46 0x1ebc018879f0356 0x64c02b407b940e 0x74c02182870056) (w 0x87c14a402b83ae 0x148c0e381030f36 0x1a8414387d50056 0x74c0eb82db0086)) (q (w 0x1dac08b807b0506 0x281c3d780310f3e 0x6ac01580948087 0x2d404783268057) (w 0x641e783110452 0x9bc029829480af 0x1a1402b4053843e 0x824390871f0c36)))) (q (q (q (w 0x1e6c021810303f2 0xac2918053093a 0xc43cf806d08b2 0x6c3d4878d0f5e) (w 0x1e5c00f876b022e 0x1e32015ca07047a 0xfc3d7803100ba 0x1ea400f803b140e)) (q (w 0x10e00d823d0f2e 0x84c0ff85230071 0xa0c00683310602 0x87c13782db0336) (w 0x1e6c3ea86ab0cea 0x54c0b8870d0e2e 0x10c24e845914ae 0x1ebc018878d0356))) (q (q (w 0x281c01f802b03fa 0x7c01d876b022e 0x1e5c13f801b0f52 0x1e5c00f8a9b047a) (w 0x340e287b0801b 0x9943ce400d8f02 0x7e526800c8037 0x61c008c0110ed5)) (q (w 0x3600f8797001a 0x1bfc194841701a5 0xbd41a486e70d7e 0x2a43cd83e70032) (w 0x7e253879f0792 0x22c2015c1cd0265 0xa92018c25b01d6 0x6d40d883430476)))))))) (q (q (q (q (q (q (w 0xbb404c81f70406 0x3d40f380310506 0xe2404880cb030a 0xf413b403184b6) (w 0x7c3d7811f068e 0x2441c480cb0062 0x3d40f387a90f3e 0x7e3c0825b001a)) (q (w 0x79c0ef8099020d 0x1b040554031801a 0x3940b580e1054a 0x6c429181770332) (w 0x7ec0f980990102 0x3c401882ed0406 0x96c07a879b0032 0x7c0b981ad074e))) (q (q (w 0x1e740158793045e 0x153c551800d03ce 0x1ea425387b109da 0xa2414f40318f02) (w 0xe60b980f503ce 0xbb40ee82870549 0xe401887af068e 0x1e4c117801f02e6)) (q (w 0x3d40f3879d0056 0x1e3200fcaa3001a 0x79c00f802b8442 0x1eba00fc18b001a) (w 0x96c0f84031814e 0xcc0b9879e8077 0xd7c3c980b3054a 0xbb41948283039a)))) (q (q (q (w 0x66c38a81f30d0a 0xbd41e980f108f2 0x79c3cd81370032 0x1ea43d884f9001a) (w 0x26c37f403f84b6 0x1c5430384930c2e 0xf241c485950e1a 0x185403e4043845e)) (q (w 0x12c1ff864b1012 0x10c2dc847905f6 0x2cc01982970532 0xb4c253829d0f26) (w 0x24412d87b109f2 0x10e3ce879f0792 0x13c0e6801d04d5 0x964176401d83ce))) (q (q (w 0xcc065828302b6 0x743c980b3045e 0x2441c480430f5e 0x96c01f80390f3e) (w 0x1e743c08a470ed6 0x3407a81e70f52 0x340f3802b003e 0xa3c06a401d8316)) (q (w 0x1d40f480bf05da 0x1ec200fc1e7039a 0xa7a019c01d02be 0xa340b981a90172) (w 0x186c113879f0073 0x79201fc2390e2e 0x1f3c458828303ce 0x7c3c9822f0e9e))))) (q (q (q (q (w 0x79c11c80390f3e 0x7c3c9810104b6 0x1e7a021c781001a 0x1e6c0a38487049a) (w 0x2440d4879e8097 0x78c0fd4053810a 0x47c063803d03ba 0x1ebc1a381e702b6)) (q (w 0x154346403d801a 0x5b4025824504de 0x146401e83470b26 0x14c02184e109da) (w 0x96c00f8793045e 0x7400681e70f52 0x2a8c3d887810066 0x7e00681e70056))) (q (q (w 0x89a015c1390065 0x6412d86730c9a 0x115c01f8046807b 0x8043d7815b02ea) (w 0xf40cb872702ca 0x1e6c09b831b0032 0x1e7c0c2825b0f52 0x340f382390072)) (q (w 0x73454e88b0807f 0x13c13440438506 0xe3c06180668097 0x12c3c9822f019e) (w 0x6ec092819d0086 0x1f3c34186750e5a 0x165412d870d0e2e 0x4fc17140438402)))) (q (q (q (w 0x12e10f81e703ba 0x6bc0fb81e900c1 0x6140f381ff0406 0x160c1d2404f843e) (w 0x11e4178804b009e 0xa0427c84a70086 0x8e401c879f00a6 0x87c018821f03ce)) (q (w 0x340f387a9007e 0x116424e89748063 0x1ea43c080310073 0x5fc4e740318502) (w 0x72c0d5824f007f 0xc43c68039001a 0x1ec400f82810056 0x1ea400e80330f02))) (q (q (w 0x740f38104803b 0xba400fc00d03ba 0x340fb821503ce 0x4c442d401d803a) (w 0x7c0fd82eb05d2 0x7600681e7003a 0x7444f81e70b7d 0x1e7437a800d801a)) (q (w 0x1e7200ec76b00fe 0x1ea200fc00704ce 0x743cb800d01b6 0x1eba00ec7810f62) (w 0x1024006402b8386 0x1dac03f848b0f3a 0xae01587908063 0x7e018801f0f2d)))))) (q (q (q (q (q (w 0x2743cb80070659 0x1e5c00687a9003e 0x1e0400e802b0062 0x61c0088a4d000f) (w 0x1ec2003c797000e 0x6dc3d840119046 0x26aa003c0070022 0x654003401182fe)) (q (w 0x96c050401d801a 0x7200fc76b0f36 0x34003840b0316 0x1ec40008144800f) (w 0x76203800d800e 0xcb2015c58f0241 0xfc10b401d803a 0x34205801c8063))) (q (q (w 0x32431d400d8f5e 0x7630787c10ca6 0xb2c426807303a9 0xce3fe87cf0536) (w 0xe613a81110695 0x83a017c00d005d 0xa540d2813105ee 0x87c03784d3059e)) (q (w 0x1c13782370342 0xfe006823300b6 0xba021c22b000d 0x1dac5248a470822) (w 0x8cc11181068097 0x42413c8292809f 0x159c17682a500de 0x1f5c436852303e6)))) (q (q (q (w 0xbc27c85b5000e 0x3413780430466 0xb4c0ab40538f52 0x154011824280ab) (w 0x1b9c30d86910e1e 0x22c20b86ff0dde 0x1343cf822d0122 0x1e0411a805302f2)) (q (w 0x3d43c6858f009e 0xbc00387a9004e 0x9bc021804b0152 0x8e0178411001a) (w 0x13611980f5059d 0xc4c46283b90f19 0x1b3c2b386b309ae 0x69406e84c50a7a))) (q (q (w 0xe4417b8291139e 0x87c14a8321074e 0x5743c6405384de 0x244c29181ef0fae) (w 0x83c0378567139e 0x4c40f4885f00a6 0x1c3416782950faa 0x16d452b84030826)) (q (w 0x2a400387a909f2 0x87c13782330096 0x1e74026803f0f02 0xbc00680430046) (w 0x10c011879d0216 0x25ec3c04023801a 0x9c02786750f1a 0x13e440a84110e2e))))) (w 0x7f 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1040449),(1,963870936511217766),(2,1071984266945118310),(3,1867902),(4,38388006967745190874685481),(5,257522057164194992526507319301),(6,15301738593),(8,100616521957404),(9,16980599013),(13,14228324417),(14,4605248178175687302216665681346503562854866948),(15,4056858288658416209653906291425321),(16,11584834534455804010531),(17,1085492868011655213),(18,4320462761115697567501607992893448),(19,132504104656992),(20,94902964501756147803594765),(21,846789373845037587408418693145),(23,15301836912),(24,959372836052852838),(25,68625756498172809354598458356903903287),(26,135252682399907),(28,52174774923429790612522919271269023748),(29,2292179710789637620600347480629273),(30,10957757833086920630297),(31,40046908187590238831493850124173811737),(32,1080961228623568941),(33,1867968),(34,9445818452010501144672),(35,107599010086637867270250537),(36,33618507594191305781062380030798119795445043929129),(37,15301738520),(39,1085473624410554396),(40,126940162754778232313184264),(44,124829523799390715776917605),(47,9445638295379546153056),(50,65894390228326215200850017),(52,137453383622758),(53,13577312605488040747049),(56,215427259092146402988661293081),(59,77378927138628431371829276),(60,292180448849430019954954149907),(62,89464347826476211411034129),(65,8412670153101735731229),(67,1499176),(68,591793069672302851552785006640),(70,1072180900297924403201027858457),(73,1860056472676130863),(79,125355601059885),(81,7969961829223414095968),(82,74356907868128918665347224),(87,693320777689975230534252699656),(88,21103685198273035725521273528028381229),(91,9445872508400907755565),(93,1108003168359571608),(98,52174774963043871869655090817893900304),(104,8744783630415053889736),(108,881503981245039526145455161389),(111,17613974854745491238333836469593194500),(113,314463369556517323109019361288),(115,84627943648310134728548377),(116,15237474508084322050083),(119,453135323713980694441245728841),(120,49350124912141942523934099249593393177),(121,327708),(122,106113677393948),(123,1153054008711536823),(124,846786653761970476089734520857),(125,108203546837467422681276486),(129,108202919603130170765549609),(130,1153027618821513312),(135,1876181),(137,17181941987),(141,15385120547958608470057),(142,5192893616968799191242416038731944),(147,7933059328928870760550),(148,1153056757490630839),(149,111225787599528249327460393),(150,9335070435223637778534),(152,106113677910112),(154,30830265051100523125858338),(155,125357748199465),(158,106113677860960),(160,589390162948827723000659411455394642599958),(166,2875719),(175,14228103197),(176,83567782993929),(177,124825649640847370432765997),(179,15532599910661183987767),(186,9076870065234516426854),(190,1049464070926041191),(191,100616522457190),(192,128106594902118),(193,16577650790),(196,1010270297401707438553382125601),(197,1744924),(198,139102919336032),(199,77380144830927621898764384),(200,38386973832962032150175769),(217,118210990497894),(220,1139527817203556448),(222,49851485795126143728871316107359813636),(223,1071984266945257574),(231,8781695138458540515430),(232,309516143387771241327747211289),(244,106114550341728),(245,6368939081806831248420678647652356),(261,15237542083521692524599),(262,18777536198219978954535994059783323665),(264,1080995317913337983),(267,869297544701984870),(268,65289927305008105422782566),(269,8560307181928007909478),(270,7047494005754975993983),(274,141304224292960),(275,84628017435286430506229768),(276,812120101642940573180854738952),(280,119311307055200),(281,141303418986592),(282,1085459875615940633),(285,114912724066400),(288,132505178579040),(291,109961364054101),(292,11437553315291882373142),(293,9445705857618749947999),(297,1153027620230996064),(302,8744783629865163751520),(307,1744940),(310,131956697792617),(313,71946574860351725299702227024182771737),(318,8744815164408538407014),(324,119311441666144),(325,119311441272928),(326,119311441764448),(339,1107991623756079270),(340,106115691405456),(341,1744936),(349,1745065),(356,1384532),(358,32039338390617948640468996),(368,4612194980716322824252),(371,442408),(379,118211795779680),(380,242662544862056434120058617881),(389,8412688193342863409352),(406,688156),(409,83569393999945),(412,1139516821348753504),(418,279807698323495990641417388073),(421,11585127268431583174698),(422,1531272257522516045),(423,15234908262),(424,292180146544188138353286365192),(433,61147063951932887628704169165414842398),(451,15235047526),(471,465527381835863706676182555875416408768528),(474,111225861386506195044180016),(543,3763460089245669244944),(558,3726688208735562776580),(571,327704),(642,139104127590618),(732,1603340298196131885),(771,3383639),(779,3514709),(781,3547417),(789,3350797),(792,17181941804),(795,224853215133712),(807,1711436585461653564),(816,3481969),(829,3350827),(832,4612140914978322751500),(833,3547437),(834,3514697),(841,3383611),(858,3252551),(869,217710416576588),(871,216061149134924),(872,224307486343244),(880,3763523139640452431888),(889,4575269964623068626972),(895,12617996332616766644249),(898,314470926117851349313292787760),(900,360476),(904,3449189),(915,89464237222579010602868744),(928,31133566493744192247332914),(942,34156213151735780934524969),(947,38387564200851425303306281),(990,1384594),(991,13208440776058035019846),(993,3416405),(999,3383607),(1002,3383655),(1008,812119194395164532798566768648),(1012,314472437459624837383008534576),(1014,118209782268057),(1022,3383679),(1034,13134568225872584286281),(1037,1876121),(1038,1531271707766587417),(1040,34155881083312061513310249),(1051,16980598988),(1060,111225861386506744732852297),(1071,132504104607902),(1073,16577388646),(1110,108203546837467422882717769),(1112,93694961032856553415655449),(1126,103367511405016791560798230),(1133,118790096367881736891875413),(1142,13208440776058035019814),(1151,13134590742770135670829),(1156,118789506040538483340779602),(1173,1765480877145907216),(1175,999917878492004448),(1191,1603340847951945763),(1197,4685981958111746170921),(1201,1896074823731028036),(1204,232759024658453856363122933785),(1208,38386973832960382815510553),(1222,2393557092557860895834081910267926),(1234,38387564236874176417480720),(1237,1327132),(1251,1603343596999467109),(1252,118488824206716455900004368),(1255,1745058),(1261,32040260867454665727688722),(1267,12544240882069076066377),(1315,1253404),(1318,1384601),(1319,1418698760385085490),(1323,13134644787066249257001),(1347,17181941947)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2478605 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x92a026c0e70dc1 0x1341d386ff07ce 0x1a1419487e106be 0x1f40fa86070c36) (w 0x1c9c38687170e2a 0x4dc00c847901e2 0x13c11a878d0f02 0x8cc27c802701ea)) (q (w 0xe7c123803f05ea 0x10c011879b0152 0x1ea4006802f0096 0xcb4013c02f0822) (w 0x13601382c8807f 0xc2c051885f031d 0x8cc146839105ee 0x1e429789da809f))) (q (q (w 0xf3c18882290206 0x1e4c074804f0f3e 0x100c07b87d50d0a 0x295c3c6870d0e2a) (w 0x1e040be81d10032 0x11642c5849b009a 0x8cc02580070f52 0x8c3cd800d0086)) (q (w 0xbc01f80270f3a 0x7a442f811c809b 0xc2c02282410262 0xaec146823301a2) (w 0x3402180270f3a 0x186c113400d8046 0x1c5a022c6ef0087 0x96c00c80470086)))) (q (q (q (w 0x116c0fa83ae8087 0x1c9c03e80450ae6 0x96c01e80910086 0x104c1e7858d0032) (w 0x273a01ec7a9000e 0xf43c680a90006 0x12c01f800d0f3e 0xaec3c0802f026e)) (q (w 0x1e6c013879d009a 0x3ca006c7af0046 0xdc4e44023894e 0x1c3d488db003a) (w 0x16e417e82fb0ffa 0x1ea4278894f08f2 0x76003800d0126 0x1c44046873906c5))) (q (q (w 0xcc1fd801d0e2e 0x163c10084f10126 0x1ea44ad81b304b6 0x12200ec007001a) (w 0x74335870d0e6a 0x256c27881b30306 0x96c003800d0f52 0x8040c4898c803b)) (q (w 0x18dc330838907a2 0xa8415186eb041a 0xe240c8802b0122 0x96c00e879f0836) (w 0x1c3d484f10b1e 0x1cda00ec3d1001a 0x148c03587e90236 0xd40d981750506))))) (q (q (q (q (w 0x26ac1a7800302fe 0x743c68863013e 0x256c1008a470ed6 0x13c43ce80f3030e) (w 0x1ea400680070046 0x7b4108401d8316 0x8e0e7827d0436 0x20dc11d835b00ed)) (q (w 0x8942e185bf150e 0x1e5c00e80f50f62 0x862013c0070002 0x50439f402b8512) (w 0x804278806b0fd2 0x163c00687a9094e 0x1a0c0de402f800e 0xd443778015001e))) (q (q (w 0x19ec18a81a7119a 0x1b3c36886b30c56 0xf24100840d07fe 0x2441e4802e801f) (w 0x5d40448268802b 0xe1c0a4814b0b06 0x8e43c989ab014a 0x6cc52381830b1e)) (q (w 0x256c00e84f10512 0x3cc00484a70402 0x9c00680070f52 0x26ac0a1800e805f) (w 0x149c048825b0b1e 0x1e7c12d80150a5a 0x256c19084f1005e 0x1ea40048a470ed6)))) (q (q (q (w 0x1e740798027001a 0x3e0038001003a 0x3c3c68011042d 0x3cc4ad80090f26) (w 0x1e5c013800d0f52 0x3e0c580070002 0x304189814d0849 0x98c3df85d10716)) (q (w 0x1a4c3ea87fd0416 0x1c294822f0b1e 0x271a008c7a908b2 0xc841d380110e1a) (w 0x1ea413a800d09e2 0xbf417d81ea8023 0xf240b387410d2e 0x2c4008879f0712))) (q (q (w 0x1ea400684f108b2 0x9d4173822f000e 0x160c2de4011801e 0x89400380230056) (w 0x242435940158302 0x108418a845b0f86 0x25a403882f90d12 0xe2400387a91162)) (q (w 0x67c09a401d8792 0x9241a580210762 0x163c3e786930c0e 0x117452780388043) (w 0x100417e87bd00c6 0x8436c881d069a 0x1e7c1c483c90122 0x9d40088113002a)))))) (q (q (q (q (q (w 0xa0c5438793045e 0x11dc204822504a6 0x153c3d4879d149a 0xc840008797001a) (w 0x21c3c087b1001e 0x4600382e70b1e 0x4200ac1270f3d 0x102400740118556)) (q (w 0x17c04140218f3a 0x1d9c3d44023844a 0x872013c00d000e 0xce4177804103c2) (w 0x842015c225027a 0x1c2df81ef0b4a 0x292017c00d0a9e 0x6cc0c185bf0b06))) (q (q (w 0x96c00e879f0512 0xa6c117802b0ed6 0x1e34013832104be 0x1e7400781870046) (w 0x894006854f0022 0x1c00087970042 0x2a1c3c9401d8f62 0x1ec40108225003a)) (q (w 0x7600380010f2e 0x1cd438280590f3d 0x14a41a2806b0f1a 0x4410087a909e2) (w 0x1e5c3d8801d0372 0x86003800d0002 0x52011c07f0039 0x44011876b12e2)))) (q (q (q (w 0x1e5c3d8801d0372 0x8e401080070002 0x9cc37780f8802b 0x83415082a3087e) (w 0x24412d81190322 0x1e7c3b5841b079a 0x1e4c2d4806900fe 0xc84278858f002a)) (q (w 0x442538201001e 0x1ec400e81b90f52 0x1c00680010f2e 0x4b403240158042) (w 0x27c4e7834f0006 0x8400a878d00fe 0x440c3801d0372 0x1c00087970f62))) (q (q (w 0x46007815f0007 0xb406f40158556 0x16e423c80d90a5a 0x253c03586810376) (w 0x5410084a70012 0x1c443308011073e 0x1d643aa87570d06 0x1c00182810c9e)) (q (w 0xc843d4800d09e2 0xb341314003801e 0x15dc207827502c6 0xa0c54389e70f26) (w 0x11dc005825307a6 0x1e04173816f01e6 0x1164294854f04da 0x23b438a86170d26))))) (q (q (q (q (w 0x2124112870d0faa 0x1e7440a87110e72 0x3427880030f36 0x43cb87b10f52) (w 0xe2c379400b800e 0x58c3f689e70106 0xc8c2d082a70f26 0x1d742aa878d06c2)) (q (w 0x1e7c00581870402 0x23b4456884902ca 0x1f5430b873901f6 0x205438687150e22) (w 0x1e5c278852908b2 0x153c13680070002 0xc3cd879d001a 0x1024079400b8f52))) (q (q (w 0xdac028400f8f3a 0x31408a8207002e 0xa413081a3081e 0x1e4c34b822f04ea) (w 0x94c154828312c6 0x8940798477020a 0x13c43c082e7001e 0x9b400380010f2e)) (q (w 0x1e7417a800d0a9e 0x1ec43d480030f36 0x894543802a801f 0x4401d876a8023) (w 0x1e5c278854f0472 0x1c41081870002 0x8043d480030f36 0xbc0024011801a)))) (q (q (q (w 0x1e344318129013e 0x208426182250022 0x1ec4005800f030e 0x1e5c006854f0f52) (w 0xc3cd80070002 0xa0417040058f3a 0x1e6c3ce800501e6 0x2e3d4800d0006)) (q (w 0xf0c14581610fc1 0x108c497879f062e 0x3e00387a9082e 0x462c7892b0b99) (w 0x443c681bf1355 0x1b2c36786b5001e 0xd7c1b58523134a 0x4ac03583b507fe))) (q (q (w 0x1a1439c80f5081a 0x1c5438882810ffa 0x23fc26182e10e1a 0x2c0c3895b0402) (w 0x1ea43ce8005080e 0x9b400380010f2e 0xc3cd800d0a9e 0x7a005c2ab000b)) (q (w 0x13c4100800500fe 0x342a7826d0016 0x2ba007c7a90006 0x6408c879f0b42) (w 0x1dac19980ef0292 0x1e3403f818b139e 0x156c39f861b001e 0x1c3d484f106ce))))))) (q (q (q (q (w 0xc3cd854f04da 0x340058201000a 0x38c05d878c801f 0x273c3cf876b0032) (w 0x15ec12e83c30462 0x16fc2e180b70f26 0x2c0078225150e 0x1e5c006854f0f62)) (q (w 0xc3cd80070002 0x96c012400f800a 0x1fc3cd876b0032 0x3c0058201000a) (w 0xe00687a90006 0x1e4c00180310f19 0x3c005895b0012 0x1e5c00687a9000a))) (q (q (w 0x99c001c0070002 0x1ec41128630800b 0x1c00087970006 0xc38440018822) (w 0x143ce80010007 0x1e72000c0030812 0x43c000c001000a 0x160ac80008007)) (q (w 0x2003c5050001 0x206c00040098026 0x1600289aa8003 0x1ec4001879d0822) (w 0x63400385bc8017 0x12003c2250012 0x1c001879d0812 0x6a002c7970016)))) (w 0x80050006 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h46 h58 h60 h61 h64 h89 h90 h92 h94 h122 h124
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u82 := (R (R (R (R u90 (R Z1336 u89 89) 90) u92 92) u94 94) u122 122)
  have u74 := (R (R (R (R u90 (R Z1337 u89 89) 90) u92 92) u94 94) u122 122)
  have u37 := Z1871
  have u101 := Z1872
  have u110 := (R u46 Z2329 46)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u67 := (R (R Z3934 u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have u66 := (R u82 (R u74 (R u65 Z69 65) 74) 82)
  have u10 := (R u74 Z440 74)
  have u18 := (R u82 Z864 82)
  have good : Claims4 f s2478605 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z1195,(R u46 Z2336 46),Z3310⟩,⟨(R u90 (R u74 Z485 74) 90),Z1520,Z2613,Z3531⟩,⟨(R u71 Z745 71),Z1749,Z2781,Z3757⟩,⟨Z961,Z2055,(R u121 Z2939 121),(R (R Z3996 u60 60) u124 124)⟩⟩,⟨⟨Z186,Z1225,Z2394,Z3353⟩,⟨Z535,Z1571,Z2654,Z3614⟩,⟨Z776,Z1818,Z2804,Z3792⟩,⟨Z1028,(R u46 Z2118 46),(R u121 Z3041 121),Z4147⟩⟩,⟨⟨(R u71 Z330 71),Z1363,(R u46 Z2450 46),Z3408⟩,⟨Z602,Z1595,(R Z2697 u124 124),Z3654⟩,⟨Z805,(R u101 Z1901 101),Z2839,Z3833⟩,⟨(R Z1101 u18 18),Z2222,(R (R (R Z3209 u94 94) u110 110) u122 122),(R Z1101 u18 18)⟩⟩,⟨⟨Z386,(R Z1469 u61 61),(R u57 Z2503 57),Z3479⟩,⟨(R u74 Z683 74),(R Z1630 u64 64),Z2753,Z3713⟩,⟨(R u90 (R u82 Z908 82) 90),Z2023,Z2902,Z3883⟩,⟨(R u71 Z1163 71),Z2262,Z3257,(R u71 Z1163 71)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1199,(R u46 Z2342 46),Z3319⟩,⟨Z496,Z1556,Z2620,Z3574⟩,⟨(R u71 Z751 71),(R (R Z1760 u66 66) u97 97),Z2788,Z3763⟩,⟨Z977,(R u57 Z2067 57),Z2999,(R (R Z4014 u60 60) u124 124)⟩⟩,⟨⟨Z261,Z1230,Z2409,Z3375⟩,⟨Z546,Z1581,Z2663,Z3618⟩,⟨Z787,Z1844,Z2811,Z3809⟩,⟨Z1051,Z2177,(R u121 Z3138 121),(R (R Z4155 u60 60) u124 124)⟩⟩,⟨⟨(R u7 Z338 7),Z1367,Z2480,Z3434⟩,⟨(R Z623 u5 5),Z1601,(R u37 Z2706 37),Z3663⟩,⟨(R u82 (R u65 Z840 65) 82),(R u46 (R u37 Z1907 37) 46),(R Z2855 u103 103),Z3861⟩,⟨Z1129,Z2227,(R (R Z3232 u61 61) u64 64),Z1129⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R (R Z1495 u89 89) u94 94),(R u121 Z2523 121),Z3506⟩,⟨(R u7 Z713 7),(R (R Z1654 u92 92) u94 94),Z2760,Z3719⟩,⟨Z921,Z2029,Z2910,Z3944⟩,⟨(R u71 Z1171 71),(R Z2275 u124 124),Z3261,(R u71 Z1171 71)⟩⟩⟩,⟨⟨⟨Z156,Z1210,(R u46 Z2348 46),Z3328⟩,⟨Z503,Z1560,Z2644,Z3579⟩,⟨Z764,Z1773,Z2794,Z3778⟩,⟨(R Z991 u18 18),(R u121 Z2093 121),(R u57 Z3013 57),Z4053⟩⟩,⟨⟨(R Z269 u5 5),(R u57 Z1250 57),Z2418,Z3385⟩,⟨(R Z569 u10 10),Z1585,Z2676,Z3641⟩,⟨Z794,Z1866,Z2824,Z3824⟩,⟨(R Z1072 u69 69),Z2194,(R u121 Z3149 121),(R (R Z4165 u60 60) u124 124)⟩⟩,⟨⟨Z360,(R (R Z1390 u89 89) u92 92),(R Z2485 u110 110),Z3443⟩,⟨Z644,Z1605,(R Z2722 u61 61),Z3670⟩,⟨(R u65 Z856 65),(R u46 (R u37 Z1913 37) 46),(R Z2880 u64 64),Z3874⟩,⟨(R u7 Z1139 7),Z2236,(R Z3237 u61 61),(R u7 Z1139 7)⟩⟩,⟨⟨(R u65 Z428 65),Z1503,Z2541,Z3512⟩,⟨(R u7 Z722 7),Z1712,Z2766,Z3743⟩,⟨(R Z940 u3 3),(R Z2034 u39 39),(R u57 Z2922 57),Z3961⟩,⟨Z1177,(R u101 Z2313 101),Z3293,Z1177⟩⟩⟩,⟨⟨⟨Z161,Z1217,Z2385,Z3338⟩,⟨Z522,Z1565,Z2648,Z3596⟩,⟨Z771,Z1799,Z2798,Z3784⟩,⟨Z995,(R u121 Z2106 121),(R u121 Z3037 121),Z4107⟩⟩,⟨⟨(R u7 Z305 7),Z1341,(R Z2434 u103 103),Z3394⟩,⟨(R u74 Z573 74),Z1590,Z2685,Z3649⟩,⟨Z801,(R u37 Z1885 37),Z2833,Z3828⟩,⟨(R Z1097 u18 18),Z2218,Z3186,(R Z1097 u18 18)⟩⟩,⟨⟨(R u71 Z365 71),Z1400,(R u57 Z2490 57),Z3460⟩,⟨Z654,Z1614,(R u101 Z2736 101),Z3707⟩,⟨(R u90 (R u82 Z899 82) 90),(R u101 Z1938 101),(R Z2884 u64 64),Z3879⟩,⟨(R u7 Z1146 7),Z2251,Z3246,(R u7 Z1146 7)⟩⟩,⟨⟨(R u74 Z473 74),Z1510,(R (R Z2567 u18 18) u58 58),Z3521⟩,⟨(R u71 Z736 71),Z1728,Z2771,Z3753⟩,⟨Z948,Z2051,(R (R (R u57 Z2929 57) u58 58) u61 61),Z3992⟩,⟨Z1187,(R Z2325 u110 110),Z3300,Z1187⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1196,(R u46 Z2339 46),(R Z3315 u124 124)⟩,⟨(R u74 (R Z488 u66 66) 74),Z1553,Z2615,Z3534⟩,⟨(R u71 Z746 71),Z1750,Z2783,Z3760⟩,⟨(R Z964 u67 67),Z2056,(R u121 Z2940 121),Z3998⟩⟩,⟨⟨(R (R Z188 u66 66) u67 67),Z1226,Z2401,Z3359⟩,⟨Z538,Z1572,Z2657,Z3615⟩,⟨Z777,Z1823,Z2806,Z3795⟩,⟨Z1032,(R (R Z2141 u10 10) u58 58),(R u121 Z3132 121),(R (R Z4150 u60 60) u124 124)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1364,(R Z2460 u64 64),Z3410⟩,⟨Z605,Z1597,(R Z2699 u124 124),Z3656⟩,⟨Z811,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2841,Z3837⟩,⟨(R Z1102 u18 18),Z2223,(R (R (R Z3210 u94 94) u110 110) u122 122),(R Z1102 u18 18)⟩⟩,⟨⟨Z387,(R Z1470 u61 61),(R Z2511 u33 33),Z3500⟩,⟨(R (R Z702 u94 94) u110 110),(R Z1631 u64 64),Z2754,Z3715⟩,⟨(R u82 (R Z913 u66 66) 82),Z2025,Z2906,Z3884⟩,⟨(R u71 Z1165 71),Z2267,Z3258,(R u71 Z1165 71)⟩⟩⟩,⟨⟨⟨(R (R Z61 u10 10) u18 18),Z1200,(R u46 Z2345 46),Z3321⟩,⟨Z497,Z1557,Z2641,Z3575⟩,⟨Z754,(R (R Z1761 u66 66) u97 97),Z2790,Z3773⟩,⟨Z978,(R u57 Z2070 57),(R u57 Z3010 57),Z4042⟩⟩,⟨⟨Z263,Z1231,Z2411,Z3380⟩,⟨Z551,Z1582,Z2666,Z3619⟩,⟨Z788,Z1850,Z2813,Z3820⟩,⟨Z1054,Z2188,(R u121 Z3142 121),Z4158⟩⟩,⟨⟨(R u7 Z339 7),Z1384,(R Z2482 u110 110),Z3436⟩,⟨Z628,Z1602,(R u37 Z2710 37),Z3665⟩,⟨(R u82 (R u65 Z843 65) 82),(R u37 Z1909 37),(R Z2856 u103 103),Z3866⟩,⟨(R u7 Z1132 7),Z2228,(R (R Z3233 u61 61) u64 64),(R u7 Z1132 7)⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R (R Z1496 u89 89) u94 94),(R u121 Z2525 121),Z3508⟩,⟨(R u7 Z714 7),(R (R Z1655 u92 92) u94 94),Z2762,Z3721⟩,⟨Z922,Z2030,Z2911,(R (R Z3957 u60 60) u124 124)⟩,⟨(R u71 Z1172 71),Z2276,Z3262,(R u71 Z1172 71)⟩⟩⟩,⟨⟨⟨Z157,Z1212,(R u46 Z2349 46),Z3330⟩,⟨Z505,Z1562,Z2645,Z3589⟩,⟨Z765,(R (R (R Z1787 u3 3) u33 33) u39 39),Z2795,Z3780⟩,⟨(R Z992 u18 18),(R u121 Z2096 121),(R u57 Z3014 57),(R (R Z4062 u60 60) u124 124)⟩⟩,⟨⟨Z288,(R u57 Z1251 57),Z2420,Z3386⟩,⟨(R Z570 u10 10),Z1586,Z2677,Z3644⟩,⟨Z798,Z1867,(R Z2829 u39 39),Z3825⟩,⟨(R Z1075 u69 69),Z2195,(R u121 Z3150 121),(R (R Z4166 u60 60) u124 124)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z1391 u89 89) u92 92),Z2486,Z3446⟩,⟨(R Z647 u69 69),Z1606,(R u101 Z2729 101),Z3689⟩,⟨(R u90 (R u82 Z892 82) 90),(R u101 Z1934 101),(R Z2881 u64 64),Z3875⟩,⟨(R u7 Z1141 7),Z2238,Z3239,(R u7 Z1141 7)⟩⟩,⟨⟨(R u65 Z431 65),Z1504,(R Z2562 u58 58),Z3514⟩,⟨(R u7 Z723 7),Z1724,Z2767,Z3746⟩,⟨(R Z943 u3 3),(R Z2035 u39 39),(R u57 Z2926 57),Z3964⟩,⟨Z1182,(R u101 Z2317 101),Z3294,Z1182⟩⟩⟩,⟨⟨⟨(R Z163 u3 3),Z1222,Z2388,Z3339⟩,⟨Z525,Z1566,Z2650,Z3610⟩,⟨Z772,(R (R (R Z1813 u67 67) u97 97) u103 103),Z2799,Z3787⟩,⟨(R Z996 u18 18),(R u121 Z2109 121),(R u121 Z3038 121),(R (R Z4111 u60 60) u124 124)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1353,Z2435,Z3395⟩,⟨(R u74 Z583 74),Z1591,Z2686,Z3651⟩,⟨Z802,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2834,Z3829⟩,⟨(R Z1098 u18 18),Z2219,(R (R Z3205 u110 110) u122 122),(R Z1098 u18 18)⟩⟩,⟨⟨(R u71 Z368 71),Z1402,(R u57 Z2493 57),Z3467⟩,⟨(R u46 Z668 46),Z1627,(R u101 Z2738 101),Z3708⟩,⟨(R u90 (R u82 Z901 82) 90),(R u101 Z1941 101),(R Z2885 u64 64),Z3880⟩,⟨(R u7 Z1148 7),Z2254,Z3251,(R u7 Z1148 7)⟩⟩,⟨⟨(R u90 (R u74 Z476 74) 90),Z1514,(R u82 Z2574 82),Z3525⟩,⟨(R u71 Z739 71),Z1729,Z2772,Z3754⟩,⟨Z952,Z2052,(R u121 Z2935 121),Z3993⟩,⟨Z1191,(R u46 Z2330 46),Z3304,Z1191⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u97 97),Z1197,(R u46 Z2340 46),(R Z3316 u124 124)⟩,⟨Z493,Z1554,Z2616,Z3540⟩,⟨(R u71 Z748 71),Z1752,Z2784,Z3761⟩,⟨(R Z966 u67 67),Z2057,(R u121 Z2942 121),Z4001⟩⟩,⟨⟨Z247,Z1227,(R Z2404 u39 39),Z3372⟩,⟨(R Z540 u67 67),Z1579,Z2659,Z3616⟩,⟨Z780,Z1842,Z2807,Z3801⟩,⟨(R Z1046 u5 5),(R (R Z2164 u110 110) u122 122),(R u121 Z3136 121),Z4153⟩⟩,⟨⟨Z334,Z1365,Z2470,Z3432⟩,⟨Z609,Z1598,Z2700,Z3658⟩,⟨(R u1 Z823 1),Z1905,Z2843,Z3841⟩,⟨(R u82 Z1109 82),Z2224,Z3211,(R u82 Z1109 82)⟩⟩,⟨⟨(R u1 Z398 1),(R Z1471 u61 61),(R u121 Z2516 121),Z3501⟩,⟨Z705,(R Z1632 u64 64),Z2755,Z3716⟩,⟨Z917,Z2027,Z2907,Z3886⟩,⟨(R u71 Z1167 71),(R Z2272 u124 124),Z3259,(R u71 Z1167 71)⟩⟩⟩,⟨⟨⟨Z141,Z1201,(R u46 Z2346 46),Z3322⟩,⟨Z499,Z1558,Z2642,Z3577⟩,⟨Z758,(R (R Z1763 u66 66) u97 97),Z2791,Z3775⟩,⟨Z979,(R u57 Z2074 57),(R u57 Z3011 57),(R (R Z4047 u60 60) u124 124)⟩⟩,⟨⟨Z264,Z1234,Z2414,Z3382⟩,⟨(R Z567 u10 10),Z1583,(R Z2668 u60 60),Z3620⟩,⟨Z790,Z1852,Z2815,Z3822⟩,⟨Z1058,Z2191,(R u121 Z3143 121),(R (R Z4159 u60 60) u124 124)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z1388 u89 89) u92 92),(R Z2483 u110 110),Z3437⟩,⟨Z631,Z1603,(R u37 Z2716 37),Z3666⟩,⟨(R u82 (R u65 Z847 65) 82),(R u46 (R u37 Z1910 37) 46),(R Z2858 u103 103),Z3868⟩,⟨(R u7 Z1135 7),Z2230,(R (R Z3234 u61 61) u64 64),(R u7 Z1135 7)⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),(R (R Z1498 u89 89) u94 94),(R u121 Z2529 121),Z3509⟩,⟨(R u7 Z716 7),(R Z1656 u94 94),Z2764,Z3722⟩,⟨Z926,Z2031,(R u57 Z2920 57),Z3958⟩,⟨(R u71 Z1174 71),(R u46 (R u37 Z2278 37) 46),Z3263,(R u71 Z1174 71)⟩⟩⟩,⟨⟨⟨Z158,Z1213,(R u46 Z2353 46),Z3335⟩,⟨Z509,Z1563,Z2646,Z3591⟩,⟨Z769,(R (R (R Z1788 u3 3) u33 33) u39 39),Z2796,Z3782⟩,⟨(R Z993 u18 18),(R u121 Z2100 121),(R u57 Z3015 57),Z4063⟩⟩,⟨⟨Z293,(R u57 Z1253 57),(R Z2430 u103 103),Z3388⟩,⟨Z571,Z1588,Z2679,Z3645⟩,⟨Z799,Z1870,(R Z2830 u39 39),Z3826⟩,⟨Z1076,Z2211,Z3158,Z1076⟩⟩,⟨⟨(R u71 Z363 71),(R Z1393 u89 89),(R Z2487 u110 110),Z3449⟩,⟨(R Z651 u69 69),Z1607,(R u101 Z2732 101),Z3690⟩,⟨(R u90 (R u82 Z895 82) 90),(R u101 Z1935 101),Z2882,Z3876⟩,⟨(R u7 Z1143 7),Z2241,Z3241,(R u7 Z1143 7)⟩⟩,⟨⟨(R u90 (R u74 Z469 74) 90),Z1508,(R (R Z2563 u18 18) u58 58),Z3515⟩,⟨Z728,Z1726,Z2768,Z3750⟩,⟨Z945,Z2048,(R u57 Z2927 57),(R (R Z3977 u60 60) u124 124)⟩,⟨Z1183,(R u101 Z2320 101),Z3298,Z1183⟩⟩⟩,⟨⟨⟨(R Z164 u3 3),Z1223,Z2389,Z3341⟩,⟨Z529,Z1568,Z2651,Z3612⟩,⟨Z774,(R (R (R Z1814 u67 67) u97 97) u103 103),Z2802,Z3789⟩,⟨Z1023,(R Z2112 u97 97),(R u121 Z3039 121),(R (R Z4137 u60 60) u124 124)⟩⟩,⟨⟨(R u71 Z320 71),Z1358,(R u46 Z2437 46),Z3401⟩,⟨(R Z597 u92 92),Z1592,Z2692,Z3652⟩,⟨Z803,(R u101 Z1891 101),Z2836,Z3830⟩,⟨(R Z1099 u18 18),Z2220,(R (R Z3206 u94 94) u122 122),(R Z1099 u18 18)⟩⟩,⟨⟨(R u71 Z369 71),Z1411,(R u57 Z2497 57),Z3469⟩,⟨(R Z673 u10 10),(R Z1628 u64 64),(R u101 Z2742 101),Z3710⟩,⟨(R u82 Z903 82),(R Z1957 u110 110),Z2887,Z3881⟩,⟨Z1151,Z2256,Z3252,Z1151⟩⟩,⟨⟨(R u90 (R u74 Z478 74) 90),Z1515,(R Z2588 u122 122),Z3527⟩,⟨(R u71 Z740 71),Z1732,Z2773,Z3755⟩,⟨Z954,Z2053,(R u121 Z2936 121),Z3994⟩,⟨Z1193,(R u46 Z2333 46),Z3305,Z1193⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z1198,(R u46 Z2341 46),Z3318⟩,⟨Z494,Z1555,Z2618,Z3572⟩,⟨(R u71 Z749 71),Z1755,Z2786,Z3762⟩,⟨Z970,Z2064,(R (R u121 (R Z2945 u89 89) 121) u122 122),Z4005⟩⟩,⟨⟨Z259,Z1228,(R Z2406 u39 39),Z3373⟩,⟨(R Z541 u67 67),Z1580,Z2660,Z3617⟩,⟨Z782,Z1843,Z2808,Z3806⟩,⟨(R Z1049 u5 5),Z2170,(R u121 Z3137 121),Z4154⟩⟩,⟨⟨(R u7 Z335 7),Z1366,Z2471,Z3433⟩,⟨(R Z621 u5 5),Z1600,(R u37 Z2703 37),Z3661⟩,⟨(R Z833 u18 18),(R u37 Z1906 37),Z2850,Z3854⟩,⟨(R Z1126 u94 94),Z2225,Z3231,(R Z1126 u94 94)⟩⟩,⟨⟨(R Z410 u10 10),(R (R Z1494 u89 89) u94 94),(R u121 Z2519 121),Z3505⟩,⟨(R u7 Z710 7),Z1642,Z2757,Z3718⟩,⟨Z919,Z2028,Z2909,Z3940⟩,⟨(R u71 Z1169 71),(R Z2273 u124 124),Z3260,(R u71 Z1169 71)⟩⟩⟩,⟨⟨⟨Z155,Z1202,(R u46 Z2347 46),Z3324⟩,⟨Z500,Z1559,Z2643,Z3578⟩,⟨Z761,Z1765,Z2793,Z3776⟩,⟨Z980,(R u57 Z2080 57),(R u57 Z3012 57),Z4049⟩⟩,⟨⟨Z267,(R u57 Z1248 57),Z2415,Z3384⟩,⟨(R Z568 u10 10),Z1584,Z2674,Z3635⟩,⟨Z791,Z1865,Z2817,Z3823⟩,⟨Z1067,Z2193,(R u121 Z3144 121),(R (R Z4162 u60 60) u124 124)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z1389 u89 89) u92 92),(R Z2484 u110 110),Z3439⟩,⟨Z635,Z1604,(R u37 Z2719 37),Z3668⟩,⟨(R u65 Z849 65),(R u37 Z1912 37),Z2859,Z3873⟩,⟨(R u7 Z1137 7),Z2232,(R (R Z3235 u61 61) u64 64),(R u7 Z1137 7)⟩⟩,⟨⟨(R u65 Z424 65),Z1502,(R u121 Z2532 121),Z3510⟩,⟨(R u7 Z720 7),(R (R Z1658 u92 92) u94 94),Z2765,Z3724⟩,⟨Z932,(R Z2033 u39 39),(R u57 Z2921 57),Z3960⟩,⟨(R u71 Z1175 71),(R u37 Z2291 37),Z3292,(R u71 Z1175 71)⟩⟩⟩,⟨⟨⟨Z159,Z1215,Z2382,Z3337⟩,⟨Z512,Z1564,Z2647,Z3593⟩,⟨Z770,(R (R (R Z1791 u3 3) u33 33) u39 39),Z2797,Z3783⟩,⟨(R Z994 u18 18),(R u121 Z2102 121),(R u121 Z3036 121),(R (R Z4076 u60 60) u124 124)⟩⟩,⟨⟨(R u7 Z304 7),(R u57 Z1254 57),(R Z2432 u103 103),Z3390⟩,⟨(R Z572 u10 10),Z1589,Z2683,Z3647⟩,⟨Z800,(R u37 Z1876 37),(R Z2831 u39 39),Z3827⟩,⟨Z1092,Z2217,(R (R (R Z3180 u58 58) u61 61) u64 64),Z1092⟩⟩,⟨⟨(R u71 Z364 71),Z1399,Z2488,Z3452⟩,⟨Z652,Z1611,(R u101 Z2734 101),Z3696⟩,⟨(R u82 Z897 82),(R u101 Z1937 101),(R Z2883 u64 64),Z3877⟩,⟨(R u7 Z1145 7),Z2250,Z3245,(R u7 Z1145 7)⟩⟩,⟨⟨(R u90 (R u74 Z472 74) 90),Z1509,(R (R Z2565 u18 18) u58 58),Z3519⟩,⟨(R u71 Z733 71),Z1727,Z2769,Z3752⟩,⟨Z947,Z2050,(R u57 Z2928 57),Z3979⟩,⟨Z1184,(R u101 Z2322 101),Z3299,Z1184⟩⟩⟩,⟨⟨⟨Z185,Z1224,Z2392,Z3352⟩,⟨Z532,Z1569,Z2653,Z3613⟩,⟨Z775,(R (R (R Z1817 u67 67) u97 97) u103 103),Z2803,Z3791⟩,⟨Z1025,Z2117,(R u121 Z3040 121),(R (R Z4144 u60 60) u124 124)⟩⟩,⟨⟨(R u71 Z321 71),Z1362,Z2444,Z3405⟩,⟨Z599,Z1594,(R Z2695 u124 124),Z3653⟩,⟨Z804,(R u101 Z1892 101),Z2837,Z3832⟩,⟨Z1100,Z2221,(R (R (R Z3207 u94 94) u110 110) u122 122),Z1100⟩⟩,⟨⟨(R u71 Z370 71),Z1447,(R u57 Z2499 57),Z3477⟩,⟨(R u74 Z679 74),(R Z1629 u64 64),Z2748,Z3712⟩,⟨(R u90 (R u82 Z905 82) 90),Z2011,Z2888,Z3882⟩,⟨(R u71 Z1161 71),Z2260,Z3253,(R u71 Z1161 71)⟩⟩,⟨⟨(R u90 (R u74 Z482 74) 90),Z1516,Z2594,Z3528⟩,⟨(R u71 Z742 71),(R Z1734 u33 33),Z2780,Z3756⟩,⟨Z958,Z2054,(R u121 Z2937 121),Z3995⟩,⟨Z1194,(R u46 Z2335 46),Z3306,Z1194⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
