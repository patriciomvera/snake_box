import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s2480437 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 117660227125306) (lf 286739) (lf 286739)) (lf 101716168335497) (lf 14027432077) (lf 140203706269886)) (node (node (lf 3288473609) (lf 139652339056726) (lf 3288473609) (lf 3288473609)) (lf 26941055115281) (lf 12839366271999406669900) (lf 3408183)) (node (lf 828746454143238280) (lf 94905178124558541550665770) (lf 108203214782563847118798918) (lf 10200743943)) (node (lf 123705863905425) (lf 140200686117023) (lf 17114718383) (lf 100066832859176))) (node (node (node (lf 9463472261) (lf 138551351017536) (lf 9463472261) (lf 9463472261)) (lf 129204227498147) (lf 14027432081) (lf 3252619)) (node (lf 5570224147) (lf 106114751733905) (lf 139103053652125) (lf 3227975)) (node (lf 86322065875085) (lf 68723570860077) (lf 7047258185) (lf 14227767303)) (node (lf 55528088969221) (lf 11806492703664571285536) (lf 1007735) (lf 102266124582956))) (node (node (node (lf 1237127) (lf 17047249022) (lf 1237127) (lf 1237127)) (lf 130303739125925) (lf 5839151127) (lf 3178773)) (node (lf 99516339658901) (lf 11363464594523139899412) (lf 9371954918371161129118) (lf 3424613)) (node (lf 6375612447) (lf 139101174472861) (lf 16040943787) (lf 100065759117336)) (node (lf 125906229502117) (lf 1613893) (lf 974903) (lf 12080144436))) (node (node (node (lf 112710479126669) (lf 15301640271) (lf 112710479126669) (lf 112710479126669)) (lf 7449600047) (lf 794649) (lf 3457321)) (node (lf 118208171548823) (lf 101167352037526) (lf 123709823778976) (lf 3539315)) (node (lf 35736342700049) (lf 34638576148527) (lf 15906676941) (lf 12215091254)) (node (lf 6715398561535624495238) (lf 4899528713) (lf 14020102025499227553852) (lf 12214403126)))) (node (node (node (node (lf 1335429) (lf 138550948364346) (lf 1335429) (lf 1335429)) (lf 8560118009301034123428) (lf 14832738445) (lf 70927023841377)) (node (node (lf 14026940557) (lf 139653010145376) (lf 14026940557) (lf 14026940557)) (lf 97318524526761) (lf 139103053766869) (lf 3359035)) (node (lf 32437673615379) (lf 105015911211163) (lf 130857454854342) (lf 11275395112)) (node (lf 2886000675) (lf 140200551866543) (lf 9372022478413690945710) (lf 11274879016))) (node (node (node (lf 10000375941) (lf 1695939) (lf 10000375941) (lf 10000375941)) (lf 837765199746654370) (lf 5704933395) (lf 3350935)) (node (lf 84672462880915) (lf 3691421747) (lf 9298167940976408625308) (lf 3260747)) (node (lf 121506572181645) (lf 68723570810925) (lf 128108608659625) (lf 15033171975)) (node (lf 88255274378863047984037892) (lf 7121298999747529801888) (lf 1007667) (lf 11543371820))) (node (node (node (lf 22541666164741) (lf 14362001480) (lf 22541666164741) (lf 22541666164741)) (lf 8707655931444491223180) (lf 122060220711062) (lf 3195163)) (node (lf 99516339626117) (lf 1499191) (lf 6510338081) (lf 3408231)) (node (lf 10805829787) (lf 9298023808194401632412) (lf 68726792478765) (lf 10201137176)) (node (lf 1368103) (lf 117111747289221) (lf 7986798647) (lf 13893009460))) (node (node (node (lf 918820095555379332) (lf 17046683727) (lf 918820095555379332) (lf 918820095555379332)) (lf 11745452199) (lf 6241869851) (lf 3440941)) (node (lf 7896026205551422750854) (lf 101717107974313) (lf 1876069) (lf 3219847)) (node (lf 106113677910173) (lf 69823216705567) (lf 15906480301) (lf 1278024)) (node (lf 57727112241189) (lf 1679555) (lf 139104060407996) (lf 117659958689846)))) (node (node (node (node (lf 1335443) (lf 12885491776) (lf 1335443) (lf 1335443)) (lf 1400875) (lf 778319) (lf 70927023611969)) (node (node (lf 11879587985) (lf 138553901154406) (lf 11879587985) (lf 11879587985)) (lf 11879702697) (lf 139103322218709) (lf 3277119)) (node (lf 120409073885339) (lf 103366643761306) (lf 130857387475110) (lf 12080701492)) (node (lf 93469629776035) (lf 7084410014100092207262) (lf 15906709713) (lf 117659019165736))) (node (node (node (lf 13221666949) (lf 15033172035) (lf 13221666949) (lf 13221666949)) (lf 59926672416811) (lf 5704933397) (lf 3383707)) (node (lf 46732801155093) (lf 3959873587) (lf 123710025195735) (lf 3277149)) (node (lf 8117288054694580748428) (lf 103916399665325) (lf 7449976939) (lf 15435874311)) (node (lf 99517413499043) (lf 869299194036617376) (lf 2072789) (lf 123156845821996))) (node (node (node (lf 92918464454789) (lf 16912449608) (lf 92918464454789) (lf 92918464454789)) (lf 1433647) (lf 712789) (lf 3277089)) (node (lf 1237015) (lf 11437512784544503578646) (lf 123710025212065) (lf 3178861)) (node (lf 12819095707) (lf 35738356244527) (lf 68726792233005) (lf 117657945423896)) (node (lf 88859811084653856798556166) (lf 1026937276495052932) (lf 8523849851) (lf 125356405981236))) (node (node (node (lf 1302673) (lf 125358553464916) (lf 1302673) (lf 1302673)) (lf 16040452263) (lf 14832853147) (lf 3309873)) (node (lf 1677910025) (lf 101717107875993) (lf 13134568226422340206628) (lf 3441021)) (node (lf 123708011454623) (lf 106115691405495) (lf 69826438324327) (lf 14362574934)) (node (lf 10920940892388331929636) (lf 1794243) (lf 115457138711704186634616894) (lf 138550679928886)))) (node (node (node (node (lf 1409359877) (lf 117660629778496) (lf 1409359877) (lf 1409359877)) (lf 10994736874783114616866) (lf 1827023) (lf 8657838145)) (node (lf 1204243) (lf 11879686313) (lf 139103322218653) (lf 3440961)) (node (lf 981886983952621714) (lf 35738222026797) (lf 57731273498665) (lf 12885426183)) (node (lf 55528894275619) (lf 1581121) (lf 1071986469257216176) (lf 138549740404776))) (node (node (node (lf 188423) (lf 15435874371) (lf 188423) (lf 188423)) (lf 97318390292645) (lf 5704818709) (lf 3244303)) (node (lf 117108257235091) (lf 1482805) (lf 140202833862815) (lf 3490145)) (node (lf 8117414157133615890572) (lf 106115557138605) (lf 8255299691) (lf 10470227992)) (node (lf 125905692598437) (lf 680003) (lf 1745077) (lf 139649520484396))) (node (node (node (lf 756683911430455428) (lf 14362001487) (lf 756683911430455428) (lf 756683911430455428)) (lf 7449485359) (lf 794709) (lf 3309863)) (node (lf 84023517438318590189256710) (lf 105015642742935) (lf 1013431976714698912) (lf 3342703)) (node (lf 14966841503) (lf 35738356211743) (lf 15906726061) (lf 138548666662936)) (node (lf 127005338443943) (lf 963883583311200390) (lf 8523833403) (lf 102266795671606))) (node (node (node (lf 1695919) (lf 123159664394326) (lf 1695919) (lf 1695919)) (lf 26941189365801) (lf 68725987057755) (lf 3473717)) (node (lf 101715094446217) (lf 106115288604825) (lf 1062977070777794724) (lf 3383707)) (node (lf 106113677893777) (lf 106115691372719) (lf 17114718443) (lf 16912711804)) (node (lf 92919941079177) (lf 7315628109) (lf 140203773386943) (lf 12482838586))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 123157785346106) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 128105521160359) (lf 15906480325) (lf 140203706269886)) (node (node (lf 3288604689) (lf 125359358771296) (lf 3288604689) (lf 3288604689)) (lf 35737416605713) (lf 123709890978005) (lf 3424567)) (node (lf 828750302635278472) (lf 94905178124558541550665754) (lf 108203214782563847118798886) (lf 10201653272)) (node (lf 123708011454617) (lf 105015911309487) (lf 140203773485287) (lf 102265856147496))) (node (node (node (lf 10000343173) (lf 139650862661696) (lf 10000343173) (lf 10000343173)) (lf 129205167038635) (lf 15101206673) (lf 3285391)) (node (lf 10134659219) (lf 12953460905) (lf 9298167940976811344076) (lf 3162443)) (node (lf 121506572230805) (lf 35738221977645) (lf 7047258153) (lf 14228185172)) (node (lf 29140078338053) (lf 106115691421881) (lf 974947) (lf 105564659515436))) (node (node (node (lf 1368199) (lf 647240) (lf 1368199) (lf 1368199)) (lf 130303739076749) (lf 6376054807) (lf 3162391)) (node (lf 117108525703317) (lf 1387141674136010772) (lf 9371950412022486253726) (lf 3457381)) (node (lf 2080595991) (lf 103915996946589) (lf 130857723322538) (lf 102264782405656)) (node (lf 125905692565637) (lf 55530505183301) (lf 8523800679) (lf 13087703092))) (node (node (node (lf 112711552868493) (lf 15435874383) (lf 112711552868493) (lf 112711552868493)) (lf 11879702695) (lf 598041) (lf 3522857)) (node (lf 118209782161559) (lf 855785096552431766) (lf 6913040483) (lf 3252619)) (node (lf 53330676293649) (lf 34638576148511) (lf 15906676909) (lf 12483526714)) (node (lf 8486322024707295297670) (lf 4899512329) (lf 14020102025499227422780) (lf 12214460470)))) (node (node (node (node (lf 1597573) (lf 139650460008506) (lf 1597573) (lf 1597573)) (lf 8560081976655523119240) (lf 15906480269) (lf 70927023841345)) (node (node (lf 10805715081) (lf 126459138850916) (lf 10805715081) (lf 10805715081)) (lf 106114751783085) (lf 121510733455517) (lf 3391803)) (node (lf 1270064574955216914) (lf 104466222637226) (lf 130857454854310) (lf 11543085063)) (node (lf 11208532131) (lf 140200551866527) (lf 16040960209) (lf 11274936360))) (node (node (node (lf 11074117765) (lf 14227767363) (lf 11074117765) (lf 11074117765)) (lf 1053937981860438178) (lf 102157552558725185994768402) (lf 3449251)) (node (lf 1220629) (lf 3959857203) (lf 1826911) (lf 3342667)) (node (lf 121508719730837) (lf 106115557187765) (lf 15638257833) (lf 15033491552)) (node (lf 95119098552483) (lf 869299194305118384) (lf 811059) (lf 13892943916))) (node (node (node (lf 40134926082057) (lf 15033172040) (lf 40134926082057) (lf 40134926082057)) (lf 8707709976289488486540) (lf 14899929238) (lf 3277083)) (node (lf 117108525670533) (lf 34638307680295) (lf 6510321697) (lf 3424615)) (node (lf 10805829783) (lf 9298010295745849426076) (lf 68726792429645) (lf 10201194520)) (node (lf 30239724216359) (lf 1026937276964839618) (lf 7986667575) (lf 116560312827956))) (node (node (node (lf 918828891648401540) (lf 17047347326) (lf 918828891648401540) (lf 918828891648401540)) (lf 12819226795) (lf 6376087579) (lf 3178801)) (node (lf 1253401) (lf 101717107974297) (lf 59930430972003) (lf 3375485)) (node (lf 123705863954589) (lf 69823216672815) (lf 139104127393965) (lf 1278031)) (node (lf 57727649128487) (lf 1794253) (lf 2089087) (lf 123157516910646)))) (node (node (node (node (lf 1597587) (lf 12885549120) (lf 1597587) (lf 1597587)) (lf 32438747504683) (lf 909391) (lf 8658067553)) (node (node (lf 14027071633) (lf 139653412798566) (lf 14027071633) (lf 14027071633)) (lf 12953460911) (lf 123709890928797) (lf 3350935)) (node (lf 120409073868947) (lf 104466155389082) (lf 1908841) (lf 12214255623)) (node (lf 1351717) (lf 9371810785588751483038) (lf 15638077617) (lf 123156577386536))) (node (node (node (lf 13221798021) (lf 15033983072) (lf 13221798021) (lf 13221798021)) (lf 59926403964965) (lf 51132995624981) (lf 3227913)) (node (lf 10182981044251920580612) (lf 3691405347) (lf 140202833862875) (lf 3211615)) (node (lf 8117414157133615939732) (lf 103916399665309) (lf 7315742819) (lf 15436144742)) (node (lf 125905692565667) (lf 869298094524989600) (lf 2072757) (lf 125355869110316))) (node (node (node (lf 92919001325701) (lf 17046683720) (lf 92919001325701) (lf 92919001325701)) (lf 3288719403) (lf 794711) (lf 3293473)) (node (lf 30238247673875) (lf 11437512780695877238806) (lf 123710025113761) (lf 3211631)) (node (lf 14966579355) (lf 35738356244511) (lf 13429720636300764741676) (lf 123155503644696)) (node (lf 100616656707747) (lf 1630279) (lf 8389615723) (lf 126455917625396))) (node (node (node (lf 1433745) (lf 126458065109076) (lf 1433745) (lf 1433745)) (lf 16040583343) (lf 14967070875) (lf 3375413)) (node (lf 2214797333) (lf 106115288703145) (lf 13134550210374361710628) (lf 3473789)) (node (lf 88521223381137) (lf 106115691405487) (lf 13503516619794991923246) (lf 15033663584)) (node (lf 10920940888539839889416) (lf 1925339) (lf 115457138711704186097745982) (lf 139650191573046)))) (node (node (node (node (lf 2483200005) (lf 123158187999296) (lf 2483200005) (lf 2483200005)) (lf 102816082665643) (lf 1958095) (lf 3162371)) (node (lf 1543675923) (lf 106114751766673) (lf 139103053717709) (lf 3522881)) (node (lf 88521223397525) (lf 68723839311931) (lf 7047274569) (lf 12886007872)) (node (lf 29140078370853) (lf 35738356162593) (lf 130857723101360) (lf 139649252048936))) (node (node (node (lf 319495) (lf 15436636262) (lf 319495) (lf 319495)) (lf 97318390292621) (lf 14832803989) (lf 3260687)) (node (lf 99516339626131) (lf 1387141674136125476) (lf 140202699612375) (lf 3514795)) (node (lf 2214846491) (lf 106115557138589) (lf 7449960491) (lf 92369177608216)) (node (lf 99517145063557) (lf 811075) (lf 1040503) (lf 100067638165556))) (node (node (node (lf 86321394720901) (lf 14362992726) (lf 86321394720901) (lf 86321394720901)) (lf 7449468971) (lf 696393) (lf 3326247)) (node (lf 100615582834835) (lf 855785096552431766) (lf 123709958095008) (lf 3482023)) (node (lf 8191210140627843104918) (lf 69823350956087) (lf 130307900350637) (lf 139648178307096)) (node (lf 127005875314855) (lf 1035941177349128326) (lf 2072701) (lf 105565330604086))) (node (node (node (lf 927837191354318982) (lf 125358687682646) (lf 927837191354318982) (lf 927837191354318982)) (lf 35737416622125) (lf 68725718605909) (lf 3506485)) (node (lf 6789122479188201341064) (lf 833265998702641304) (lf 1892455) (lf 3408255)) (node (lf 123705863938193) (lf 106115691372703) (lf 16040943791) (lf 17046929534)) (node (lf 128104447402149) (lf 14027432133) (lf 17114710238) (lf 12482895930))))) (node (node (node (node (node (lf 1106053) (lf 125356808634426) (lf 1106053) (lf 1106053)) (lf 97318121808009) (lf 13758931085) (lf 140203706269886)) (node (node (lf 9731940489) (lf 126458870415456) (lf 9731940489) (lf 9731940489)) (lf 35737416572945) (lf 139103322218715) (lf 3473719)) (node (lf 828750302635262088) (lf 94905178124558541550600218) (lf 108203214755541699262988326) (lf 1278087)) (node (lf 123708011454609) (lf 105015911309471) (lf 140203773485231) (lf 105564391079976))) (node (node (node (lf 11074084997) (lf 589891) (lf 11074084997) (lf 11074084997)) (lf 129205167055019) (lf 1008921229322190992) (lf 3293443)) (node (lf 10403094675) (lf 11879653521) (lf 9298167940976811344028) (lf 3195211)) (node (lf 121506572230797) (lf 68723839311925) (lf 7047028777) (lf 14362001415)) (node (lf 55528894341157) (lf 106115691421873) (lf 974899) (lf 13087637548))) (node (node (node (lf 1630343) (lf 1695816) (lf 1630343) (lf 1630343)) (lf 6936768500368374268044) (lf 122609976533143) (lf 3227927)) (node (lf 99516071190661) (lf 12685058213) (lf 1843297) (lf 3539301)) (node (lf 6375596059) (lf 139100905906333) (lf 1941613) (lf 105563317338136)) (node (lf 8412526037914533249156) (lf 55531042054213) (lf 8523800631) (lf 12080185396))) (node (node (node (lf 95118293049477) (lf 16912449615) (lf 95118293049477) (lf 95118293049477)) (lf 12819243183) (lf 1794139) (lf 3195179)) (node (lf 118209782145171) (lf 104465886920854) (lf 7181492323) (lf 3449251)) (node (lf 10625756950164884619280) (lf 69823216705591) (lf 16980484301) (lf 12886179904)) (node (lf 1384489) (lf 876635) (lf 14020088513050138345532) (lf 13893025846)))) (node (node (node (node (lf 1204359) (lf 12885450816) (lf 1204359) (lf 1204359)) (lf 8560118009301034123400) (lf 8707854109071898083468) (lf 8658083937)) (node (node (lf 11879456905) (lf 138553766936676) (lf 11879456905) (lf 11879456905)) (lf 11879702701) (lf 139103053766813) (lf 3440955)) (node (lf 102815008792731) (lf 104466222637210) (lf 1071984270166769830) (lf 11543830572)) (node (lf 11476967587) (lf 140200551833775) (lf 16040927441) (lf 13892911144))) (node (node (node (lf 13221601413) (lf 14228676692) (lf 13221601413) (lf 13221601413)) (lf 1053944579064422562) (lf 1744981) (lf 3482023)) (node (lf 46732801122323) (lf 3557187619) (lf 105784551419033653416149022) (lf 3195219)) (node (lf 121508719730829) (lf 106115557187757) (lf 15638241449) (lf 15301640199)) (node (lf 99517145063587) (lf 869299194305118368) (lf 13651140118577370775602) (lf 116559775957036))) (node (node (node (lf 79791760533807327459983364) (lf 15301640264) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 8707709974640019669132) (lf 14430027926) (lf 3326235)) (node (lf 117110136348821) (lf 11437260579116744491030) (lf 106390194929471084095471648) (lf 3457383)) (node (lf 12819112095) (lf 1564735) (lf 68726792429613) (lf 13892780056)) (node (lf 56628540153895) (lf 954875284410613892) (lf 1056873) (lf 117659824472116))) (node (node (node (lf 385055) (lf 117661971955796) (lf 385055) (lf 385055)) (lf 16040452267) (lf 6107586587) (lf 3244337)) (node (lf 1677910037) (lf 106115288719529) (lf 57731139264549) (lf 3391869)) (node (lf 106113677910169) (lf 69823216672799) (lf 9298226494919463764140) (lf 1695900)) (node (lf 57727649128485) (lf 1925325) (lf 115457138711704186634747998) (lf 125356540198966)))) (node (node (node (node (lf 1597603) (lf 13893107776) (lf 1597603) (lf 1597603)) (lf 32438613270563) (lf 1712335) (lf 8658067521)) (node (node (lf 14027202705) (lf 139654889193596) (lf 14027202705) (lf 14027202705)) (lf 106114751766697) (lf 139103322218701) (lf 3375425)) (node (lf 981871590655615122) (lf 1548349) (lf 7047274597) (lf 12214919222)) (node (lf 55528088969251) (lf 9371810785588483047582) (lf 130857723298000) (lf 125355600674856))) (node (node (node (lf 7231862348606289805445) (lf 15301640259) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 59926672416805) (lf 6241820741) (lf 3162383)) (node (lf 86321931657363) (lf 3691405331) (lf 140202833862871) (lf 3293535)) (node (lf 8117414157133615939724) (lf 103916399599773) (lf 7315742763) (lf 16912539772)) (node (lf 99517413531813) (lf 565315) (lf 1876181) (lf 126455380754476))) (node (node (node (lf 92919001391241) (lf 14227767375) (lf 92919001391241) (lf 92919001391241)) (lf 3288719399) (lf 712777) (lf 3178789)) (node (lf 30238650343447) (lf 11437512784544503480342) (lf 123709890896033) (lf 3285391)) (node (lf 12819095703) (lf 69823350956091) (lf 15906726117) (lf 125354526933016)) (node (lf 127004935774371) (lf 56630687899719) (lf 8389615707) (lf 138550545711156))) (node (node (node (lf 1695889) (lf 138552693194836) (lf 1695889) (lf 1695889)) (lf 8781505959783715651750) (lf 122060556427418) (lf 3391797)) (node (lf 88520954929289) (lf 106115288703129) (lf 13134568224772871192612) (lf 3539325)) (node (lf 106113677893785) (lf 106115691405471) (lf 13503584176538449985582) (lf 15302099044)) (node (lf 10920940892388331913224) (lf 1053962173398220994) (lf 115457138711701987074490430) (lf 105565599039546)))) (node (node (node (node (lf 4630683653) (lf 125357211287616) (lf 4630683653) (lf 4630683653)) (lf 129204361732267) (lf 1712209) (lf 3195139)) (node (lf 1812111379) (lf 12953460909) (lf 121510330736797) (lf 3547567)) (node (lf 88521223397517) (lf 33539064504365) (lf 7047274537) (lf 589831)) (node (lf 55528357437477) (lf 11806492703664705601584) (lf 130857454665904) (lf 98967589650476))) (node (node (node (lf 581639) (lf 16912449603) (lf 581639) (lf 581639)) (lf 103915460059301) (lf 120960574849172) (lf 3293455)) (node (lf 117108525670547) (lf 1387141674136125460) (lf 140202699579551) (lf 3375461)) (node (lf 2214846487) (lf 106115557073053) (lf 16040960235) (lf 94568200896536)) (node (lf 125905424130181) (lf 1614019) (lf 974951) (lf 102266661453876))) (node (node (node (lf 95117487743109) (lf 15033172047) (lf 95117487743109) (lf 95117487743109)) (lf 4228243495) (lf 696345) (lf 3375401)) (node (lf 118207768879251) (lf 104465954168998) (lf 1013431976714698912) (lf 3359091)) (node (lf 35736342749209) (lf 69823350956079) (lf 139104127639725) (lf 11275567144)) (node (lf 127005875298467) (lf 4899528773) (lf 70926889607261) (lf 12214362166))) (node (node (node (lf 1187857) (lf 126458199326806) (lf 1187857) (lf 1187857)) (lf 35737416622121) (lf 68725987057749) (lf 3522869)) (node (lf 720660063086346376) (lf 864792845495894168) (lf 61029942616103) (lf 3441023)) (node (lf 123708011454621) (lf 140200686117047) (lf 17114718439) (lf 94569274638376)) (node (lf 97318121824393) (lf 14832771277) (lf 17114710206) (lf 13893058618))))) (node (node (node (node (node (lf 1204357) (lf 126456320278586) (lf 1204357) (lf 1204357)) (lf 6789194545579406164104) (lf 15906611405) (lf 8658083965)) (node (node (lf 10805715085) (lf 138553498501216) (lf 10805715085) (lf 10805715085)) (lf 11215841098488869093392) (lf 123709890977949) (lf 3522871)) (node (lf 1269787) (lf 105016045559979) (lf 108203214782563847118569510) (lf 11274616839)) (node (lf 2617548835) (lf 140200551866551) (lf 140203773452463) (lf 11274838056))) (node (node (node (lf 13221568645) (lf 1597512) (lf 13221568645) (lf 13221568645)) (lf 129205167022243) (lf 5839167571) (lf 3326211)) (node (lf 10403111059) (lf 12953460881) (lf 9298154428528259072156) (lf 3244363)) (node (lf 121508719730843) (lf 68723839311917) (lf 15638257893) (lf 14362402902)) (node (lf 55528894275589) (lf 106115691389105) (lf 1007715) (lf 11543314476))) (node (node (node (lf 1122313) (lf 14227767368) (lf 1122313) (lf 1122313)) (lf 8707709976289488486564) (lf 14899929286) (lf 3162395)) (node (lf 117110136316053) (lf 846777897163456660) (lf 6510338141) (lf 3359079)) (node (lf 4228112407) (lf 9298023808194401697964) (lf 68726792478821) (lf 13087473688)) (node (lf 8412526040113556504708) (lf 55530236715013) (lf 7986798679) (lf 12080242740))) (node (node (node (lf 112711552966797) (lf 16913129596) (lf 112711552966797) (lf 112711552966797)) (lf 16040468655) (lf 6376104027) (lf 3309867)) (node (lf 6715326495144419672198) (lf 106115288719541) (lf 6913024035) (lf 3187075)) (node (lf 88521357631641) (lf 69823216705583) (lf 16980484269) (lf 1597596)) (node (lf 26940786663461) (lf 12175328519692063703106) (lf 14020102025498287898684) (lf 116560447045686)))) (node (node (node (node (lf 1335431) (lf 13087801408) (lf 1335431) (lf 1335431)) (lf 8560118009301034107016) (lf 647239) (lf 8658083905)) (node (node (lf 14026940553) (lf 139653278580836) (lf 14026940553) (lf 14026940553)) (lf 106114751783081) (lf 123709890928845) (lf 3522875)) (node (lf 102814874558611) (lf 855787295844155546) (lf 127558852591782) (lf 12080021511)) (node (lf 11476983971) (lf 140200551833759) (lf 16040730801) (lf 116559507521576))) (node (node (node (lf 11074183301) (lf 14362894422) (lf 11074183301) (lf 11074183301)) (lf 1417261) (lf 6241820755) (lf 3547567)) (node (lf 29138736029701) (lf 3557187603) (lf 105785658223678075989245982) (lf 3178845)) (node (lf 6936696433977169445004) (lf 106115557187741) (lf 128108541542568) (lf 15301927012)) (node (lf 125905424130211) (lf 869299194305052832) (lf 2072805) (lf 117659287601196))) (node (node (node (lf 84122371432581) (lf 15435874376) (lf 84122371432581) (lf 84122371432581)) (lf 8707709976289488437388) (lf 122060220711062) (lf 3178785)) (node (lf 7822230220957683957892) (lf 11437512784544503578662) (lf 123710025212113) (lf 3539303)) (node (lf 10671579287) (lf 35738356244535) (lf 59930162339885) (lf 116558433779736)) (node (lf 56628540203047) (lf 1026932878448541828) (lf 8590901352) (lf 123157382692916))) (node (node (node (lf 9961593105864873607174) (lf 123159530176596) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12819226791) (lf 14967087323) (lf 3260721)) (node (lf 2214797335) (lf 106115288719513) (lf 59930430971941) (lf 3416479)) (node (lf 123705863954585) (lf 96114251527134608856825886) (lf 1957999) (lf 14228357204)) (node (lf 10920688686960707141640) (lf 1925327) (lf 115457138711704186634747966) (lf 126456051843126)))) (node (node (node (node (lf 873787397950718084) (lf 116561118134336) (lf 873787397950718084) (lf 873787397950718084)) (lf 58827831877675) (lf 1695943) (lf 70926889394241)) (node (lf 7674638256168252833928) (lf 97318390276241) (lf 123709890863261) (lf 3408193)) (node (lf 981886983952629915) (lf 35738222026805) (lf 57731273498697) (lf 12483354682)) (node (lf 29140078338083) (lf 9371806279240076607646) (lf 130857723297968) (lf 126455112319016))) (node (node (node (lf 73735) (lf 15302418532) (lf 73735) (lf 73735)) (lf 90673421238059478307651620) (lf 6241820693) (lf 3211535)) (node (lf 99516071190675) (lf 3959840787) (lf 123710025162911) (lf 3318163)) (node (lf 8117414155484147122316) (lf 139100906021021) (lf 7449960547) (lf 17046757502)) (node (lf 95119098552453) (lf 581699) (lf 1876149) (lf 138550008840236))) (node (node (node (lf 684626317392527492) (lf 14228774996) (lf 684626317392527492) (lf 684626317392527492)) (lf 4228259887) (lf 712729) (lf 3227943)) (node (lf 47832447000599) (lf 105015777091735) (lf 123709958095056) (lf 3309935)) (node (lf 14966579351) (lf 35738356211759) (lf 16980484331) (lf 126454038577176)) (node (lf 100617059377319) (lf 98530627489893313900199942) (lf 8389615675) (lf 139650057355316))) (node (node (node (lf 1433759) (lf 139652204838996) (lf 1433759) (lf 1433759)) (lf 1450033) (lf 1810525) (lf 3424565)) (node (lf 88520954912905) (lf 101716973658265) (lf 13134568226422339960868) (lf 3359103)) (node (lf 123705863938201) (lf 140200686117051) (lf 16040943847) (lf 15436316774)) (node (lf 97318121824421) (lf 6241755205) (lf 115457101795695841518534718) (lf 13087752250)))) (node (node (node (node (lf 4630814725) (lf 126456722931776) (lf 4630814725) (lf 4630814725)) (lf 102815948431523) (lf 15101206733) (lf 3227907)) (node (lf 1812127763) (lf 11879686289) (lf 139103053717661) (lf 3211591)) (node (lf 121506840682651) (lf 68723570860085) (lf 57731273269289) (lf 1105992)) (node (lf 55528894308389) (lf 11806492703664705601568) (lf 129757943038128) (lf 100067101294636))) (node (node (node (lf 1122439) (lf 16913031292) (lf 1122439) (lf 1122439)) (lf 95119232770189) (lf 1761367) (lf 3326223)) (node (lf 86321931657349) (lf 1387137825643986964) (lf 8265145767599913156766) (lf 3391845)) (node (lf 4228128799) (lf 139101174472877) (lf 15906726059) (lf 98966247473176)) (node (lf 99517413499013) (lf 1630403) (lf 974935) (lf 105565196386356))) (node (node (node (lf 95118293082253) (lf 15034081376) (lf 95118293082253) (lf 95118293082253)) (lf 7449468967) (lf 794697) (lf 3408169)) (node (lf 100615985504407) (lf 104465954168982) (lf 123709957996704) (lf 3391859)) (node (lf 53330676293663) (lf 69823350956063) (lf 16980484325) (lf 11544002604)) (node (lf 127005875364007) (lf 40136939708425) (lf 70926889492541) (lf 13087719478))) (node (node (node (lf 2214731785) (lf 138552827412566) (lf 2214731785) (lf 2214731785)) (lf 35737416605737) (lf 68725718556749) (lf 3359031)) (node (lf 828750302635278484) (lf 1531963) (lf 61029808365607) (lf 3539327)) (node (lf 106113677861009) (lf 140200686117039) (lf 16040911023) (lf 98967321215016)) (node (lf 128104984289447) (lf 15906513101) (lf 17114579134) (lf 116560715481146))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x114c44bc45f1091 0x21e422a884a9133 0x83244ec8991137 0xeba44fc52b03b6) (w 0x92a450c33d02fa 0x19aa451c3350612 0x1bc14386350dce 0x229637786748cd7)) (q (w 0x2044453c6150b9d 0x22ae211807a9153 0x184c408884b0702 0x22b638f88450c2a) (w 0x137a457c5150b9d 0x18a431348b1830a 0x175c2f046278006 0x22ce31586768c53))) (q (q (w 0x834107818b03c5 0x22de21188b0916b 0x1a9a253c3f3094d 0xc1f3861f0dc6) (w 0x121424a83f49173 0x1a6e317869a9177 0x1b0a45ec2a90579 0x230633c88bf8db6)) (q (w 0x187e00186210c3d 0x1a54310c6f90cfd 0x1b1e37c86c69187 0x13c428188c58d7a) (w 0x1724271819d039a 0x232617983aa918f 0xf6c22884471091 0x211c38f8845104e)))) (q (q (q (w 0x232e2fd857d0b62 0x1854466c5bd0b9d 0x23461be8811119f 0x1a5c376c6ef0dd9) (w 0x120c24783f491a7 0x92c0c6822c91ab 0xaac15e48d7849e 0x236e45986f091b3)) (q (w 0x17fa46ec19f0575 0x17ec2be884f11a2 0x22d2468c8cb10a2 0xe04151807b00aa) (w 0x1f842e488a8916b 0x22d617c88b49153 0x184c45684df1095 0x61442548ad8b9e))) (q (q (w 0x1ec2e788ad0c26 0x21142ff88a90702 0x213c2e485810e3e 0x23443f085fb0afa) (w 0x822454c8cb10a2 0x1ea456c2a305f2 0x1d22465c171030a 0x69415d48d180aa)) (q (w 0xaea470c32911bf 0x17c12748e38336 0x239e296884c91cb 0x16b2474c10d0619) (w 0x147442748eb8dba 0x23be0c0807a91db 0x211c478c4511091 0xf6c2da844711e7))))) (q (q (q (q (w 0x213438f8845104e 0x17ec2be884f0a2a 0x18bc33e48a99152 0x23de22b884891eb) (w 0x23e624b848707e9 0x1a0a47dc1cd0a05 0x23fe37e88fd8dca 0x39e0a780a701cd)) (q (w 0x1bda480c5290a15 0x18bc34349038df2 0x1a1e37286ca8c5f 0xe8235cc6bb0d71) (w 0x1ba435246bb91a6 0x1b2e03783e70c6e 0x452482c3650be1 0x188432e490782a6))) (q (q (w 0x190e37386429213 0x242e2d985b910e9 0x243617a82f70f09 0x165a473c8e70f11) (w 0x1b94360490f8546 0x20b641680168d83 0x1454488c6190b9d 0x245645286969227)) (q (w 0x245e14c82a30f45 0x71a48cc3770619 0x71e107820d0316 0x1ea35fc6ef0d7d) (w 0x18b433c491b851e 0xa3c0eb820c923b 0x24861bc82da923f 0x994491c14d00f5)))) (q (q (q (w 0x249e0eb8920924b 0x1a2494c37500f5 0x1a612282470816 0x17f2495c8c109e5) (w 0x1454279492d86fa 0xaa415f492f89c6 0x24ce0e982e09263 0x178a49ac6db0de5)) (q (w 0x15342f049378bae 0x15f42fe49398ba2 0x24f61c782de9277 0x1ea49fc5c10b9d) (w 0xc943db494184d6 0xc943ac49438646 0x8340c5820e928b 0xdfc1c0807a8317))) (q (q (w 0x18c437b85f0928f 0x25261c382de8c63 0xc34188814d1281 0x252e28985ce9283) (w 0xc42494c3731251 0xe2c03d494d843e 0xc743cf494f8712 0xe0c18549518fb2)) (q (w 0x2556198830c92a7 0x8324abc6a507cd 0x86c4a9495984de 0x4341c2830c92a7) (w 0x254e4a9807b12b7 0xb424aec5a90bc5 0x16724afc5c506ca 0xaea4b0c5810522)))))) (q (q (q (q (q (w 0x258e27988c19182 0x25962d285a90be1 0x17ca4b3c5d90601 0x1bc22f9c5f50b42) (w 0x17442f045f58dca 0x25ae27184f092d3 0x25b615583170575 0x1ea4b7c45f0ed1)) (q (w 0x1da24b8c09104ce 0x38c225497388c6 0x25ce4b9873912eb 0x1ea4bbc42309bd) (w 0x17fc2c08381116e 0x22de3b687050bf6 0x136c26b814d1155 0x17fc2c085791176))) (q (q (w 0x1d9430a87790bf6 0x1db43b38705116e 0x25bc3b948ab896a 0x1ea455c8ab116f) (w 0x1da245dc2a70526 0x173c455877108aa 0x116c2d8876e9157 0x1dec30387790ed2)) (q (w 0x25ca455c5cf1156 0x1dc42dd877b096a 0x22ac2e087610b7e 0x76c28548ab916e) (w 0x76c28748b78afa 0xfd425884d692e7 0x25ee148807a92f3 0x19ca4bec6210dd5)))) (q (q (q (w 0xe724bfc6f70df2 0x64c15d498186b6 0x26160c184e09307 0x1ea4c3c4b30bf5) (w 0x155c2ca498981be 0x12e4301498b8af2 0x158446a8978931b 0x25e62ce859f0aee)) (q (w 0x1ec25b80e10895 0x25e41528291131f 0x118c3b787710e72 0x1d9c382845b08aa) (w 0x12d42fd49798eda 0x1dcc28989789323 0x1dd4292875d12de 0x1da428d87770a42))) (q (q (w 0x12d41ec47759156 0x25e62be85090bf6 0x1ec258816f09b5 0x15dc2bf83f511aa) (w 0x142c0ec898e91ab 0x1dbc3b8873911aa 0x108c22d845508c6 0x1d9c3828775083e)) (q (w 0x25bc3b985130eda 0x146c3bb85250eba 0x5a3aec8ab0ed2 0x19020d9c1c30366) (w 0xc059861b0dce 0x18ec36a86908167 0xa8417c83b08c83 0x11c408a469182fe))))) (q (q (q (q (w 0x14fc1fa4775814a 0xca415d48ab880e 0x73428f81f291ab 0x263e0e681f092df) (w 0x169c2f049938a32 0xb4a4cbc4f1132b 0xe724ccc0390076 0x175c1a785e111a6)) (q (w 0x267629482089337 0x267e2e481cd059d 0x23ba4d0c0e305c1 0xaac47148ef82de) (w 0x169c27849a3863a 0x18b437886c30bca 0x18ae33b86790c56 0x8b24d2c14f0231))) (q (q (w 0x93a4d3c269031e 0x188c35449a980ce 0xe72311c6b107ce 0x3d410343198632) (w 0x1ac6151859e8d53 0x214a495c92b12d9 0xbc416f49ab88b6 0xd142f449ad81c6)) (q (w 0x26c62de8892935f 0x11324d2c0a71349 0x84418049b381c6 0x1a9e35383e6936b) (w 0xb824dbc5c10fe5 0x76c16e49b981ca 0x18b631686609377 0x214a4dec1530231)))) (q (q (q (w 0x270644489bf88be 0x1ba4e1c4610eb5 0x118c3ad49c58c6e 0x30c3bd49c790a6) (w 0x1b0a4e5c8771393 0xa2c03d46c3926a 0xf5428249358536 0x35c2e582d087ab)) (q (w 0x172e48e866081af 0x24c2330c31f11b1 0xc6c4cd48d9833e 0x24c615488d4923b) (w 0x139e27284e71171 0x1794361c6c309e1 0x5a4cdc5a90b56 0xb1a4e6c0bf016a))) (q (q (w 0xc6c31449cf8676 0x24de18f893693a3 0xb8416f826f1245 0xb7c10082e49247) (w 0x275615482d293a7 0xf9a4ebc1c905c9 0xc9441149d98d56 0x277617982c693b7)) (q (w 0x22c01180f700ad 0x3de176892680af 0x18ca493c57d0a11 0x186c00146338dc6) (w 0x5cc09c461b8dce 0xc7c16049df80be 0xb6410642c18556 0x7642bf850a93c3))))))) (q (q (q (q (q (q (w 0x27962a0822a93c7 0x279e06884ab0895 0x17d633b85f50bc5 0x22124f4c2a30761) (w 0xa8c2be87930a3a 0x27ae289859f0b2a 0xb7a4f6c45b1095 0x75c03d89ef81be)) (q (w 0xdf434889f185ba 0xfac25249f385f2 0x5d44f444a58952 0xbe42ed842d094a) (w 0x179411989308953 0x1a3437886730602 0x1a0c33f86e50df2 0x4ac07d80d105a2))) (q (q (w 0x175c15080550766 0xdfc1c0880300f6 0xaa4254834d06ee 0xbe44f987eb0b82) (w 0x217c395832908ee 0x176c21684a502ea 0x1a0e293850a8953 0x153444189f38afa)) (q (w 0x267c2f281c9110a 0x1b9433f86f1059e 0x170433986770df2 0x1fac15885d71346) (w 0xd341bb837d1006 0x27cc44249f58652 0xb3c4cf81c913e7 0x180c0ab80fe93ef)))) (q (q (q (w 0x27ac4c7888493f3 0x263e13b858f0afa 0x27e24fdc45110f1 0x1cac1d888bb131e) (w 0x11c0f749f990be 0xb7406f81c901f6 0x151445d89f90fd6 0x1b9432f86f10bca)) (q (w 0x268c33a86770dde 0xcbc09588030bae 0xca41d883ad04ee 0x12940ba885f0e56) (w 0x27d40cd85db085a 0x27e623b84a90f26 0x27ac4fec3fd0849 0x27fe13b885f03e2))) (q (q (w 0x7240e686831109 0x27ca341c98f13fe 0x27ea4c7c1c9039a 0x1a0c1d749f3897a) (w 0x1c44f9815b024e 0x34421684a502ea 0x1704154898f05a6 0x16044fe859a824f)) (q (w 0x11c0f9415b80f6 0x128c1fe809713d6 0x1a4c35583e708ca 0x56c03e806f0c7e) (w 0xcbc096880306c2 0x152409388bb075e 0x20c439485450aa2 0x5d442f872b10ba))))) (q (q (q (q (w 0x27d42ed842d094a 0x19d4377865f08ee 0x27dc4c782d3028e 0x19cc37c867f0b82) (w 0x1fac154819b1262 0x12a43c989f905de 0x434108830e808f 0xebc13b88bb046e)) (q (w 0x17942eb8803065e 0x220a093c85f0e56 0xca4093854d008e 0x176c21684a502ea) (w 0x19a4378847713ea 0x1fac49886770dca 0x1e4c0cd89f905de 0x117440d87530952))) (q (q (w 0x3740de8016808f 0x15407d820f0316 0x10542ce41278542 0xf64493415b8836) (w 0xdfc03d88b5024e 0xbe41d8838106fa 0x49e151852d02b6 0x56e020803f01f5)) (q (w 0xa8c1d9812b024e 0x1164023412785f2 0x8de22d8810808f 0x56a253c3ed094d) (w 0xe041a5807b0256 0xec41d9837706fe 0x121c39c415b85f2 0x251c300857907ea)))) (q (q (q (w 0x133c0ad87470e06 0x105421184d5083e 0x12a615185db0572 0x160426ac8cb09bd) (w 0x22ac13a46018c06 0x16044b0859b0406 0x11bc25c83b100f6 0x80e151860109a2)) (q (w 0x9d625a84510ea1 0x1c0c3a388b10405 0xdfc26a42038e9a 0x1c0c3a682750406) (w 0x25a101c22f0952 0x49c2b6427580aa 0x106c1f788290b36 0x125c096827502b6))) (q (q (w 0xec41d983770696 0x12a4101818305f2 0x176c15c82370546 0x49e023845d045e) (w 0x12d425c872700f5 0x56e22884df0832 0x1ec020803f0205 0x80e26f84190972)) (q (w 0xfbe1c6838f00f5 0x1ce2254c2a11235 0x17f42bc83f5092e 0x17fc3a6874708de) (w 0x11c22e874506fa 0xc4c004822a89a3 0xd2c2538775019e 0x414081812b0146)))))) (q (q (q (q (q (w 0x12e41338203011a 0xec42ff85fd099e 0xdf41778183075a 0x8bc21685db0572) (w 0x23602384d1046e 0x28e38485250e3d 0x28c45d89471319 0x33e289859d054e)) (q (w 0x33c3c685251089 0x28c4a38602819f 0x33c20a8423099e 0x33e47687888147) (w 0x28e051857d08b6 0x1e5a101c5250e91 0x33e06785250a36 0x111a133c45b0f11))) (q (q (w 0x11444248313896a 0x211438f882707b6 0xaa447144a788b6 0x13563c487e109a3) (w 0x10c1df841712f1 0x15f4293850b124e 0x6940cd87948c03 0x21342a6862a8c7f)) (q (w 0x19a6194893108b6 0x19d64cd862b0575 0x18fc33487ed0a9a 0x28c23b84a70c02) (w 0xcbc3b040a38652 0x23409380a2894f 0x1ea023c047046e 0x26c2046c37b06f2)))) (q (q (q (w 0x11bc22340a38b76 0xd342b785ee824f 0x5d40c184a48c03 0x17d62e885f4894b) (w 0x1ec096842304e9 0xdc41bc837b0696 0x26aa096c2a30306 0x72410442758c0e)) (q (w 0x173c16781930a26 0xd343f082a91262 0xbe41d983b1025a 0x1d2438f884b094a) (w 0xa8c22d8459108a 0x8bc21685db0572 0x1bac37c867f0b76 0x178c37a869d0cfa))) (q (q (w 0x4b623b83290ba2 0x1356194845b09a9 0x38c16180ab01fd 0x212425282ef0336) (w 0x116c22887490f12 0x1354194842d0bb6 0x1bd434e867d025a 0x9d44d585d10bc6)) (q (w 0x117411b832908ee 0x6e427c4047808e 0x9d60928310825b 0xeca26ac5cb03e1) (w 0x15642cd45cb85f2 0x23e43b146698af2 0xddc1d7467f8fee 0x17c2355c32d0d07))))) (q (q (q (q (w 0x15a42cd47098ba2 0x1e3602f812e8e9b 0x1fde2df85c10fd1 0x267a238c4710619) (w 0xcf41d748298552 0x67c3d948ab853a 0x116422e87529163 0x232e2dd89b6916b)) (q (w 0x1ba31dc6d50c75 0x4ba1b7c36f0c82 0xc3c10f823b139a 0x178a320c07b021a) (w 0x1c41cb48ed8ba2 0x1b9c327491b80e6 0x14843c446358c6a 0x116c22c884a92c3))) (q (q (w 0x18d631a806e92f3 0x22ea4c6c56309f1 0xddc19788e991d2 0x9d619a8274931f) (w 0x92a4d5c5590499 0x156447c822304ea 0x116c422882711f2 0xa6c494864084eb)) (q (w 0x1c7c42282750516 0x1da4196845b104e 0x116c2ed842d094a 0x19064d280fc84eb) (w 0xf340328027025e 0x13b4426855b09f2 0x2ac21881930b5a 0x173c33082bb0a26)))) (q (q (q (w 0x1be434e86dd0cfa 0x125c243833d11f2 0x24dc3ae86eb0dea 0x9d43fc85d7063e) (w 0xaa422d8845104e 0x12944bc84770b82 0x9d62ed842d046e 0x9d4218c45b0fc1)) (q (w 0x116c22e874884eb 0x235a13ac27509db 0x21044a3837f00be 0x251a27cc33d11f2) (w 0xa7433488a10846 0x1c7c413885311f2 0x56c435455b88b6 0x156c20a807500f2))) (q (q (w 0x181c11b875d02fa 0x1a0a03ac97904ea 0x1e9a03cc32f131e 0x11c03a815b88b6) (w 0xff4203859a80eb 0x1cec0cf875484eb 0x1a0e111830a8ab7 0xbb41d946dd866a)) (q (w 0x166c2a0824a91f3 0x15642a0c05f0846 0x1ff438b867f011a 0x91a33fc371067a) (w 0x2c40c9855b0ac6 0xc0433082bb0422 0x1be434e86890cfa 0x175c15586eb0dea)))))))) (q (q (q (q (q (q (q (w 0x1504046455b863e 0x1cdc1b8833d09f2 0x181c2a2886b06fa 0xbbc2ad89370bca) (w 0xdf41a684770766 0x175c0be833d11f2 0x13e6450867f063e 0x13e22a0c0e30891)) (q (w 0x1d44bc8237053a 0x156e2c0859a89f3 0xb96020804305c9 0x102620384090495) (w 0x19f6228845d0ea1 0x86227cc4f90eb9 0x1924332810b0002 0x11ac03786370dd2))) (q (q (w 0x1c2429d825b028a 0x1bdc4b383030bde 0x24dc37586f90d12 0x181c2dd82ab063e) (w 0x1ee43d0807d0ba2 0xd341be8371011a 0x1eac38687a90e16 0x22ec06f80fe8003)) (q (w 0x176c21684a505de 0xeb4095870d0f56 0x176c25282ef0762 0x623b8001085a) (w 0x1d7c000845d0e79 0x11c03a84f90f46 0x19bc36a86508003 0x4d41848244808f)))) (q (q (q (w 0x1ba43694075866a 0x12961f385730d4a 0xc2a27cc42309c1 0xa3403d4637843e) (w 0x1be4475428d853e 0x18c625586308c93 0x1a8c37386d10aa5 0x107c27043e787ce)) (q (w 0x19462b4824a8aa7 0x220a332c0911249 0x1e4c49f81b30a46 0x13e40d9c7eb1066) (w 0x1d405a85cb08b2 0xcf4494805f13be 0x19be37c868880eb 0x1a8e181867f8ce6))) (q (q (w 0xaa42eb831f0cc2 0x136c352c7eb1006 0x41c08c847308b2 0x277c09a80ab016a) (w 0xd3419e807100be 0xcf42e546d180ea 0x1b5629185ce8da7 0x6cc1808211048d)) (q (w 0x4cc37c80b50d12 0x1a9433081070ce6 0x200c18f87eb0552 0x84634e868e8367) (w 0x24dc08386f50606 0xc7c05584370266 0x1b9437885e08d13 0x19840d986770a8a))))) (q (q (q (q (w 0xaa42e8831f0d12 0x11643f588891006 0x251c03a834d067a 0x411b86d30da2) (w 0x19de22d87f88367 0x19cc26d863110a5 0x1a242eb866108b6 0xd3433b82ab0bae)) (q (w 0x1b444a381b31196 0x8dc19e800100ea 0x6ce291893e80eb 0xeba318c1cd03e5) (w 0x1d611b833d00ea 0xcf403a82ef0765 0x136442f4075846e 0x1d420a841908b2))) (q (q (w 0x151412340758002 0x1a26028820689b3 0x13b230ec61d0005 0x11743a0407580ea) (w 0x18ee31d806e89db 0x136a03ac0750eb9 0xdf41d8468f896a 0x140e27185028d4b)) (q (w 0x1dd2073c04101cd 0xfc02b41238246 0x9b613689e480af 0x16221edc3bf07b5) (w 0xefc1ec45898836 0x12fe20c84be87b3 0xf42261c4190985 0xef41e743d1877a)))) (q (q (q (w 0xf2e1de83ca879f 0x78a260c4190981 0x10c0f041e38086 0x3a602080e883c3) (w 0x16220ac4150849 0xef41e6403f807e 0xf3620d897080b3 0x36220dc52b13c5)) (q (w 0xf41eb40d98072 0x13601b804c87af 0x12ba212c4110959 0x104c2b944ad8822) (w 0x15ce2098574895f 0x742215c3b90855 0xbb448f41d18076 0x1b46158895e8aeb))) (q (q (w 0x4b2369c51512d5 0x16f4489412d8a52 0x1bde28c88c68dcb 0x1292273c3bb09cd) (w 0xbc44f844a58826 0xe31280028df3 0x1ba312c63900dd 0x1ab4215406f8c7a)) (q (w 0x18e636f85ac8857 0x1b322d6c6e10b59 0x1bbc345463d8db6 0x18e637786388d17) (w 0x191a331c69d0cc5 0x1ba430e46478dce 0x1a7637489568c3b 0x1a82215c6e90855)))))) (q (q (q (q (q (w 0x1b8c32246a18dc6 0x195e37186568c8b 0x194a356c6b70d69 0x1adc00146538d6e) (w 0x1be35b806e8007 0x196a326c6930c99 0xef400b465b8d26 0xfa61f48016877b)) (q (w 0x5a1dfc3bf002d 0x209c00b43f187e2 0x1ad63d280168d27 0x5a35bc841002d) (w 0x1d9c00b46cd906e 0x1b7e41d80168db7 0x5a370c82f002d 0x203c00b46e38f86))) (q (q (w 0x1ba63ef80168dcf 0x5a377c747002d 0x20cc00b470b907e 0x4e00983f4802f) (w 0xfd2005c00b07e9 0xedc1eb4015802a 0x105c1ed43b7881e 0xf6620b83d887af)) (q (w 0x1a4a1dfc045077d 0x1c3435a43db8e3e 0x1a4e39b86b687eb 0x1b6a35ac72f0d99) (w 0x1ccc36f46b78e0a 0x1b6e39386e08d9b 0x1b8a36fc7231059 0x1c6c37346e18e22)))) (q (q (q (w 0x1b9e38a86e88dc7 0x1c2a374c7030ddd 0x1cac00b46ef8e6a 0x1c0e19a8952802f) (w 0x712382c33508e1 0x15642b180150016 0x6a2385c24b048a 0x187c32a86a70a96)) (q (w 0x4c36f41a98c36 0x87c111800b0c37 0x44c1f8465590ae 0x1c4615482ce8e1b) (w 0xc3a38bc2a905a1 0xa6c494807b021a 0x25a38dc32d0516 0x1c34186472380a2))) (q (q (w 0x28c0ee86928e1b 0xabc30f40a38b76 0x117c3a4472b855a 0x212a3a3c4610e5f) (w 0x1d1c3b3c75308c6 0x115423187508eeb 0x1e8447b87488f43 0x1f8423187408f43)) (q (w 0x1f0e45286808f4b 0x1f7e1548717057a 0x1fac3fec4610e81 0x209e14e83ae901f) (w 0x20b614a82f90751 0xbbc1d489ef1269 0x150a1b8c371065a 0xcd4472482f8b06))))) (q (q (q (q (w 0x3f410080fe9067 0x20de0e482d301a2 0x91241dc4230b3d 0x3a241fc33500be) (w 0x1e4a053c14f014e 0xb3a074c8830a46 0x5430d48418b8a 0x5400986b68c37)) (q (w 0xc6613f83188d6f 0xfd6009801507e9 0x14ec00186670431 0x1a5c45288e28007) (w 0x4c00586e28433 0x2c3704667802a 0xfd242fc0150026 0x1240f943f58016))) (q (q (w 0x231e2b385e88093 0x4c37348eb867e 0x23de3f280150016 0x217a47cc19d09e1) (w 0x146427847c98f92 0x18f433c485f89c6 0x22c60cd88b09227 0x199a35bc00b0d6d)) (q (w 0x2c30d4667902a 0x20561a683a88c37 0x17c248fc37b1175 0x15bc285492586aa) (w 0xee41dd864892a7 0x104c20885ec92af 0x4fc0a085f092bf 0x263e359842492e3)))) (q (q (q (w 0xd4613e83510739 0xc0a18cc3550631 0x275a4d8c2ab062e 0x1cac35349b7869a) (w 0x275e2e087ba939b 0x148c4f1c5251099 0x27ae1a0875c93cb 0x186a4f7c5bb0b9d)) (q (w 0x12ac2f8461b90ae 0x118c423485789b6 0x211a4f9c74f13e3 0x4c37749f58a4a) (w 0x219e43380150016 0x27de3ac845d10e9 0xe7a4fcc5b71119 0x58431249fb82ba))) (q (q (w 0xecc48f83ac82c3 0x117439d491f85ce 0x27fe4cc871293fb 0x1d7a500c1430605) (w 0x1202501c33b0672 0xd942f746238c46 0x281e158899e940b 0x282618d831f0f7d)) (q (w 0x1d22505c21d0a85 0x283e3a78a0d88b6 0x9f613e835d0739 0x17ea508c29d00e9) (w 0x4ec1814a138af2 0x285e1a1876e942b 0x286606480bb0dbd 0x1dba4f8c45d13e1))))))) (q (q (q (q (q (q (w 0x28541cf4a1b8676 0x24fc3a04a1586a6 0x287e4f88a0e943b 0x2392510c4ab0e11) (w 0x16ec42948e58536 0xcee19d875c9447 0xd861b183610c49 0x1b9a1b1c5370c91)) (q (w 0x276229bc7610192 0xc0c29a810b0c9a 0xc0c04f864d8602 0x23e62a688f8944b) (w 0x289e14e83390765 0x1782514c8db0575 0x23e42a688bf0de6 0x16162c285fc8de7))) (q (q (w 0x1d3235dc6bb0bcd 0x18723a6c29f0842 0x2622515c2b3056a 0x23416e82df03be) (w 0x12cc26d498985de 0x123c2a94a2d8906 0x28be31e86848aa7 0x28c6154835b05a1)) (q (w 0xc324bdc2a512f5 0x18dc3774a33821e 0xc6c3de4a359466 0x57c1cf4a37864a) (w 0x175c3f8435986b2 0x19243394a398fb2 0x28f63e182d29477 0x28fe0bc82a10765)))) (q (q (q (w 0x217a46ec2a911b9 0x24d41d5485f833e 0x290e193839c9483 0x8b2522c4770bc5) (w 0x8b612782450a7e 0x290229fc1b700ca 0x29060bc8169011a 0x1caa523c14b05bd)) (q (w 0x2be16182bb015e 0xd641ab81630d95 0x14121abc39d0742 0x17240e6896f07be) (w 0xb3c0f382ba87bf 0x11e42ea85e283cf 0x5d406180fe88f3 0x18bc0f3839c92df))) (q (q (w 0x79e154869b11ea 0x29262f788ff05a9 0x17824c0c60b1301 0x165a2a4c5d30a92) (w 0xaa415d45d38532 0x16f428e85ce9497 0x17ec0ac85fc949b 0x149c4934a4f8afa)) (q (w 0xeac52383cc94a3 0x172a1e6c37d075a 0x101402c4a4782ea 0x4b4127802d0b6a) (w 0x1ef2096c5630372 0x1ea529c3290b6e 0xa644d44a5582d2 0x29662bb850a94af))))) (q (q (q (q (w 0x13da52ac17914a9 0xbc416e4a5b833e 0x195c3124a5d83b6 0xbc406f810294bf) (w 0x298e361893894c3 0x1ec171c0df05c5 0xbe4150828f011a 0x1e7c0cd878094cb)) (q (w 0xefc18986da94cf 0x1d5a534c013002a 0x64206bc99f01ae 0x2352535c26b04de) (w 0x29b615585d70d46 0x71235bc76d0d6d 0x178a0e2c0070022 0x8c081476d88fa))) (q (q (w 0xfc0814a6f81fe 0x29ce0ee82e094e3 0xc6c4cf897d0bc5 0x15dc2884a758562) (w 0x29e625985fe94ef 0x17f253dc343058d 0x8aa53ec37f0b02 0xc9c49c4a7f84d6)) (q (w 0x2a0e0de820e9503 0x83a542c1db05c1 0xa5c0288a87836e 0x10402182e080a3) (w 0xeac1bf8a549513 0x24c20a4a8b8766 0x2a362cb859d07fe 0x2a3e170815505b9)))) (q (q (q (w 0xf0e1e183c71171 0xf1e28b84e307a9 0xf5619a810f026d 0x142a45cc0e5089d) (w 0xa3c52a4a9183aa 0xf62549c3ab075a 0x14a428743d9808a 0x2a4c51f808c8a53)) (q (w 0x1a260db8688947f 0xc42294c1db0a51 0x1c1f9870d14fe 0x8aa089c1130022) (w 0x6361b98311031a 0x25c206811f0229 0x8f411c8241061a 0x1740038033004a))) (q (q (w 0xd142ae85e880bb 0x138c28b84f08457 0x540098692847b 0x123c00a424190d6) (w 0x236c2f3440d8906 0x175c1a78a748a2f 0x29d611183108e1b 0x1dea4c1c8a51305)) (q (w 0x2c1204a7f82ee 0x43c349424190d6 0xcd409c813300ca 0xf5e02283d690d7) (w 0x28621fac7ab07e9 0x28c46547ab819a 0x239619e88e48147 0x295a344c2970d11)))))) (q (q (q (q (q (w 0xc845294a198ad2 0x248e544892294a7 0x14fa51ac3351469 0xbb451f40098012) (w 0x28fe19e8a408a7f 0xf7a1e1c3b50785 0x3408943df8a3e 0x4b614c812c8227)) (q (w 0x150a520c11108e9 0x295e11185590aee 0x219a549c111026d 0x254a54ac5690ab2) (w 0x244c28249538392 0x138c2e481cd11b2 0x28c62e28a308a0b 0x13ca282c5190a09))) (q (q (w 0x1afc316863d07be 0x73416986810d0a 0x67c27182a90b92 0x13ce31a816487bf) (w 0x219a31ac2ef05bd 0x2ba54bc5610aaa 0x16c09c40af864a 0x4441864a9982f2)) (q (w 0x2a7600087f09537 0x1d0454fc45d0fcd 0xb0446d85e49543 0x11643f542c18bae) (w 0xe6454e84991547 0x15340d282c0953b 0x184c3f542c18652 0x2a9e22c87e6954b)))) (q (q (q (w 0x2a8606680c11541 0x10ec54eca9d0fcd 0x203a21dcaa10f76 0x5d43fe4aa18186) (w 0x2aae0be8aa98fd6 0x1fac556c45f0fc1 0x2a7654e8493155f 0x1fac1d982f50ff9)) (q (w 0x4bc015806a9563 0x2ace1d38151058e 0x2ac445d829d054e 0x1eec21d87150fca) (w 0x2ac624e8493153a 0x2ac41d682f5101d 0x2ac62498a9d0f76 0xecc1d682a7128d))) (q (q (w 0x124c5548ab0956b 0xdcc112830a9553 0x1be03786d69563 0x1b5e3f58aa9154d) (w 0x9862f882610bd9 0x2a2c55a81691175 0xecc17a84ec9517 0x2aa43f38a9d0f76)) (q (w 0x2a7a276c6d702fa 0xeb417a87411552 0x22ec14e82a71566 0x125c27687e50e2a) (w 0x1eec36b817d0876 0x16e450f443b953a 0x3f417d44ed85ea 0x155c2f446d789da))))) (q (q (q (q (w 0xeb415186d6953b 0x4cc0a78151075e 0x8621d81390042 0x1b5e22c843d0fcd) (w 0x11cc36b84db0fd5 0x22ec1d789290232 0x1ac003802d0042 0x4cc09c87150fca)) (q (w 0x9cc2cd40218876 0x22ec03d83af153f 0x1faa553c7150fca 0x2a9c0a984dd0dae) (w 0x100420584050266 0x8621d81390042 0x1fac22c8aa10fcd 0x1ac20084dd0daf))) (q (q (w 0x5440ac81350052 0x8421d88bb075a 0x2a861d987e50e2a 0x4d2474c92911d1) (w 0x23a41d74aa78222 0x23a638a87e51252 0x2aa605a80bb05f5 0x1b9c29b80bf05f5)) (q (w 0x30450f45379552 0xbea559c0cd1553 0x10c43f34ab78186 0xa8c5598ab71573) (w 0x2ade0108aa1075e 0x2a7c2c4852b05f5 0x102c200859b0b3e 0x41c09a806b07da)))) (q (q (q (w 0x1984339866f0606 0x30c06587bb0556 0x84055843b019a 0x176455083a7069a) (w 0x1c5455b89470fe6 0x1f643cf83210fca 0x232c2e74a9f91d2 0x167c2898abb8c0e)) (q (w 0xa4035840b0802 0x19bc1818107026a 0x10ec15586610ce6 0xe9c1a680210156) (w 0x251c3f985d91542 0xc843f28715156e 0xe9e47487d90f3e 0x2a7c1d38aa90f75))) (q (q (w 0xa403543a78042 0x19bc1818107026a 0xaac0d282bf0ce6 0x1fb42d987bb12a2) (w 0x1fc42f4855f0aca 0x251c3f985d9074e 0x23a43ec8ab7069a 0x1c543f280210156)) (q (w 0x2ae2010c79f0876 0x25ac3f742bf8b62 0x166c2cf857d0a26 0x4241e187e0874f) (w 0x144c27b83f70d96 0xe9c2b6853d0b3a 0x13a42a682c108d2 0x1e7c3f187130fba))))))))) (q (q (q (q (q (q (q (q (w 0x12cc55241098fe2 0x15e42cd42c188ea 0xb042f043a78aaa 0x166c2fc84748583) (w 0xe9c47b82c10a8a 0x1fb40d281088583 0x4d403080890582 0x85c1098215020e)) (q (w 0x22fc37883010606 0x19cc33c88b30cde 0x28e41a682ab0cc2 0x1f9403c83af0fb2) (w 0xa9c03e843b0e2a 0x1e7c19480ab0042 0x24e2084c2bf0fe2 0xb0c45986f10c0e))) (q (q (w 0x1fca109c329034a 0x89c18842158c0e 0x149c29685890a6e 0x82a113c59b0b3e) (w 0xb0c0c78a670a5a 0x23d4373818d0622 0x25a447b86f50226 0x85411385450aaa)) (q (w 0x21404482130fda 0x1cc030805b0242 0x1fc43cf83290156 0xebc48d87f3057e) (w 0x1eec0848021054e 0x6bc100819080b7 0x8c3f686e705f6 0xa9c04b821301f2)))) (q (q (q (w 0x1f9a07cc7bb0156 0x23b43f6847d0b6a 0x1ff2089c6091272 0x23d41618a67148e) (w 0x108c3f581130dea 0x4d4052830901f2 0x10ec1d7891b00b6 0xca40558021054e)) (q (w 0x1eec08487f30f3e 0xecc55982bf0fe2 0x1ff202dc021054e 0x148c3f640f9820a) (w 0x1d0417c87810b6a 0x232c30485cf08c2 0x11643f387eb0bd6 0x4e404280f90fd6))) (q (q (w 0x1fac21d805b0042 0x16c09c808909c2 0x246a07cc0210876 0x2a741d788f70222) (w 0xa9c2f580f90fe2 0x16c09c80610266 0x1b4a07cc0210876 0x19e43f78109917e)) (q (w 0xaac2fd82bb0afa 0x11cc3dd81a512a2 0x151447b85b30fda 0x10ec2f48a9d0b5e) (w 0x44e3ec87f30f3e 0x29b45338a47101d 0x1eea090c79f0642 0x41c090818d89da))))) (q (q (q (q (w 0xa9c1d7834d1516 0x1f6403081130fe2 0x13743f2871500f2 0x4e4044813308e6) (w 0x1fcc010843b00b6 0x694536412181f2 0xe9c3f6818d0642 0x44c3f8812111ee)) (q (w 0x1e41d787d9069a 0x41c07c87f31516 0x4e409980610112 0x1e7c01082a700b6) (w 0x8621d87150fca 0x16e01084ed144d 0x1fca030c34d1155 0x3e630383af128e))) (q (q (w 0x4d408380610605 0x215a030c6730cde 0x1fcc46586d70c0e 0x17c1d7834d128e) (w 0x1984339890300c2 0xa7438a87e50156 0x1eec18f82ab1472 0x8447587f100b6)) (q (w 0x1362030c7d90876 0x1bac15d85e10326 0x1a34337826b1166 0xd340a8830300f6) (w 0x22ac083831f0556 0x28e414e87150fca 0x23ac3f8805b0f76 0x8409c805f0fb2)))) (q (q (q (w 0x3e421d80610266 0x1f94030813900be 0x23ac3f8829d0e2a 0x23da02dc43b0042) (w 0x228c08885690ab2 0x1f94494805f026a 0x8414e843b0e2a 0x2aac010882700b6)) (q (w 0x16e1eb844e8043 0x1862ce83ff0b2d 0x253207cc373061d 0xaf2089c3350222) (w 0x48645286ed12ba 0x1c2a0c6c3651081 0x520c8c24b0ad2 0x1ea100c56b0aba))) (q (q (w 0x20fc1888a6b02a2 0x87c00783350356 0x9cc12185428427 0x544381839514d6) (w 0x54494894f0622 0x44c19a806700be 0x64210ac21f001e 0x3c089828d0426)) (q (w 0xc2c1888151042a 0x18da109c21f066a 0x1f6a10ac335042a 0x6c41094227864a) (w 0x85419a824d0427 0x80454a4243843e 0x17c2100c1130486 0x1bec2f7424393ce)))))) (q (q (q (q (q (w 0x1e3c2918870857f 0xe9e00088168583 0x22cc45f86f1132d 0x169416643c38cf2) (w 0x182c4b442cd85aa 0x44c2ac801485ab 0x44c146824a8227 0x87c10a8311021a)) (q (w 0x932089c335001e 0x87c10a82130ad2 0x1942089c113066a 0x245445e4213851a) (w 0x290c4698938842b 0x18545264401864e 0x10ee34586808817 0x1704227c6070b9d))) (q (q (w 0x13b628988a689b3 0x34e15a80d305a5 0x22ba29bc515114d 0x144c46645898b7a) (w 0x194630785ce8c13 0x19e236bc8c109e1 0xd6c42041098212 0x26c16946e78552)) (q (w 0x1154223885a8e17 0x105e42284170832 0xb5220cc615127d 0x67c0f942d5864a) (w 0x1f7629189ee8f3f 0x173a3f2c5bf0b9d 0xac40c647fd8c26 0x203e0da89dc831b)))) (q (q (q (w 0x1892413c1cd0599 0x17a2026c04d0c66 0x210624c8633866e 0x24fa422c0db05c1) (w 0x63c0f048578a3a 0x216e06089ce83c3 0x22be03280bf0271 0x234e0648065026d)) (q (w 0xe72350c6a1076d 0xc5c1cf48e9869e 0x126c35b491586aa 0x219a24dc49f0912) (w 0x21d43bc849d0916 0x12261f98489093f 0xf3a2fac5f50575 0x8c21e494d804e))) (q (q (w 0x25460db820b004e 0x1d924aec9db1129 0x10f24b5c779064a 0x1e8a1e4c0cb0792) (w 0x273e4a188210652 0x914204802f0271 0xca444a440980ce 0x89c3f849db8f72)) (q (w 0x2244192881e844f 0x1ee20b807a9473 0x1c0a494c4171251 0x105c4a04703882e) (w 0x23be20b88ee9283 0x248a45dc4171175 0x105c1464923882e 0x1be620b86f8851b))))) (q (q (q (q (w 0x251a03cc41700f1 0x105c4a74947882e 0xfbe20b83ee929f 0x232332c4170cc9) (w 0x105c1b8408d882e 0x5620b801486e3 0x24d238dc4170e35 0x105c0094935882e)) (q (w 0x2e20b800a8027 0x25ea48fc417123d 0x105c4c4497b882e 0x295620b8a549313) (w 0x14fa51fc417147d 0x105c534453f882e 0x299620b8a6494cf 0x1032100c4170401))) (q (q (w 0x105c55a440d882e 0x64620b819094d3 0x84a254c4170951 0x105c0894213882e) (w 0x18fc458877c8227 0x18fe068844c882f 0x2142535c57d0a15 0x12643b74a8b8b5e)) (q (w 0x10c16d4a9f90de 0xf3449640438082 0x24b62c0807a879b 0xfbc2ff85fd097a) (w 0x2a962dd89c09543 0x2aa607585bb138d 0xf6a555c0eb0ee9 0xe1c49d4ab3802a)))) (q (q (q (w 0x2ade292884a956b 0x2ae61ec8a5110f9 0x21421e1c3c30575 0x2afe4238abd8b62) (w 0x213c560c57d1321 0x16f45558aa91092 0xf22554c4630b7e 0x2c36643c9893a)) (q (w 0x24ea561c013002a 0x117c427493b86fa 0x2c00a8016958b 0x5436d4ac78026) (w 0x2ae2564c00b0026 0xefc2234ab98b7a 0x123c206800b0026 0x10342c185fa881b))) (q (q (w 0x10b424d849e9597 0x2b361ec850c8937 0x2b32567c46310a1 0x21f2566c52b0afa) (w 0x14fa568c5bd0b7e 0x128447b453f8682 0xc9443a4ad3891a 0xc5c4044ad5902e)) (q (w 0x21d418f87fe95af 0x21fc18f880095b3 0x86010876095b7 0x20823b1c3170ec5) (w 0xc943fa4ad795ae 0x282615c8ad71412 0x2b5e295857d0a19 0x1442206c4830819))))))) (q (q (q (q (q (q (w 0x19f44364add87b2 0x2b864ef870295bf 0x1b8a4a2c9450e89 0x26dc0f74ae3816a) (w 0xbc454241ef873a 0x77c06f807a936f 0x2a241f782dd05be 0x168c2d2896295cb)) (q (w 0x2a241f786f892c7 0x2b8619a8ae095cf 0x1db62d086170ed9 0x2902533c00b14cd) (w 0x5435a47058e0a 0x1ea574c00b0026 0x15403d4aeb82e6 0x2bb607f810501c2))) (q (q (w 0x1ea577c0130dd1 0x12ec2fd4095812a 0x174e29585d28977 0x2bc60bf816d00f5) (w 0x2992361c6c30bc1 0x12f43014a6583b6 0x26fa25ec3b11176 0x2542ca4af38b76)) (q (w 0x29642aa859703be 0x12c42a982410aee 0x38c39b844b096e 0x288c22d88770a4e) (w 0x22044658af31112 0x16ec554875b0b7e 0x21dc22d8a22812b 0x10f22a9c5bb0b62)))) (q (q (q (w 0x11dc21a88771392 0xf0445986f10bc6 0x22544b182bb0c2a 0x148c0cf855312ba) (w 0x2aa43ad85a10b4a 0x16ec04a888f1046 0x154e07189b6812b 0x232c2a980950f35)) (q (w 0x16fc4408aa90eb6 0x2d43bd40958b76 0xbbc17080a30b2b 0x16fc44088cb01c6) (w 0x3fc2dd8aa90eb6 0x25407182ef14de 0x2aa43ad85bf1102 0x2a9204ac8cb0b76))) (q (q (w 0x2aa43ad809514fe 0x77c49040958b76 0x1dd2051c2ef15e2 0x16fc3a880951582) (w 0x16fc55c41df9552 0x117c4234737812a 0x27262da886f1243 0x2fc027817301f9)) (q (w 0xe1c51a8a238e06 0x28244b589cf0e6a 0x27264bc89c8946b 0x204253fc5c11559) (w 0x2ae640d8aa588be 0x1d8a579c5b1108d 0x117c5794763956a 0x2ad42d8886e956b))))) (q (q (q (q (w 0x1a0c24f8ae0956b 0x273c39a80c3070e 0x2b54113896b1412 0x10f2341c315064a) (w 0x22cc1e086f1148a 0x21440cf82bb12c6 0x27942d085a5109a 0x1d7430c80c308be)) (q (w 0x30c3ae47359242 0x291623b843d12d7 0x22cc1e086f10bc6 0x18540cf82bb12c6) (w 0x3a4443888310de 0x7942d085a50e6a 0x2542e08ab50d06 0x5a2d0c9c903be))) (q (q (w 0x8041728a331446 0x11643d88803070e 0xc5419183170ec6 0x5e07180950bb6) (w 0x67c4b183c51095 0x80622c80e91106 0x170455181e5002e 0x168444e89c903be)) (q (w 0x8041928a34802f 0x77c0f2809501c6 0x5c2d0889d1392 0x67c514876c8403) (w 0x1fb43f582270fe2 0x16942d080170402 0x5e55c89c90b82 0x210453c856b1591)))) (q (q (q (w 0x200424c822b070e 0x16fc3fb87710f5e 0x89e25a89748403 0x1d8456988ef09b5) (w 0x160c2c382270e2a 0x804115c4b50bf6 0x2542e08323062e 0x258c1e288488403)) (q (w 0x1cdc43d8523033e 0x8042df85b110da 0x170411581df002e 0x80600b81df012a) (w 0xf8c0f981c90a21 0x15f431683d91092 0x67c15d89630cf2 0x169439b887b0a46))) (q (q (w 0x8ae19280950b7e 0x21fa172c45b1091 0x135a115c5bf0456 0x2b0411543c5883e) (w 0x80600b80950402 0x80440c82270fb5 0x17042df81df002e 0x18644434017812a)) (q (w 0x5457741df8c2a 0x24ec00b42018016 0x29fc3f54227812a 0x1d4a115c5c1044e) (w 0x1de22b5caa90e5e 0x1d622d0c7b7067a 0x23da2d2c7530c26 0x136c2c183fd090a)))))) (q (q (q (q (q (w 0x12d40c185fb09be 0x2aa411387f70e82 0x5c04a822b0b82 0x1f9c5168aca844f) (w 0x12d40c1868f0002 0x2aa43fb87410fe2 0x25411583990b82 0x5c49d8227002e)) (q (w 0x22d43a74017812a 0x76c5668094844f 0x8ae2df80170f22 0x5c341c45f0f11) (w 0xb8200bc0170f26 0x8ac2b580e305e2 0x2a200bc01703b6 0x5c55742e1821e))) (q (q (w 0x2b0411540178b82 0x1fda115c095002e 0x25400b822b1582 0x2561eb89b2802f) (w 0x1fbc554875715a2 0x5e2de85c1002e 0x2892115c521109d 0x2fc36f456b9402)) (q (w 0x2fc36d4715816a 0x2fc3774735816a 0x12942f64737816a 0x9401f426184c2) (w 0x96038814d01f6 0xfe51b8a090fa9 0x1d863bf83250f31 0x250c3ea83270f39)))) (q (q (q (w 0x1c5606187148ec7 0xe823b6c0650dbd 0x9fc1ce48f784fe 0xa3412749438646) (w 0x43c3c6807a92c7 0x1fc279400d801a 0x25d60b3812e80ff 0xe741cf828509e5)) (q (w 0x27262b18962850b 0x13942b88639057d 0x13962ec8924857f 0x3ea2b8c16715d5) (w 0x1ea500c05502e6 0x2fc50080fb02ce 0x6ec36d416780a6 0x6ec36f4a23835a))) (q (q (w 0x9ec2794a25835a 0x28a61cf839d0106 0x81a516c97b040d 0xa5c03d4a3583ae) (w 0x28de0d582070512 0xe7a53cc32311ed 0x22c49144c98992 0x248e071810101fe)) (q (w 0x23e6271851911f1 0x27924bac10d12e9 0x14944238a7f8b6a 0x2a8e30885cf08b2) (w 0x2aa622f845915e5 0x226617589231131 0x2a8e5528aa30d05 0x2abe05b80c5077d))))) (q (q (q (q (w 0x183c3c98ab70b9d 0xaea551caa31036 0x1a5c48188a512ca 0x1b5a4b2c39f0d2a) (w 0x227236bc5a90b4e 0x154c44e4ab5812a 0x402551caa3156a 0x2ca05bc0b701b6)) (q (w 0x2702156c2ad055e 0x2c1ed4aa39546 0x9fc5214ab58026 0xe560a68394956f) (w 0x86619182191285 0x2b8a170c0dd05c1 0xc940f34943817e 0x2ae601683ce83cf))) (q (q (w 0x2b2e01c803b0599 0x2482170c0b505c1 0x7340c64acd88b2 0x140e0e6850295a3) (w 0x2b4e0878a750025 0x112256ac5570c35 0x54408a4ae181c2 0x231e1a288c695c7)) (q (w 0x109e213842901b1 0x1c5c214c0d10895 0x148c4534aeb8d02 0x2bce22f885095df) (w 0x1f1257ac45310fd 0x279c3844af788be 0x279e310890305a2 0x2b8e1858ae30621)))) (q (q (q (w 0x188448182430e2d 0x2bee07485ce95f3 0x17ca4bcc97910dd 0x1d72208c4130822) (w 0x6d416345f38182 0x1a6c264870895fb 0x184437586f51206 0x132c26389648993)) (q (w 0x173c4b488ed09de 0x2bca264c6110992 0x16d44264611864a 0x117c42884c912cb) (w 0x2aa4556861106b6 0x16e457b8acd1546 0x236c49c44c9959a 0x1324552461191c2))) (q (q (w 0x16c4554c9790993 0x6ac0ea820a95ff 0x25c447f8a309603 0xd6c1cf8a29027a) (w 0x22f421b88ec91ff 0x17ba514c6730dd6 0x240c32486e709fe 0x13fe154835b0c42)) (q (w 0x61c2d6862f0dcd 0x11ec23f81a909ce 0xb54476801b015a 0x1bac52588bd11fe) (w 0xafc27f86730d2a 0x1744154832506b6 0x110c43c41a98c16 0x240c38b870913ce)))))))) (q (q (q (q (q (q (q (w 0xaa4305835b0c42 0x13bc2da8882857f 0x1bac525893f05aa 0xc9430582bf0ce6) (w 0x221c40d8aa30fd6 0xafe55484c915fe 0x2aa415f85b90f9d 0x149442942bf8992)) (q (w 0x23842a685168993 0xafe15f89c089ff 0x89a28bc0c114f5 0x23fe15f822788c2) (w 0xafc47f88b510dd 0x23fe2468aa6916b 0x48415e847b1399 0xa7c4194121914a))) (q (q (w 0x1524090429f8e06 0x123433341218dda 0x6ec37447038942 0x123452046e9835a) (w 0xed427a88349067 0x2a3c51643b58776 0x396072844a9383 0x29220e1c1c31391)) (q (w 0x1624e4c25504b2 0x10b445a4059805a 0x17ba45ac5eb0732 0x1884481818d12a6) (w 0x273606d82de92a7 0x37c0c783f10229 0xb7c16e830d0616 0x10c16380c1018a)))) (q (q (q (w 0x11ec2f14043939a 0x25ec3748208818b 0x145a0c7ca8f1372 0x150442446e9836a) (w 0x24cc55749b987ae 0x273607189231366 0xa12516c0550209 0x50613e839f0282)) (q (w 0x9f6243849715a5 0xa1645e84330bc5 0x9f6087827d0265 0xc040c4c18903a1) (w 0x1a6c0a087089463 0x50637586f51206 0x25a0aec15d02c1 0x12644d74161809e))) (q (q (w 0x4c0058ab2935f 0x29062438a409493 0x1ba201bc03700fd 0xabc15e407f85ee) (w 0x15410340ad815a 0x78613481e0855f 0x2a5a134c4051571 0x159c54a46e98abe)) (q (w 0x216e17a885a94f7 0x1222407c339101d 0xe6401f4489885a 0x2a560f280ce807f) (w 0x1c42113c4c5044d 0x5c38b4711802e 0x2a063058a808e2f 0x2b4a469c34311a5))))) (q (q (q (q (w 0xbac05b4a97866a 0xf1e2e383c6816f 0xf7a19bc33711fd 0xbc457343df8a3e) (w 0x3e0078a368b8f 0x59a281c5190a05 0x140e14167800a 0x10e17580428387)) (q (w 0x1f7a13ec33504f9 0xc8453647df802e 0x21ae089886a91ff 0x92200c60b0801) (w 0xcd4006402582aa 0x13fe19484fe801b 0x79a4e6c2eb1399 0x2a244e041e7802e))) (q (q (w 0x176038805c9383 0x140a51bc01715f1 0xfac02e45038b92 0x486194812080bb) (w 0x6322e4c5c515d5 0x28c615885d91462 0x4f44b885a905a1 0x16bc2d987d08b53)) (q (w 0x16a62d484f294db 0x2a12551c10f0d99 0x196c36c4a8585d2 0x97c29d8a31095e) (w 0x240c0c689670bde 0x12be15886210cde 0x213229dc5bb0ca1 0x14ec32dc51b0a2a)))) (q (q (q (w 0x116c42846d98b6e 0x16ec30786d4954f 0x16ec10188a69553 0x76c0c7867c8407) (w 0x2a24101873b0a56 0x229a0c7c7570eb2 0x80e2dd8aa913c6 0x114406089231091)) (q (w 0x16ec453875d0a4a 0x213a0c7caa7031e 0x122c54b467d88b6 0x1f0c41449e3893a) (w 0x159c4d747c391ba 0x2a2624b800a935f 0x1bac1424aaf890e 0x174400b89e70ce6))) (q (q (w 0x9542d442858552 0x26041cf87110106 0x5c34b86810df6 0xef2559c3250c16) (w 0x278408140338066 0x25ec477807b00aa 0xe1617883850706 0x298a4f0c1130f55)) (q (w 0x28842e44a638a9a 0x5c33988a51206 0x2886134843c8b93 0x18842ec82430da1) (w 0x23d405742439206 0x2a0414186f50c4a 0x2ae606581388507 0x1c224a9c5c512a5)))))) (q (q (q (q (q (w 0x2bc0ae4ad38df6 0xa0c34d88f50742 0x182c54081a50dea 0x2be1ae835f064a) (w 0x27ea0aec1a514c5 0x1bd413d82830d36 0x182c54081a50802 0x13d2057c0af064a)) (q (w 0xccc3b842838b56 0x182e29085ce8803 0x182c3a449fb908e 0x1e22573c5bb14c7) (w 0x148c290884f14ba 0x14ec29087e10a2a 0xd6c1a6860f15ce 0x1a744c7826094bb))) (q (q (w 0x116c438426192be 0x297652e898f909a 0x63e17586d9031d 0xe6415f88b50e9d) (w 0x213236cc5bb0bd6 0x298c3aa48b588b6 0x592573c5bb0c1e 0x2122023c287008e)) (q (w 0x148428a884f0aa6 0x148c29084510f12 0x2b9c30785bb0b9e 0x183c5314553916a) (w 0x1b42524a638b76 0x4e2573c47b04c2 0x295c1ed8065155e 0x5dc060811304fa)))) (q (q (q (w 0x1f143fc87a7109e 0x14843f04aaf8ed2 0x154c2dd860f0b9e 0x2b2c20885a88aa7) (w 0x9ec37586211206 0xe7c04185bb1272 0x11a13dc60f073a 0x20c2f7897104b2)) (q (w 0x1e9c1a18aae808f 0x4f416644118f8a 0x195c32981d102ca 0x20c143866d0ce2) (w 0x364321864e83a3 0x74403689c902ca 0x13ac31c82b3056a 0x1bb44768969085e))) (q (q (w 0x11c37f86fb0c5e 0xe741cf808304f6 0x11442e785150ba2 0x1042023c60f0b76) (w 0x2a044768437117a 0x1a5c25788a50dda 0x145429080470d2a 0x183c2e885cf0eba)) (q (w 0x2142023c5bb098a 0x11c036c5cf0a42 0x2aba023c5bb0c1e 0xc9429d85150a42) (w 0x11c18a83270636 0x16ec36c860f00da 0x154c52e8aa914c6 0x183c4b085ce808f))))) (q (q (q (q (w 0x2a4455a40d98b76 0x1ec0ec857f14b2 0x12c425b8423083e 0x136c27088490e3e) (w 0x11440bb8499109e 0x1d7428985150a42 0x1b6430780d90b9e 0x11c5548a630b76)) (q (w 0x14844234047916a 0x596277896881b3 0x21c42dd860f13f5 0x11ec1304047808e) (w 0xb0c0d1812083a3 0x25a44768551086e 0x65c46a41218dda 0x165a13dc61f0e56))) (q (q (w 0x26b442442878af6 0x2834228845b0fc2 0xb92159c35b069a 0x229409042cd88a2) (w 0x18845658ab30243 0x183c1548a2912ae 0x1f12172c5d10b76 0x1f8417284118b6e)) (q (w 0x13ae22d884285cb 0x2b4a172c45b05ca 0x1f144dc81210956 0x209407189cd136e) (w 0x114422d88490e3a 0x13ac50685bb0c1e 0x11c36c84c505ca 0x26b2172caa70566)))) (q (q (q (w 0xcd40964385870a 0xa140d4875d109e 0x7944218825098a 0x1f842dd860f0e3a) (w 0x11c296871f070a 0x11c20886d9141a 0x29bc05a83da825b 0xbc4071893301fe)) (q (w 0x28a40d484ae870b 0x5dc1c287e1050a 0x21242e884c50eba 0x794421882508a2) (w 0x16ec307845b0e3a 0x1e9c09687f90822 0x1b64228845b1092 0xb941598047141a))) (q (q (w 0xdc0f7412d954e 0x9fc34b865f14f2 0x44c36641a98336 0x48407181a883df) (w 0x1c7441287e11092 0x183c228845b1086 0x4861ae835f06b6 0x1f120d4c5b70f75)) (q (w 0x6a40c7828588b6 0x11c262835b0242 0x1b64506812d04ce 0x29342a88ae68243) (w 0x17bc4b488ed0a92 0x1a5c41289030dda 0x2adc228845b0d2a 0x131430782670242))))))) (q (q (q (q (q (q (w 0x174409685bb0db2 0x4b609682668243 0x5dc17088af07b5 0x1da442483350226) (w 0x2a241ed418f8f4e 0x44c170818f08e2 0x21243fc86dd066a 0x114422d87a70ed2)) (q (w 0x283436c834d06aa 0x28ec33041a98242 0x1fe429984110556 0x10dc217818f07ce) (w 0x23b423b847b08fe 0x1c74412814112d2 0x6a4228845b1086 0x1b64262860f025a))) (q (q (w 0x16ec506804709d2 0x48655381210ba2 0x484096c5af008d 0x263420280588243) (w 0x158c0dc8299049e 0xc543b087630a5a 0x1940df896280b3 0x19c54b4005800a)) (q (w 0x17c4a0414187aa 0x17ba0c7c1370266 0x174443241a984be 0x1754062425f92be) (w 0x11fc2a885e6818b 0xb962b480048567 0x24b21aec473120d 0xd7e2ff85fd0972)))) (q (q (q (w 0x221a1c2ca9b0015 0x26a21eac779092e 0x29ec146842100ba 0xc2c10d807b1536) (w 0x42a1f3c30d021a 0xe1c16e42b7856e 0x10be0a68390880b 0x11c615482ab0fb1)) (q (w 0x17f2299c3ef06bd 0x154e03d83ef0b0e 0x1f522d4c5211095 0x212231cca6d13f2) (w 0x13e429946438a42 0x4dc04381328c9f 0x195e2598a408ca7 0x19b646b805f00f5))) (q (q (w 0x2ee06480bb0d25 0x1c5a064c2e915f9 0x822338c39f1186 0x236c33046d9835e) (w 0x76c56b472b926e 0x12b625684cc8ec3 0x2a266c48b1525 0x115c43647638ab2)) (q (w 0x1f662b0859e8ef3 0xc4e1898ac107ad 0x852457c0eb0f41 0x856338839f01da) (w 0x85407780f30fbd 0x104c037857281e7 0x8560cf81f480df 0xafa2b9c2e705b9))))) (q (q (q (q (w 0x14ca338c18115e2 0x14ce15186a5030a 0x1bca3efc52d041d 0x168e29185cf0b46) (w 0x22da379c54d132d 0x74c00748b78a56 0x230e2958a6a801f 0x235e3a284631021)) (q (w 0x236e40c84551021 0xd9c180825b0bdd 0xc1c135822884b7 0x1b0414182ba8453) (w 0x24e437a86f111ea 0x86c07c42838a9a 0x92a07cc33514aa 0xaea1b3c2230e36))) (q (q (w 0xc7615581a5063a 0xda418181450be1 0x73426a88d4828b 0x1d521b4c19b0552) (w 0x283c3a485210b6a 0x1bac0b282ba89ab 0x13542e741658ce6 0x284a26ac60f0b76)) (q (w 0xca430845f1896a 0x17f413585428c23 0x24ce2ec8a04920f 0x1b0a121c3650485) (w 0xf0e1e186d70b56 0xa2d5c4710575 0x259c2f7809b030e 0x6c1b286d1031a)))) (q (q (q (w 0x231411e400384b6 0x29bc538423d878e 0xeac0bf8928878f 0x176432446c38766) (w 0x26f236bc0170556 0x31435348c588e6 0x1b8a062c5490566 0x4e40998065021e)) (q (w 0x5c2e742b38226 0x250c19a82b28d4f 0xace50489cf0226 0x213a371c2eb1245) (w 0x17c4206494388c6 0x6743794957896a 0xda4afc6ed0d7e 0x7c40fa813f04ba))) (q (q (w 0xde331869b073a 0x48209fc0cf0b9d 0x3e409a41f588ba 0x19455c425d866a) (w 0x1b3405e827c92c7 0x5f4249811312c6 0x28e43da8777100e 0x224418a8329063e)) (q (w 0x7ac52f818884fb 0xc0450a82550106 0x844474839f059e 0xac42e0869b0c5e) (w 0x132c2794189869e 0x95404180ef027a 0x18542f188e9073e 0xb3c16885d70636)))))) (q (q (q (q (q (w 0x3be1a782b10b82 0x50c04f84690c99 0x3bc34a866f0606 0xfe41a782b105a2) (w 0x62437a85e10bc6 0xc6c30a85c1114e 0x132c31141eb8bae 0xc041cf84690a6a)) (q (w 0x188434586950606 0x17841fc81eb0d02 0x229c0c486f50bc6 0xd3c15886150b82) (w 0x19f44c6c5d70636 0x1cc643188390e62 0x148441cc5b51115 0x28042e34863909e))) (q (q (w 0x171a4cbc2f101b6 0xabe17881d3055e 0x21ca090c12110e5 0xdec25449a98cfa) (w 0xeaa4dcc3b3075a 0xddc44949bd8526 0x27262eb85d1100e 0x148c25786eb1271)) (q (w 0x175c1b2844f0c0e 0x176448249cd8b82 0x21f422a884e920b 0x1d5e4a1875690fb) (w 0x26a24a1ca95114d 0x47412549cf8b72 0x27e652a80f90436 0x1944948a330d99)))) (q (q (q (w 0x74c36c46cd80be 0x27ee0298a828db3 0x4ca500c6910b8d 0x5942e74a0593c6) (w 0xa9c4944165802e 0x26f2514c3ad0766 0x28a40bc8a551252 0xc7c15d49bd865e)) (q (w 0x258c5514a3b8556 0x7ba520c1130266 0x24a20f7c0b5017e 0xa6e1d983ad0536) (w 0x31208dc11b01f1 0xcd452040c584f6 0x297602a85c69483 0x1b3608987330d99))) (q (q (w 0x173a52fc5d90005 0x273c3e980170456 0x2642115c8910c2a 0x16c443949918b02) (w 0x25da427c84f08b6 0xd7418649778302 0x9b4185435d8022 0x9b62fe85ff06ba)) (q (w 0x213c44880171285 0x2bba1aec9cf0fa6 0x266c4714943802e 0x1e5a4cdc54d0c56) (w 0x213c115435d86ba 0x20ec49685968457 0x195c561483b92f6 0x2b1444285550ac2))))) (q (q (q (q (w 0x1c41c5835e8ac3 0x222c29685611076 0x1ddc399835d0456 0x482115cac5110a) (w 0x3ac11588930b6a 0x273c3e9884f1472 0xa0a1aec7570732 0xd744458283834a)) (q (w 0x10f452083c10f6a 0x183c09084930186 0x1ddc0bb822b1126 0x1d5c0758ac5110a) (w 0x213c44883991472 0x229a115c9cf0fa6 0x3ac00b812110c6 0x22441cc8a390eae))) (q (q (w 0x4864e787d3109e 0x5dc39984930c9d 0x1fbc56288850eae 0x201c42788910e62) (w 0x48444989a90456 0x5c30541218eee 0xd7629088a68457 0x60c0f786cd0271)) (q (w 0x22143ab8121103e 0x2b406241ef958a 0x1ddc0f78806818b 0x4194831f0f6a) (w 0xc5409089cf0fa6 0x213c448827d10e6 0x2b1444289cf0fa6 0x234261897683df)))) (q (q (q (w 0x1ccc299837b012a 0x60c15182f90762 0x207c56288850eae 0x22f43f740958242) (w 0x178c37a88f5012a 0xbe415183b11392 0x22440f787570306 0x48440f89cf0fa6)) (q (w 0x19f4439848308ee 0x20e213ecac5110a 0x9f43cb85cf0a46 0x273c3e980170156) (w 0x173a13ec67d10e6 0x273c3e98017152a 0x178c4be871686bf 0x1fbc1a689c901a2))) (q (q (w 0xa8c04a83b101fe 0x9f41af879705f2 0x1d5c0c184770906 0x273c3e9889103de) (w 0x2b14442867d10e6 0x20e204ac121103e 0x11c444984af02ca 0x24a44a387ef100e)) (q (w 0xec41a689c9011a 0x1ccc0f282f90546 0x1f4c44881ef002e 0x108c33e8873139e) (w 0x207c0c18095130a 0x1d5c56288850242 0x273c3e98017027e 0x1a3a04ac9a90b62)))))))))) (w 0x2244303889312ae 0x60c33e88730b62 0x22143ab8121103e 0x25643e8095158a))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,995364242830393397),(1,19184747949722257277211226471026928373010366671299778374180870),(2,71333560148281487013421189),(4,465521676315952699018717667461),(5,128657491853445),(6,463042169349179571497212215443),(7,55617339989819574940057736),(9,128657491853459),(10,128657491853475),(11,974901),(16,106115490037814),(18,57732997045113125986312340),(25,887299847174111366),(27,4828285577335654680299926548851110829153853464),(31,1135009372758876221),(33,57430913249740348370223257),(35,1026937271796375576),(36,89464347758918368374235141),(38,1582206226354241226135316910358532),(40,8560118007651766509701),(43,10805747849),(44,76170776199369478392750120),(45,126458737123478),(46,4219248810406530747288944932692101),(48,130857454641328),(52,465518653890705178656339263620),(54,1134977483164008549),(55,38085258972452033805811718),(58,3570132465858263824716229956337717),(60,9408708775135029731462),(61,95668115996806),(63,815246651652546713),(70,869299743725060230),(74,1884262),(81,69822587350204539489927302),(83,117659959255191),(86,1387155418501259283),(87,21104029984373460365543212132409221126),(89,207993875130454222513822023684),(91,824258247879975048),(93,9371761230047985442942),(98,4237560836867048437311266941821045844608073732),(100,6936800029964013740180),(103,15436415081),(105,11437512780695071825939),(107,767592343199765657278839406633),(108,116555279802452),(114,122060220588179),(115,100065961246871),(116,1026943871617933408),(119,7708108024709140461944588378497030),(121,38688024583653881769533465),(123,869295345141883030),(124,58337570657900681810362502),(132,1391671665398423588),(137,102815948365981),(141,58337570657900681810321542),(145,121506639339669),(147,121510733471942),(150,1139527262480637976),(160,66498963701488990584733843),(162,63477005792296317509037033146231963679),(173,11543420972),(174,2596462903820161541497008299614253),(176,62870636594534725597626501),(178,1020101282683417014855480549426),(179,55617007930405251917725829),(196,589390329629711947256771387579588233584646),(197,8560118009301034098824),(198,1396185707433091110),(199,544750443698950701151732007046),(200,539798683283568282616250826892),(212,945824880326280696908633989159),(217,70375522623529),(225,8449455557607280443525),(226,1026919682362613907),(227,4706083584322330994628697533776004),(232,2341748979016445502591555051906748120965521141447317274654),(239,138553498542145),(240,100067035119783),(241,1035927981531652258),(243,1072094764259345772687951044649),(245,6287856492972325566014228819009542),(250,954832945695694908),(256,1053962173263577112),(257,1026890542417977385),(264,3547451),(265,61964385010237664622903430),(266,89464348029142593159110664),(268,38688024583650033143226409),(275,14228324449),(276,860291444220715170),(277,70375522770997),(278,465521676315952699018382164108),(283,12885598272),(286,32644797613785567904186404),(288,1144042962843959422),(289,124829523551692736606724151),(301,63477005792296317509037033146231963695),(302,544751954856225219438200324230),(303,14094447449797462769743),(304,34894779011851728648353300423902981272930318041118),(307,11274985512),(308,15302434957),(310,9408695264887715496092),(314,130856716443824),(317,8052879221495280024446808461721604),(321,316951038063971034227647356973),(322,12080291892),(323,1062978720246399151),(326,97318390186118),(333,58337607614451869470163078),(335,71333523263800539251712134),(342,207993875831552096154192756740),(343,77075773301490041740353689),(345,5111711971771849520910708813307957),(347,10404369013977666273307),(351,1144037463540572278),(352,1026937274548166740),(358,1753173),(362,14020097521898660306997),(368,968376734759198867),(369,7010591510957521100953),(370,61964385046268110909448325),(393,17114603735),(396,96718788507646094385455145),(398,1387164214527172653),(411,9335038892430503157900),(413,12953559221),(424,96718788228420168709431337),(427,29231460138606606613491561500529595240716333088774),(428,96718788372538105631531039),(430,563014831385944129),(432,119686534117683002794442758),(433,124826092412250233525387314),(435,4787230556617865963226574974189702),(436,309516445692932055387276156969),(439,2555776748051376657561661292544006),(440,58337570702943275355152518),(450,70729687574825176061419653),(458,9371810785588483047585),(467,8154415749262129758261),(474,1603406818917769252),(475,179226167279687),(478,887298196832829572),(479,109412279795844),(481,316950432973885457347759218724),(482,123709958095053),(483,6789158511833712345232),(484,117111746961541),(485,125358554316997),(486,9408708775686396371078),(487,125358017388676),(488,125358554259588),(490,1135028615890567264),(491,1884359),(492,1753287),(493,89070240825416),(495,31133566426172603503026198),(499,4158364442789934264793842955886716),(500,923326993851793540),(503,1148522920622030982),(504,986377388634980484),(506,1053962173263740972),(512,963874236656951382),(514,1148520721666203814),(516,507612242114560930430376452229),(517,68726389481513),(518,8634089658472852021461),(520,15368519732),(522,123159329734800),(523,1026915284315185189),(524,68726456590391),(525,15503581353),(530,12913153249393756520478),(531,10256772556582583205911),(532,14899929111),(533,14499546213186808733714),(535,7084410014100092207265),(536,12214509622),(541,2580791),(551,69827377938536),(568,102266795630643),(572,14020102025497549692988),(580,121510733455484),(589,128657693253756),(591,1135035763789889620),(594,33551602663466231138893870),(595,869298644482179126),(596,869292046204256390),(598,479175728945957366103030450852910527152158),(605,140203706245335),(606,631421359054780261523592052870),(607,1008928926708973726),(608,1144037465621479582),(609,1144036915530088606),(612,139646433304617),(614,66196547783655892404306060),(616,11363464595622852927529),(618,83571407069208),(620,69827377823799),(626,115457138711701986000511035),(627,255045572327589054522597621764),(629,696399),(630,128101494210625),(633,237708063293524588112805756934),(636,123709823385745),(639,38690238368600704434978861),(641,13208364209366676987945),(642,31133566412661804620914708),(651,6789217065776431997081),(660,1040457421293019305),(667,563014831520391233),(669,8523677761),(671,9334921796641772249222),(672,999917328065290393),(676,14020102025498220527661),(681,9408879909721712230534),(685,1148547661311639727),(693,3501383072076922303766703468608220642710798359),(696,783714856385847430),(697,869299193969549478),(698,8560158545546373832840),(706,140203504681135),(708,8590778469),(714,1143998427992055934),(720,1135013221654036524),(721,38690238463181244881805353),(722,1135030261601280024),(724,123152349569120),(725,11364032118995359801380),(726,15938536383717355175986),(739,1148518521636069520),(740,765111928764107804951758430261),(741,7121289985950198530201),(745,1071986469189820585),(760,140203504967895),(761,12147957909),(762,316951038063930497432484724772),(768,115461234177122225445879926),(772,15637413991),(773,70376663851081),(776,38690312263668338132402221),(781,1053962173800874068),(782,14499438098204019703812),(783,14647012050793696116740),(784,3383607),(785,262472305979671137239970709570),(786,14610172612439680614406),(787,15089733908562725355524),(788,14020102025498287636539),(789,765084727195193116863389728804),(790,3481897),(791,3547447),(792,89464348038150891455676424),(793,1139540462862295197),(794,869299193969320086),(795,855787295844180131),(796,8322318388),(797,14794640053176776130566),(798,3481959),(799,14430027799),(800,65893320078453872773988488),(801,117654791430230),(802,3252503),(803,3186971),(804,15237560108916392214578),(806,28683330126454147512456834814838543505086860214290),(808,69826908061761),(809,8117414155484147122321),(810,65894279507321682803384404),(813,15301681255),(816,1387177408666705940),(817,3547433),(818,105015240040582),(819,1053962173263904832),(820,1148547111555825837),(821,193133457167108237248782532614),(822,39216972425023949057494210953050562694),(823,3383611),(824,76773209737630265895862390),(826,309517654655852345188011122724),(827,12482945082),(831,2580789),(833,11275083816),(835,3449191),(836,6789181034780523896965),(837,3416379),(839,1148541614803312800),(840,869299193029795985),(841,1144003375592931454),(845,3547457),(846,14499618272979467206722),(848,218258830065735),(849,93394020850040255082283034),(850,9408708773487305949344),(851,8590786613),(852,455615133428830169469295992983),(853,9408708775136103604384),(854,3318111),(856,1062977069368484009),(858,1026909785281298532),(859,128657491853468),(860,3514721),(861,316950432973831394361021431840),(863,3416421),(864,3449189),(865,58337607614451869671432326),(867,3383655),(869,2150158270771006118235229424582662),(872,1396185707433091094),(873,1603340847884836900),(874,70376663851049),(875,15237582615918338859061),(876,70126146975197199670255779),(877,963859390498111574),(878,1058450378587480221),(879,954852191243370580),(880,810737003167514676),(881,968374537346556052),(882,56631627620417),(883,11437553318590417379366),(884,130307497607292),(886,3416445),(887,1134996176338190460),(889,7708197101385844333972135254269988),(891,33249445000048514215288873),(892,7010586999660439797894),(897,9335106465118758871104),(898,8191340761511590469789),(900,115457138711705835902058558),(901,93696104699460626340290579),(902,316950432789363953623858864169),(904,1396149973036736550),(906,729669461565677652),(907,1396149973036736534),(909,58337570675921678262050950),(913,62870636635070970534658181),(917,4722929483404561260564),(919,10201341976),(922,7895936133009253769302),(923,9297888682611179692156),(931,1245281),(934,130855642439825),(942,156),(944,1148544911861538985),(945,1067472972145860741),(947,15033630816),(950,64079451742694310860136532),(954,1835160),(956,117661971939353),(966,56825896815999337094086801),(975,89464348029142592689324040),(976,1753240),(978,12215058486),(981,815240603533221972),(993,31133566376635756515336233),(996,1053962173263806516),(1004,1044961021591658672),(1006,70377267830825),(1007,8449437544858776797320),(1010,8590786647),(1019,14362787959),(1022,68727396434017),(1031,869294245496037524),(1034,7121289990348714803263),(1043,11437445230550092947478),(1044,11437445230550093045801),(1046,58337681405925716353351833),(1047,1148547663124029610),(1049,1139532766213791901),(1051,6287965451343852906103033670590514),(1055,56523776100114064710279313),(1056,1139540463197839517),(1058,828762947891437715),(1067,70375656841257),(1069,869294244891959449),(1071,13134568225872584024105),(1075,1135035763589218428),(1077,628940037776913478527738871934),(1099,14362091606),(1100,824258247879983201),(1101,15034138720),(1102,1835222),(1103,8523224525002375504008),(1104,8301904132362797949085),(1105,584365431650461100515561529484),(1106,3416373),(1107,68727396433985),(1108,17114579016),(1109,869299193298288797),(1110,8560158537849188417689),(1111,1753113),(1112,1026915276597567525),(1113,3449141),(1114,15301640277),(1115,140203236188329),(1116,999917328065290387),(1117,106114751643782),(1118,1387141674270367764),(1119,3481957),(1120,1607818055877279780),(1121,140203236073638),(1122,122608030015634),(1123,139102986281117),(1124,7121298999747328475305),(1125,17047142519),(1126,8590786663),(1127,68726456901697),(1128,761188060813131800),(1129,8117382639083049926789),(1130,11363757328498919055396),(1131,12886147136),(1132,11363649243207575085076),(1133,14362869824),(1134,11363649245956488470569),(1135,11363649245956354228269),(1136,11363757354887399489581),(1137,11363464594523139973161),(1138,8707732492637753811089),(1139,128099816112168),(1140,96718788228420168709496880),(1141,139102986444973),(1142,14020102026598940377148),(1143,1013405584475758726),(1144,14361993288),(1145,14363033672),(1146,3547445),(1147,96718788228420167769858080),(1148,13134644787066249257001),(1149,886400735498763035597200613417),(1150,3449143),(1151,37781219524963819787157530),(1152,1071983720276500646),(1153,3383679),(1154,115457138711701986000461879),(1155,1148548762702799023),(1156,2548009),(1157,12147720276),(1158,833265447134036008),(1159,1071986469257093289),(1160,64878166155329),(1161,2941237),(1162,96718788507646094385520672),(1163,97318120980524),(1164,1148524020469555354),(1165,1144019321196298385),(1166,38690238400111058822291504),(1167,7121289989799294533766),(1168,14227873876),(1169,968375087236587668),(1170,945824880326280696910781620283),(1171,140203303690438),(1172,869299743993495686),(1173,257522057164172485525500239908),(1175,1603338098971279396),(1176,11363757329598632009764),(1177,115457138711701987074203703),(1178,869292046472691846),(1179,14020102025497213886517),(1180,114852675801898520173576237),(1181,140203236270263),(1182,1148519072331456662),(1183,8590786615),(1184,6936818033366131671174),(1185,563005483121025065),(1186,9298023787845046935576),(1187,1148524020670529670),(1188,1148520721666203798),(1189,15637414006),(1190,125358017388681),(1191,1148522920890466438),(1192,574470677007600956211587235973),(1193,8377209640306557322789699505840183),(1194,855786745685713050),(1196,70124745022643749386526856),(1197,846779546565075101),(1198,9372081002112122069045),(1199,1032480683002389265717458739241),(1200,92366023991336),(1201,66498779238551853317988485),(1202,14295007304),(1203,94905362591999278646181930),(1204,14020102026598940508220),(1205,14295441557),(1206,1387144423317872676),(1207,7859182271293958594710),(1208,115457138711704186634117151),(1209,1044962120432017577),(1210,56826413320329801267052684),(1212,15034122336),(1213,97318121750662),(1214,3121463),(1215,3137845),(1216,96718751605150747778801712),(1217,1878091758349754418),(1219,140203706294491),(1220,8523265057397478129798),(1221,1148557008972873936),(1222,2535553765614793221825510685204486),(1223,15302557796),(1224,140202833797295),(1225,89464311135655545251635236),(1226,14020102025498287956028),(1227,77075773269958246540673171),(1228,1396180759362289671),(1229,2535558722513401578514652368019492),(1230,69823915520289693616095396),(1231,11437445230550093021225),(1232,968375087236694169),(1233,1387141124380270633),(1234,119859250946199),(1235,128655344099495),(1237,8670816486492600565900),(1238,968378385771602073),(1239,139103321825437),(1240,94905178138070439944429594),(1241,118210789040281),(1242,94906986175694842307764274),(1243,1040432130579177622),(1244,58337607600940520563802246),(1245,1040435979876753577),(1246,869297544769020038),(1247,17046683745),(1248,6789226070776797757576),(1249,139648178307169),(1250,14462598659850004201478),(1251,17046896766),(1253,1143998427991883860),(1254,314474552673940234574508777517),(1256,14020102025498287677499),(1257,855784545856962697),(1258,11437512780696078565398),(1259,100067638698036),(1260,15053020595190753755202),(1261,9372080991117005791285),(1262,7121289988698977632404),(1263,66497856833785376866992273),(1264,6899897530218219479124),(1265,8154420250116200046739),(1266,15301681193),(1267,8377167519215344862286105989799986),(1268,869299194036560032),(1269,16980123837),(1270,15033172053),(1271,8590975080),(1272,1736729),(1273,14228324436),(1274,116555279663145),(1275,138552693424252),(1276,4787126568143371773737453927768198),(1277,70126146975193350909665413),(1278,92369177976872),(1279,1396215947962236935),(1280,9408708776785840775321),(1281,106115557138476),(1282,4320618767556242464379806395039891),(1283,11437445230550361497641),(1284,1135012671696379957),(1285,1071986469458272429),(1286,10201243672),(1287,14228324376),(1288,3914933429120342221923333228199989),(1289,17114685662),(1290,6491148538203333280464840870477855),(1291,954867036999491668),(1292,7564011842069960360093),(1293,954869236559683668),(1294,819738703655927832),(1295,1736856),(1296,1026941675614929037),(1297,7896021708000048857174),(1298,7822234731705210650708),(1299,869295895300382880),(1300,7121289991998519115910),(1301,14499438109751106387972),(1302,6789163015433339699345),(1303,2941239),(1304,427446166400878266673539187374803858604072),(1305,855787295844049043),(1306,55617340003333672759754888),(1307,1022603456935466900481508827189),(1309,1387177408666705956),(1310,11400619292548458135574),(1311,58337460022478833164984454),(1313,96718788498638895332065325),(1314,117111142948957),(1315,7121289985950198505625),(1316,128657491853384),(1317,1387141674270367780),(1318,8590778409),(1319,17114652831),(1320,140203236565190),(1321,1031426577638334509),(1322,869290396399935622),(1323,129208119943341),(1324,129208187412646),(1325,107598382910851808959569961),(1326,1148518521636069513),(1327,2341888177456330234033907875128481911734702135675040473094),(1328,6752269527286323290248),(1330,69822587350213336656715910),(1331,9408893443614365548630),(1332,9408708775686396182662),(1333,140203303690406),(1335,828750302635278469),(1337,1040432681274597526),(1338,1058449279075852442),(1339,129208120033446),(1341,130306759041148),(1342,17114341551),(1343,14295048233),(1346,1040432131384615062),(1347,70124486732196270763475077),(1349,15368945736),(1350,1071984269696827553),(1351,101167352037535),(1352,1071984270166532259),(1355,8043699253277296402579),(1356,66498041368780108037496965),(1358,139103993299132),(1359,1139532215987470420),(1360,1148536114761564294),(1362,12885696576),(1363,16912449621),(1365,1835033),(1366,12214607926),(1368,1058452027922145455),(1373,1144014369434083432),(1374,14295203912),(1375,8322187336),(1379,1053965472738410592),(1380,1053962173935091798),(1382,1736801),(1383,16912449561),(1384,11437553339481406758953),(1386,9335119974269716103252),(1388,9298113878530835587125),(1389,9298122885730224545845),(1390,130857387606182),(1391,117661972496470),(1392,999917328065093785),(1393,8043627195683057139858),(1394,9408879910273145839760),(1396,1053967671761666148),(1398,532369833900643925107808567430),(1400,869290396399902854),(1401,16912449633),(1402,138552827412577),(1403,12080390196),(1405,8412724196295654162528),(1408,70126220726139199461548168)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2480437,get4 s2480437 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2480437 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x48636f845d0259 0x1c7c22a844d0e4d 0xeba020c0450082 0x12c31840458546) (w 0xeb414a82fa8097 0x14b42cf412d875e 0x15f44c3413f8546 0x9f617c820683df)) (q (w 0xaa446f81a50211 0xd7e19589188213 0x252257c3770bf9 0x227c04a45278a4e) (w 0xf5e27d83d68a67 0x2522b0c57d0129 0x143c04a45098a12 0x142e28580948a1f))) (q (q (w 0x252286c50d0129 0x13ec0f145118a22 0x14be27d852e83c7 0x252295c52b0129) (w 0x15dc04a41db83b6 0x15f62c180948aef 0x2522c1c5870129 0x77404a457f8afe)) (q (w 0x7560ea809483bb 0x2520ecc1d90129 0x249c04a4587933a 0x193e4b980948c63) (w 0x252067c4fb019d 0x20bc04a441b8836 0x19f64c480948caf 0x252366ca510129)))) (q (q (q (w 0x296404a471f949e 0x35e27d80d68e4f 0x252398ca770129 0x2b7404a473394ae) (w 0x1dde4db80948eaf 0x2523cbc93b0129 0x174c04a40a38146 0x1ed648080948ba7)) (q (w 0x2523e9cae50129 0x29cc04a47ef94ca 0x207e5808094900f 0x252294c5290129) (w 0x2a1404a482f9376 0x20ee54880949073 0x252427c9530129 0x154c04a47618ec2))) (q (q (w 0x16e27d805a8aa7 0x25227dca6b0129 0x22dc04a48639186 0x2560f7809490e7) (w 0x7be2c0837f0c05 0x21f622e85b10dbd 0xf6a442c5bb089d 0x16c4090488b88c6)) (q (w 0x8601087da8243 0x228c10d805d00f5 0x47c49a8409049e 0xff42038065021a) (w 0x1ea02ec041066a 0x104494407b8082 0x22460208940823f 0x22ea449c04111dd))))) (q (q (q (q (w 0x104146489f8082 0x1be602086f8851b 0x251a03cc04100f1 0x1044a748a38082) (w 0xfbe02083ee916f 0x232332c0410cc9 0x10403a408d8082 0xdc6020837080eb)) (q (w 0x1c6a1f4c04107d1 0x1041f8471b8082 0xef602083bc87e3 0x247a45dc0411269) (w 0x1044bd48c38082 0x19f6020867c91df 0x28fa480c04114a9 0x10453449198082))) (q (q (w 0x12a602084a8923f 0x2a82109c0410425 0x1041e649278082 0x12f602084bc879b) (w 0x2bb2051c0410145 0x10457849298082 0x1fbe02087ee925b 0x63a14fc041053d)) (q (w 0x1042a9418f8082 0x19b6020866c8aa7 0x1b0a1f3c04107cd 0x10401946c38082) (w 0x15c602085708067 0xd9a07cc04101f1 0x10433843678082 0x976020825c8ce3)))) (q (q (q (w 0x28a249ac04113f1 0x1044de493b8082 0xa6e020829a9283 0x14fa08dc0410235) (w 0x1044dc453f8082 0x1060208a10928f 0x4410f811315c5 0x95c040804c929f)) (q (w 0x20a40a389930f3e 0x734154801705a6 0x52c048807a809b 0xb72048c3ad04c6) (w 0xf5c226414b8c02 0x98e06f807a84af 0xeb41d982a70119 0x2802300c2ef05bb))) (q (q (w 0x2341d8495386fa 0x20bc02a808c92af 0xeac1bc892c92e7 0x47c18649778c02) (w 0x221c2d8897892f7 0x261628a86a6910f 0x14324c3c92d0205 0x15842fd49898a56)) (q (w 0x25dc0b6889e9327 0x267618f862892ef 0x9724d4c0df078d 0x1c6c45d823b021a) (w 0x6c04d827a8477 0x9ee19485ab057a 0x19bc181809f0215 0x1894325827b0ce6)))))) (q (q (q (q (q (w 0x217441887290c76 0x221c40185d70652 0x73c43187928217 0x1a8a0e7c1c90396) (w 0x1894085827b08d2 0xca442e88310e52 0x42e44388030bae 0x66c3c9805504f9)) (q (w 0x50c2d288ff0326 0x7240e7810b01aa 0x5c3d882d10e22 0x77c40d82a90592) (w 0x221c30388890bb6 0x83a06ac07d1006 0x194c09883a3010a 0x41c296877302f2))) (q (q (w 0x64c44187930156 0x237c47182bd0606 0x1a04452868b0b56 0xca41a6847701aa) (w 0x228c15482c90f62 0x200c2eb8381113e 0x206c303888906ee 0x21644385db03be)) (q (w 0x11fc06ac5b510dd 0x1794313846913b2 0xc0c1198217013a 0x20c439485d70602) (w 0x220c376868b10ba 0x23540cb81a311be 0xaa434088a5057a 0x27644387b10652)))) (q (q (q (w 0x20c439480c501a9 0x316443832910ba 0x16b2085c5610bf9 0x11fc23d80ad09ce) (w 0x1ca42da886f0866 0x221c15e801710ba 0x65e0858888815b 0x17740568607010a)) (q (w 0x220c46a81a3018a 0x1ec419482a911be 0x9c449640ad910e 0x15408f83b1151a) (w 0xa8c17c8209041e 0x16d4058886e818b 0xaf429680c50ea6 0x23540c988df1106))) (q (q (w 0x1a0445288e30f26 0xaa444387b10652 0x179a04ec09d1006 0x77c1ce8235015a) (w 0x1bb431783290bb6 0xaa434088a511aa 0x1ec4443809d1036 0x129204ec6210d2a)) (q (w 0x23b44b4846707f2 0x181c38485ef0a92 0x2b619480170ba2 0x17f2058c52709f5) (w 0x15342e7862b010a 0x1584058888301d2 0x240c37880ad1112 0x267c0e586731166))))) (q (q (q (q (w 0x20c43c9819b09a2 0x221c3d88329002e 0x27438881c90552 0x1bf40d480ac810b) (w 0x181c2e880170de2 0x1d4c45682be815b 0x235415e819301da 0x218c44480ad1166)) (q (w 0xca400b88310a56 0x2b60e482a9110e 0x344062c2571139 0xca42a6810881d3) (w 0x6a653e807a8347 0x1c4404280e90159 0x5c154809d05a2 0x27b406a40858f62))) (q (q (w 0x221c4428196813b 0xfdc21a8622815b 0x13fc2d385d509ea 0x20c42e685490bc2) (w 0x1bc433c88bf10ba 0x23840d180ad1166 0xd342a681a50552 0x21444188870652)) (q (w 0x17d2042c09d0f62 0x181c47640ad8c0e 0x3a6480807881ab 0x1dd41eb89b31139) (w 0x72e04287eb032f 0x5c17788a71035 0x147445341cf910e 0xdf405184bc83bf)))) (q (q (q (w 0x73c30a85611036 0x212c3c985250d4e 0x28e44380e30eee 0x22720e7c3d90ec1) (w 0x2143f581cb0146 0x149444240a38eea 0x226a10bc7930397 0x138c0ae423381c6)) (q (w 0x57630383290a2a 0x8d63f582330189 0x212c11a8777042d 0x1fac4448233110e) (w 0x8ce3038a4c842f 0x2143ba80a3042d 0x28e0bf867c810b 0x2143e785b912f1))) (q (q (w 0x85e19586c2810b 0x247c1d5817f1145 0x95e0bf8a2c846b 0x113a0eac1d510c5) (w 0x9b2138c5bb0a2a 0x922074ca7d01d2 0x16a44414249934e 0x9b644388a7013a)) (q (w 0x21e43f580e31071 0x16f42df85c10f9e 0x10dc330427b802e 0x1bd434085e3114a) (w 0x175c0c481eb131a 0x1d4c13d826c84fb 0x36c4a4426d9556 0x194c448813284f7))))))) (q (q (q (q (q (q (w 0x19bc4818002857f 0x1cac2fa86eb0c42 0xc7c2eb8017126e 0xa5452340038556) (w 0x214136881b067a 0x43c502426d8ece 0xa5419c88c88747 0x9b6136877287ef)) (q (w 0x3da219c9730a65 0x10de49681d70d52 0x11ee14b828900f5 0xce423fc2f50469) (w 0x221c30a881b053a 0xa7423f44a5810a 0x12f628e84d888ff 0x9f6192827d0d4d))) (q (q (w 0xeaa26cc017114d 0x5a448088bb06e6 0x1c6a273c32d0536 0xc6c47445a58472) (w 0x1d4c25288888b53 0x221c2318a4d110a 0x9b43c988830a32 0x3441ef44a59096)) (q (w 0x1e4c0cb80c50fd6 0x12943e7884b04da 0x3164bc85b51106 0x2142ac8569158d) (w 0x1f3c00b8afa832f 0x9b404e89790b72 0x19bc4da8656894b 0x28ec3a68673158e)))) (q (q (q (w 0x228c0cb85d7063e 0x12ec4018471069a 0x1584257810b0f2e 0x181c30a88891036) (w 0x221c0628085094a 0x25e42dc87cf033e 0x9b43c9809d1106 0xd944274085913a)) (q (w 0x67c28c83c2813b 0x103c2098500818b 0x13ac2da8854832f 0x2194303825e84db) (w 0x2164248868e84bf 0x103e22d845510aa 0x13ac209c5b110a9 0x228427c88a2894b))) (q (q (w 0x1dac14e817d0926 0x15340d284f0895f 0x184c04284af0f52 0x13ac42a84a510ca) (w 0x65c36486bf10d2 0x9b44308515002e 0x1514420876a894b 0x69418e86d30ff6)) (q (w 0x1b2435f86cf11ea 0x218428a8017032e 0x26bc3b544af84da 0x183404284af0f52) (w 0x1a1c37e84a504be 0x9b44308515032e 0x103c4214197802e 0x2644449440f90d2))))) (q (q (q (q (w 0x1174228874b10b2 0x214434840f0826 0x229c30c860f10ca 0x218428a81971026) (w 0x14542e7801704da 0x65e00b826d10c2 0x65c271826d10c1 0x141c51782d2832f)) (q (w 0x2374489850284db 0x299c20683c4881f 0x216425a80950be2 0x181c2d88864812b) (w 0xf1404a8868878b 0x116c04288550b9e 0x14940cb845f08aa 0x16d44304095802e))) (q (q (w 0x204c30785cf0a42 0x20dc2c343c5802e 0x18bc055819310c2 0x1bfc45e82bb02ca) (w 0x97c30385c913ce 0x1e2c0cb801710ca 0xc542d882a9012a 0xec41d987e3069a)) (q (w 0xa8c17c81830866 0x1d2c42c8855078a 0x214231845508b6 0x65c04a878b08be) (w 0xc4c1ec863084bf 0x65c295825f10d2 0x117c04280950f16 0x1e453e8900812b)))) (q (q (q (w 0x5f60be808480f3 0x2120cbc4910109 0x5ec042425f8932 0x5de0bb808482f7) (w 0x212189c4930109 0x125c04243c5892a 0x104e2478084881b 0x21220fc41f0109)) (q (w 0x12cc042448f896a 0x124e25c80848923 0x21224ac4b70109 0x134c0424497899e) (w 0x108e21180848933 0x2120c1c1830109 0x121404244838906 0x121e2438084890b))) (q (q (w 0x212252c4b10109 0x5bc042417182e2 0x5ae0b5808482df 0x2120c2c1850109) (w 0x138404241818302 0x12c626b8084895f 0x212259c4db0109 0x137c04244b589ba)) (q (w 0x12de26284be810b 0x105225cc4c50981 0x13142514415898a 0x12fe0cb8a9e8947) (w 0x251a039c0730ce1 0x171448244c185da 0x133e2e28932898b 0x25da12bc2f904ad)))))) (q (q (q (q (q (w 0xddc07444d385de 0x10ce17c843281d3 0x12a21bc2f9086d 0x17640a2404b8a3e) (w 0x96e2ec825a828b 0x102141c3290505 0x66c4cd40418732 0x136e1b28a3089af)) (q (w 0x17ea26ec5c514bd 0xb9c1e644df891e 0x13862478a12879b 0x13c625980930961) (w 0x12c227cc4231145 0x1f1a258c41f0826 0x25642180950b72 0x180a28cc18301fd))) (q (q (w 0x13ac42a451f8926 0x23441074095812a 0xa3412742a18542 0xecc1bd88ba89d7) (w 0x16b648c8587875a 0x18022e2c05f023d 0x2c09044d389a6 0x4863338013002a)) (q (w 0x2322e6c237102d 0x76c3da45d5830a 0x179620f84ae8bbb 0x211a2f8c2850f95) (w 0x25431246018a36 0x189e04a89c48c4b 0x188a315c0950d39 0x2543654623812a)))) (q (q (q (w 0xd8604a83608c63 0x19321b7c09506dd 0x2542b5463b812a 0xd5e04a83568ad7) (w 0x19aa279c09509e5 0x254057464b812a 0x7ae04a81ea815f 0x62201bc095006d)) (q (w 0x2540264189812a 0x3be04a80ee809b 0x189204ac09504f9 0x13c01a427d8c3e) (w 0x29d436f88b7024a 0x44c54b86550616 0xbac3f3891d0ffe 0x1d3c43b80c10a2e))) (q (q (w 0xf2c1a1861b008e 0x934122854504ee 0x1b7c30a8125037e 0x44c54b865514ea) (w 0xd61a1861b0b6e 0x1c342f1897d03d5 0x1c8417587e70c2a 0x13e18d85d71056)) (q (w 0x1f9c28bc92310d9 0x18542e7893f0b7e 0x1ffc02785b70582 0x30423b81e5006a) (w 0x1f43e940358e9e 0xd4c3f3887709e6 0xd442d48319149a 0x1bd434d8a4311ee))))) (q (q (q (q (w 0xc9c13f87210bc6 0x18543a7804f0bae 0x1bd2027c7cb10ea 0x153435d85e7006e) (w 0xd43d6827f064e 0x16dc0c988710582 0x121c23b81e5058e 0x21d43a780c1081a)) (q (w 0x1f6199831304be 0x1eb218cc9f5114d 0x170418c4035806a 0x1d3c03e82eb0fce) (w 0x1f6189825f10ea 0x121c23b804f0069 0x1f2c12f8875081a 0x185403e40358626))) (q (q (w 0x97c43a80350ffe 0x26aa01ac3130f96 0x29d44458125037e 0x186c0898a970caa) (w 0xa9c1d7404f8666 0x121c3ae407d830a 0xcce4f28884824b 0x22121a8c0eb138e)) (q (w 0x1dea1a9c8770582 0xc4c3ae44f38626 0x336066875c8b53 0xd464f885b506a1) (w 0x2142ce8495113d 0x1ee426b87d68c3f 0xebc2ac82f5062a 0x227c13785970762)))) (q (q (q (w 0x125c22580e100f6 0x15dc393861f0846 0x11dc20984830482 0xf8c52d461f8306) (w 0x19e431688bf03e6 0x276c20b87b911c6 0x1f5c2a285590552 0x1c9c2dc85970392)) (q (w 0x1254120889f0aee 0x12bc259841f094a 0x14942ed81e50c3e 0x22040c1845b10ee) (w 0x105e447885308aa 0x30c21e894d01f9 0xebc398834b088a 0x9ac0f08225043a))) (q (q (w 0x125c12085b90a86 0x1ec20f8183094a 0x164c27984b3092a 0x7942c8858d0846) (w 0x12ba061c1830bb6 0x1fcc20b80c309e6 0x220422d88770306 0x21dc2da885308aa)) (q (w 0x1494453845b1046 0x26fc1a8875b10a6 0xa1c03d40c39196 0x8962da8876843b) (w 0xf7a143c85308b6 0x22042dc87d70c7e 0xf5c22d845510ee 0x30c143888f10a6)))))))) (q (q (q (q (q (q (q (w 0x2e434940c38fe6 0x60c40380ff14de 0x31c37143df85de 0x208c45380170fae) (w 0x38c4d983d707be 0x115422d888110ee 0x26fc1a8875b10a6 0x1c44d443df8186)) (q (w 0xf7e26483de882f 0x13a222c5bb114d 0xafa24bc40d090e 0x14ec40b42bf8222) (w 0x36443844c993ea 0x4e4087876c89e7 0x122bbc1130266 0x234c0a482e50ec6))) (q (q (w 0xafc2bb81410dbe 0x1608983350f56 0xa6c1d58185023d 0x265427a429b865a) (w 0x19e445988bf0de2 0x8643c742e59496 0x13d614688ef0f5a 0x205a2bbc48f0bfd)) (q (w 0x108c30188a3119e 0x9ac03d458d8b16 0x164e22a886c8b23 0x21b430fc455108d) (w 0x108c042863f891e 0x166c2b4861a8c9b 0x7bc24884990cd2 0xa740b8807b0b02)))) (q (q (q (w 0x15a42ac861a8933 0x1264455876e8ca7 0x121c25a46579146 0xb3a334c76f02fa) (w 0x734158804b1212 0x19ae0ba876e8097 0x1d3a338c2f50762 0x221443b468788c6)) (q (w 0x111c43a848f0d1f 0x108c042469d8b5e 0x147422f869c8d47 0x111a34ec3d7108e) (w 0x211c22f86a9891e 0xf5c0f2887506a6 0x155c2cb46bb8d3a 0x15ee03d861b0af6))) (q (q (w 0x107c2118485113e 0x112404284b301c2 0x108c2bd46c38306 0xf1456a457b883e) (w 0x227c2bd84af0b3e 0x60c3618495094a 0x211c22f89f10e9e 0xf5c34e852f0d76)) (q (w 0x9c44e6457b83ca 0x47c43b87e70ffe 0x1dba34ec8a3011a 0x69449846bb948e) (w 0x1b2e23084868d87 0x20c12c89f50c95 0xe7c1ce88a712e2 0x1bd4481869b0bde))))) (q (q (q (q (w 0x205c30a87210dd6 0xada369c5d10b76 0x191c18283010276 0x120431186af0a6a) (w 0xfe437f82110996 0x14c412c86308277 0x20c09d85ef12e2 0x1c84415839f073a)) (q (w 0xfe42e885bb0c2a 0xade26386228277 0x240c38485ef0a62 0x178c1fc813b0d2a) (w 0x185441586d312d2 0x4ee2e885bb102e 0xc16307835b01e5 0x11a240c56515a9))) (q (q (w 0x21d42d7863193e2 0x1e3c02780348c8f 0x16cc20382970946 0x1b7c0df824d107e) (w 0xae4002810f00be 0xc2440b876f0662 0x11cc198894f06ee 0xc2c3a68654806b)) (q (w 0xd62398331006a 0x101c36f81bf049d 0x13e19880051466 0x18c126c65309d5) (w 0x88c30d821b00f6 0xc3423981530616 0x13c3b744eb8662 0x18c31b84eb0472)))) (q (q (q (w 0x186c0a9821b00f6 0xc34239830b0446 0x43c3b7404f8662 0x6c60d881bf0dbe) (w 0x452027c5f9009d 0x29609180a5000a 0x11c3b784970009 0x16dc0a988770972)) (q (w 0x22dc275411588e6 0xd602781b1006a 0x48e3c783510e9d 0x22ec407829b05ea) (w 0xd425c8115102e 0x11cc0a980a51216 0xbd41798122806b 0x294273876e814b))) (q (q (w 0x296485803506be 0x4560b8818500f5 0xc32091c0050edd 0x48a0a9c33102b2) (w 0x1e320d8c4b908de 0xa342cd42398f56 0x22dc11c876e8537 0x6c41888955043e)) (q (w 0x87e01a81530662 0x176c23782750945 0x13c10f89550cca 0xd40a9890b0362) (w 0x16ec38441238246 0x205c2dd831882a7 0x21dc2db86308363 0x22da052c0a5102e)))))) (q (q (q (q (q (w 0x12444aa861b0e9a 0x29d409180a5009e 0x1d3a01ac331006a 0x6d403f824d0d96) (w 0x17c002838b0662 0x15c411c404f916e 0xb1c41f82fd0612 0x2964f081130662)) (q (w 0x5cc091c4610e9d 0x6fc36f800d02f6 0x44c4f0804f014a 0xa341c388b70712) (w 0x17fc3b783770716 0x9c44384035806a 0x242c01a88770b6e 0x2864365861a809f))) (q (q (w 0xb040da876f000a 0x16dc39980470662 0x2214027803510ee 0x16485803510ee) (w 0x16dc27382f306a5 0x1440b890b006a 0x1fc09140058ede 0x60c51340358ede)) (q (w 0x1d3c02382f7102e 0x205a01ac03513e2 0x14542c684190cd2 0x248432984911326) (w 0xd6438803510ee 0x124432b84230cd1 0xce423f82270ca6 0x148c1a98419102e)))) (q (q (q (w 0xd643880350f1e 0x13e1a182e70b59 0x205c18d83550275 0x1ffc117876f009e) (w 0x12ec43640a5800a 0x102c2e785610b7e 0x4ee19c83cc8247 0x48e30a85230245)) (q (w 0x3243d5858903a9 0x1dbc1a181230f1e 0x21dc09d88170c2a 0x194c2328871014a) (w 0x1dba01ac0350fce 0x89c17589230182 0x158c01a40a5891e 0xd42b38874806b))) (q (q (w 0x3060a68590806b 0x3261d982f5143d 0x93c12380870181 0x5f40ba8226810f) (w 0xa7419c80c90ede 0xebc03e84988183 0x294436407d853a 0x15842e785fb0b7e)) (q (w 0x7ac43b82c10fce 0x79420581b10b6e 0x1bac31087211056 0x205c30a831b0bc2) (w 0x16cc43a85d70182 0x174a052c0050ffe 0x180446640c98ac2 0x1b4a064c0c90247))))) (q (q (q (q (w 0x4ee40b831b06aa 0x8bc09d80c910ed 0x185418d85e1006a 0x21d42eb80c1102e) (w 0x1e3c00287ff0b66 0x132c3114035814a 0xe7c1fc84690a6a 0x1a542f183010606)) (q (w 0x1a0431086f50d16 0xd3c2e781eb0312 0xac42eb86150636 0x181c2f740a58b82) (w 0x29406088168193 0x1ffc4158721006a 0x89c03e40c1800a 0xd34025884680fb))) (q (q (w 0xce423f874f00fa 0x106425e881710ee 0x7040da878f0582 0x170400287ff0326) (w 0x1184326404b8182 0x1d3c25e88771146 0x289c17982f50f1e 0x30401a8545010e)) (q (w 0x21da025c29d0096 0x19c43c7807d097a 0x12c14e80c107ee 0x12c20c88168097) (w 0x285c3f380c10c02 0x211c28d88ce8097 0x14ac14c820880fb 0x21e0da82e903b6)))) (q (q (q (w 0x88425187ab0271 0x24c336824b07e6 0xe34044874d0846 0x42c14685530536) (w 0x21c1a985610e3e 0x176c01a8545000a 0x1dbc1a1807d0096 0x1dba002c5b7102e)) (q (w 0x242c0258005009e 0x11ac3568424800b 0x176426d83030cb2 0x268443640358562) (w 0x7244d0404b83b6 0x11c3548876809f 0x21b41eb846308be 0xc84314407d88aa))) (q (q (w 0xa8c50d86ba810f 0x205c2bd878f0d0e 0x1f622a886d00fa 0x1622044c2650b09) (w 0x1f442340c18c26 0x4ee2de865080fb 0x6c624283c50c35 0xa9c0bf86a50d1d)) (q (w 0xbd4485807d0cfa 0x1dbc4a087fe836b 0xcac07441bf8642 0x227c1d2851e81d3) (w 0x12d4203856c8383 0x123c2c941d59426 0x211c2cd81d503d7 0x704338869d0846))))))) (q (q (q (q (q (q (w 0x19ac49f891f0c26 0x170422788770ac2 0x1f416081b50fce 0xbd40df88710bb6) (w 0x6d600287ad1216 0x273443b8a1b0469 0x10cc10b87e70ffe 0xbd40df81b50546)) (q (w 0x1f443880050f5a 0x61425a41b59216 0x186c34e842104ea 0x123c25d8a130c06) (w 0x21c43d682270ef2 0x124a0dfc5610e9e 0x227c1c08603044e 0x3a43ff8321037e))) (q (q (w 0x1f400287ad0ac2 0x113a074c1b51216 0x21dc0dac5bb01b2 0x3a6485887101d2) (w 0x13a0dac1b510e1 0x1f9c0f8886d05d6 0x257c49f865f08aa 0x1854193819d04fe)) (q (w 0x16fc02587e6809f 0xbdc30a88a7127e 0x1eb4423804f0f1e 0x205c48584f3000a) (w 0x27cc03e887101d2 0x12444c940058b6e 0x13e44288748097 0x18b410a83e3108d)))) (q (q (q (w 0x9fc271892b0cf2 0x1eb443888b11346 0x1dbc25f88c70b5e 0x1e3c28e80050f96) (w 0x185443a86190ffe 0x282c1c8407d8246 0x17f424884930c36 0xe642cd841f0bf6)) (q (w 0x186414c860f10ee 0x185443a856700fa 0x5442ff40e98246 0x186c03d849108ea) (w 0x12d20dfc41f0846 0x6fc0f585ff085e 0x3a42c085790362 0x211c30788770732))) (q (q (w 0x48c30a88750c32 0x3c344887c81d3 0xb5c16c808b0e9e 0x1c425a88b901c6) (w 0x249c2bb848f00b6 0x6c40df845510da 0xf5c42385810af2 0x108c1f7408b90ee)) (q (w 0x3a4045859b0bfa 0x21d430c82990ace 0x48c30788770c2a 0x7ac2fd407d80fa) (w 0x183c30c884710ee 0xf74423408b8246 0x19cc49586c70a02 0x1454271831d034a))))) (q (q (q (q (w 0x22c2b785af10e2 0x185443a807d0f5a 0x1f2c3ff80170246 0x18fc2fd407d800a) (w 0x191c43b408b8ac2 0x192a045c5db0116 0x267404182530462 0xe7448a8967142a)) (q (w 0x1bec34d82110dda 0x175c18b82ab0dfe 0x17740da40e986aa 0x1f9c07485ef0ade) (w 0x13241aa878f012a 0xe6400b87211056 0x175c30a80050f96 0x252074c08b10ea))) (q (q (w 0x21cc3c740958c2a 0x1eb4329859a8247 0xd34211821909ea 0x1f2c38f810b0aa6) (w 0x186a0dac561000a 0x12440da41bf883e 0x2543f381230bf6 0x185407488770ac2)) (q (w 0x1c84415808b10ea 0x248400287cb0556 0x17f203ec7ff00fa 0x103c3e1856f069a) (w 0x143e587e710ee 0x116c2d888768117 0x3a644a809590a6 0x2d434941238c2a)))) (q (q (q (w 0x7416141b5817e 0x76c393401d803e 0x116c43b401f8a56 0x21da0e0c8530b72) (w 0x122c0eac8950002 0x12840ea41eb866e 0x1f5c0f58241093a 0xcb4097825d0176)) (q (w 0x90205dc1131046 0x43c08886930812 0x22ec19680bb0612 0x17c1b9890106ea) (w 0x7560898823023e 0x1ea0f5c55906cd 0x48c2e742158836 0x87e00b89d48433))) (q (q (w 0x122110c1a50785 0x28cc34940498342 0x686089824f00ca 0x44c087805d0d25) (w 0x24d41cc80ba80bb 0x902118c32d0b4a 0x8c202ec11100ba 0x174196830f047e)) (q (w 0x6820eac39903aa 0x754472811f053a 0x4a405d41a1865a 0x2ee02e80f90732) (w 0x2ec38285c5025d 0x684203824108de 0x176196805d01f2 0x44410d82130481)))))) (q (q (q (q (q (w 0x3e40a48901023a 0x2ee02e832d10d6 0x86c1ff809700f5 0xbc2048023049e) (w 0x4d4087810d0d26 0x25ea011c11300ce 0x44412e80f980be 0x2ec08d80230482)) (q (w 0x8e196805d0476 0x2a5c349806503d5 0x44c01183ed07e6 0x276c405877b065a) (w 0x882011c5db063e 0x60c1d8405d8a9a 0x1d14179873a8177 0xa409a411b921a))) (q (q (w 0xa3c49640298266 0x4a62308758823b 0xbe429581d90411 0xacc3b241a18526) (w 0x7ae22a885083ab 0x84e39f831f0eb1 0x1ea110c0830c95 0x13f4285414d829a)) (q (w 0x8c60e485130ade 0xe241c581730019 0xcd405a8a33116e 0x22dc139842e801b) (w 0x17ec2ff823587de 0x13c411a84b28473 0x1ea11ac5770bf6 0x255a0b7c18102de)))) (q (q (q (w 0x81c21b823f80aa 0x1fbc219424185e2 0x93605a87688497 0x1ea08ec11d086d) (w 0x97606f82d90d22 0x90425483a505c5 0x90608e84c105e2 0x97612081d704b9)) (q (w 0xbc402a81fd12ad 0x40a120c241023a 0x904178811d04ba 0x15404682da823b) (w 0x90608e82f103f2 0xbc407b892d01f5 0x3de07b898684bb 0x6dc3d3815d1579))) (q (q (w 0x92c4a98853109a 0x14fc3b44271823a 0x6ac3d3815d10a2 0xbc4422827107b6) (w 0x214c426811d03f6 0x972138c24b12a6 0x1f1212ec0db0172 0x6bc0d6827184e2)) (q (w 0x6f413841ad823a 0x9740d683db0376 0x4120d6c11d108e 0x11543e641bb8306) (w 0xbc22f81ba84e3 0xbe0d6811d05e2 0x60c05d86a30119 0x21fc29f877084eb))))) (q (q (q (q (w 0x6bc3d7887b02ba 0x1b6c51187cd0356 0x26cc0d6811d08aa 0xbc12e824b07ae) (w 0x11544a98880805f 0xbc12583d71366 0x26842c9402f835a 0xbc08e81fb05e2)) (q (w 0xbc407b402f835a 0x83416c869081ef 0x3dc53084a900f6 0x5762ba892d05e2) (w 0x5720d6c37b05c5 0x75c4c3402f805e 0xac391415d85e2 0x57416c83b08057))) (q (q (w 0x7dc17881d7125a 0x108c257415d823a 0x130c237808d03ef 0x60c4a982750176) (w 0x57417881ad0952 0x3da017c02f08b2 0x8fa017c02f01c6 0x814178824101ea)) (q (w 0x23ba017c11d005e 0xbc40e986d9151e 0x23bc0fe8a8e81eb 0x7d442340f785e2) (w 0x8240eb807a823b 0x15417880f702a2 0x36c05c80a913a6 0x4742d7805881ef)))) (q (q (q (w 0xbc40881e501ee 0xf6c2e388530b6e 0x16602a805301ea 0x1764181867f12d9) (w 0x1ec1c187f90556 0x2e4054810702a2 0xb6c191834d023a 0x64c0dc81f90f4e)) (q (w 0x1f142e3885300b2 0x1541ed85b701b6 0xbc40882f100a6 0x2e4080405981ea) (w 0x40208ec2f101ef 0x144c02c80db049a 0x146c28a884d05e2 0x37c0b3876880b3))) (q (q (w 0xf6c4fd88ef0522 0x145442680f500b2 0x16617885130a36 0x24420a8c053150d) (w 0x108c015415d8b7a 0x1b94015c2a50302 0x62c1ed81bd109a 0x59e02a82a5041e)) (q (w 0x59c2e3813b10a5 0xbc402c802f1022 0x4ee02c813a82cf 0x22a42d8848f11e5) (w 0x16f445386e510a2 0xbc408805903f3 0x81622c884683fb 0x16f40fe865110a5))))))))) (q (q (q (q (q (q (q (q (w 0x7940b388e700b2 0x171a0b3c02f1022 0x28d20fec2af054a 0x157c2cf423f8512) (w 0x186415288510846 0x171c35388e7114e 0x79421681f510a6 0x20442db87c509d2)) (q (w 0x3dc4234241805e 0x16dc3e283230482 0x36c017881105e2 0x59c06d811c81ef) (w 0x11c0fc8852823b 0x3ac07b884d023a 0xbc40880590b7a 0x4ec42940f782ce))) (q (q (w 0x204407b80550b8e 0xd544d840f7805e 0x17e4454411d8bb2 0xa6421182df0b36) (w 0x48c42885c70ace 0x173c30786190c2a 0x59c06d80f70f4e 0x16f401782f11022)) (q (w 0x165407d40f780b2 0x1f2039c5bd00e6 0x9ec08080b908b6 0x3dc178805500e6) (w 0x171c10c407381b6 0x1ce02c85bd00e6 0x21fc22d85b110d9 0x220207dc6a70c2a)))) (q (q (q (w 0x190c01788190a76 0xc942d7887e8203 0x1642e7413b9032 0x40443d83d90a52) (w 0x206444085bb0c1e 0xa943ef4101805e 0x59e0de805305e2 0x59e0b385c70201)) (q (w 0x1b6a0dec735132d 0x20640b381f980e6 0x14a408085eb005e 0x29744e0416787b2) (w 0xbc40b381d3035e 0x73c08041678202 0x206430c8984839f 0x8660b3887b005e))) (q (q (w 0x83c511802b0f9a 0x15403882f111de 0xbc4152818a8057 0x90608085c700aa) (w 0xbc436d80b7038d 0x171c03888ef00aa 0x1c01540b78202 0x171c0b38241016e)) (q (w 0x7e2015c1cf0202 0x73c015800f00a2 0xbc42e3807100aa 0x4042f5802f1032) (w 0x1460de8100801f 0x2de00786090a55 0x12fc43687350879 0x21fc424845b0ee2))))) (q (q (q (q (w 0x288c07d87cc837b 0x18540de801103fa 0xbc40c80b70c32 0x3c42485130202) (w 0x2de0d581fc801f 0x8fc14f83450011 0x1cc52e86db0ee2 0xbc430a887f0ace)) (q (w 0xa642f5802f1032 0x16f42e78101016e 0xbc414c853300b2 0xcc3d7810114ba) (w 0x18c1244009801e 0xf3a031c3ed0806 0x7ec2cf4073800e 0x1cc20183fb00c6))) (q (q (w 0x9ec42285c7052e 0x40417887af0012 0x2a2004c00f02ce 0xfac08b83d10172) (w 0x9ec028893d00e6 0x404178800701b6 0x25a028c00f02ce 0x8643b881770846)) (q (w 0xe1c200804280c7 0x5cc1a440438202 0x10c16385b30e46 0x1f342dc83cb07f6) (w 0x171c01581ff00c6 0x8bc0b3802f05e2 0x40452e81db0012 0xef401680310066)))) (q (q (q (w 0x2702004c00f00a2 0x244228a5d0066 0x26007810105e2 0x64c511892b0f99) (w 0x73c27185151382 0x74c52e84051002 0x3c1e080090022 0x2064178816710f6)) (q (w 0x26b4004c101005e 0x1540c08102801f 0x5641eb85408023 0x75c0ed801100f6) (w 0x2407182f11342 0xf5c0ed400f801e 0x26cc17880091342 0x115407b40098012))) (q (q (w 0xb622980088057 0x24018c4550f89 0x144c28e84fa8067 0x124424284b48087) (w 0xeac0be834a80a3 0xc4c25940638762 0x170c2e7407382ee 0x2de22a87a68153)) (q (w 0x31c49180b98f5e 0x118c3d340fb85d6 0x40e231873c8203 0x56c3d680fb0f39) (w 0x2207dc7a70206 0x1df4080873d016e 0x45e2288008816f 0x1e9a080c1010e79)))))) (q (q (q (q (q (w 0x14942e741678a4a 0x3ec00b80b7816e 0x16c43d640fb8f4e 0x3ec30a87b702b6) (w 0x15dc05c40fb8f46 0x14543db86a70c26 0xdf42da87b30216 0x12d205cc5b101f6)) (q (w 0x1eb2085c1ef022a 0x59c3be40b98172 0x5c3dc86070b9e 0xbc08041678172) (w 0x1d7a080c0fb02ce 0x1d7a0b3c0fb0a7e 0x6ae07d83ab0682 0x40c07d816d082d))) (q (q (w 0x59c07d81ab113e 0xbbc08141678f4e 0x1edc07d87a702ce 0x65c0fb41018202) (w 0x183408a86070f6e 0xde404687a7016e 0x5c05c87b90202 0x1e7205bc7ad01f6)) (q (w 0x2de3d680b70b72 0xeaa05cc171113d 0x2da048c2df0122 0x2e41d540b782b6) (w 0x147447d40b9875a 0xad438540fb8b82 0x6400d81f28203 0x12c425d83f48033)))) (q (q (q (w 0xf5c2478a130ac2 0x1ebc22f848f088e 0x40e22d87ad08aa 0x59e29085b50f65) (w 0x2dc0818abb0f71 0x16c43db40b782ce 0x228c2bb40b7816e 0x39c23a41038846)) (q (w 0x1e9a0b3c4a50896 0x15f430240b7816e 0x56e0ad87ac82db 0x4620b8c45d008d) (w 0xfe431d41ab800e 0x178c0a1809f08d2 0x175c18d83030bc2 0x1a5c376866f0c2a))) (q (q (w 0xac434a862105a2 0x17f204fc5c1069e 0x50e2bc8543060e 0x56a0dec53906c5) (w 0x2ac403d40b7816e 0x32c0998a99021a 0x1d120adc31302fa 0x76410341c788c2)) (q (w 0x12cc2528480839f 0x97c0be886d0bd2 0x205c1a0845f08aa 0x1d220e9c8470b62) (w 0x16c40e941d788c2 0x7be0ee875683a7 0x7de3cc85b10f1d 0x189a0fcc61906b1))))) (q (q (q (q (w 0x21a0afc15f02c6 0xcfc40440878a9a 0xe042544163865a 0xeaa0fdc3ad0766) (w 0x7ec496837f051e 0x1bdc05b41fb85f2 0x7fe350862483fb 0xc2a103c2650bf9)) (q (w 0xa340c842198712 0x22dc0b786a28323 0xcb405b423f8712 0x92614e80b68483) (w 0x1f12125ca070f79 0x88c1c8424d88c6 0x9762ae854304d6 0x9963e885210f89))) (q (q (w 0x17042e785f10b6a 0x52a13ac7bf0c2a 0x1ada0a5c5dd03b6 0xf5213dc86704be) (w 0x78a13dc27b078a 0x6e405b418b8316 0x211c23e88508373 0x1494058884c83c7)) (q (w 0x1bfc0f384108163 0x17441ad82310bde 0xa2622e875483cf 0x540058013077d) (w 0x44407c81348027 0x56196817d090e 0xc84368843b0605 0x3e62e882b106ca)))) (q (q (q (w 0xd444f285251515 0x7240e685230162 0x24b417a893a851f 0x16d442342918afe) (w 0xa9605b8041053f 0xfe413042af9262 0x2b44b48467098e 0x181c2e883290a92)) (q (w 0xabc45986f1054a 0x2b641286070b82 0x2b43e2832b0521 0x17b43fc836d0596) (w 0x7a4481809d0bde 0x214c30385d10b82 0x24b411885230162 0x1d24289850b0afe))) (q (q (w 0x149414781cd0392 0x16dc15787c4813b 0x15fc496809d0ce6 0x144c28588110e92) (w 0x214c303828f03d2 0x14940e485230162 0x181c2e081e7039a 0x149429180b110a6)) (q (w 0x279454581c9039a 0x121c13d409d8a4a 0x10fc1ec850e815b 0x7340e48513013a) (w 0x2c601987ba813b 0x2da0f3c48f0469 0x16e439f41e98ac6 0x264a11ac0170463))))))) (q (q (q (q (q (q (w 0x1d3405b4261891e 0x8d611a8a0e851f 0x19bc47e86eb01dd 0x94c32540ef8d1a) (w 0x20c0778301142a 0x175c04f839f11d2 0xac41a786150636 0x3be2d88a0e813f)) (q (w 0x1d12148c08d0755 0x240c26e42a589aa 0x1432157c6210cde 0xf5c35442b38392) (w 0xad4442875a856b 0x16cc3ac851d0f42 0x1d6428e85c10ffa 0x147420c42cb8b66))) (q (q (w 0x2dc273873885a3 0x251410983290e86 0x1cfc16481e505f6 0xd3406b42138eb2) (w 0x19cc03187510c42 0xda44718277056a 0x5f448f833d016e 0x18543ad874500f2)) (q (w 0x147439c8a4d0c0e 0xaa416481e505f6 0x3bc10987590e7e 0x2072031c72f0596) (w 0x267c281834d0172 0x201206bc6210d8e 0xd443ae881d00f2 0x177c06b86bd10be)))) (q (q (q (w 0xc9418f8a4d0c26 0x213203cc2a9062a 0x1e420780d788c6 0x79416482b905f6) (w 0x138c06b407980c6 0x65407881f28427 0x1a7c515861d05a6 0x124069803d076e)) (q (w 0x34e0be875c8093 0x93422e85b90009 0x3ea03cc06300f2 0x3c603186c70426) (w 0x1e403185b1159d 0x87c076850480f3 0x1441587cb0092 0x140c367862f00f2))) (q (q (w 0x11742318457109a 0x14742e080f10cba 0x2a2a024c063039a 0x126031804908c6) (w 0xd441eb86a90f41 0x18c23080630092 0xcfc47180b68093 0x640264063862a)) (q (w 0x136281884c8033 0x184c22f8459157d 0x143e5407990ae 0x159c0fe887a81db) (w 0x1f32078c5450abe 0x65618a840f0b66 0x6560ca85af10f5 0x6542f4825f0ee1))))) (q (q (q (q (w 0x187a078c07901e2 0x3c42d8819588a2 0x7f622a884c81e3 0x1d72018c0310f99) (w 0x7ac43f421384be 0x198c00c88d883d7 0x67c36788f50c5e 0x7aa00cc1cd0a06)) (q (w 0x644b240f181e2 0x147422a80eb0e3a 0x1a820cac049032a 0x51c1b7836107c2) (w 0x20a428381f3110a 0x1884363862d043e 0x9fc14086730cf2 0xda40cd88e304f2))) (q (q (w 0x73428e85c10652 0x16d443641eb8552 0x103c43d884908b6 0x60c14e86ab15b6) (w 0x229c44280c31032 0x65439281eb016e 0x12428e85c10592 0x30e07885db00f2)) (q (w 0x60c17a8a27016d 0x1afc40c88f9032b 0x140c42b86c90c2a 0x1243e685b710f6) (w 0x7ae06180f100f2 0x1b2435f88f91099 0xbd451380b708aa 0x13403c80490306)))) (q (q (q (w 0xc407881eb08aa 0x30c01885b70186 0x115416888108063 0xc601881eb01e2) (w 0x111a026c287111d 0x1a1431e850707a6 0x3c6247851d0187 0x3c44cf834d0bfd)) (q (w 0xc40e685c1091e 0x7fa078c0790552 0x7c40f9808107c2 0x19e4363862d0a0e) (w 0x2dc0cd84d10ce6 0x14742e0831502c6 0x206018843f039a 0xebc44f849500b5))) (q (q (w 0x51c1a6836b0102 0xb4c4cf8ad101a2 0x7342e082c913fe 0x1e40c182a90062) (w 0x16e42b86070092 0xdac1b68081075d 0x12542fb889f069a 0x1240c180310956)) (q (w 0x3ec2d388fd0dfa 0x1a1431e8507007a 0x170428e81cd00b6 0xf603c88570c0e) (w 0xc540b184d1016d 0x16c433b87fe8103 0x2041d783731012 0x108c070807b113e)))))) (q (q (q (q (q (w 0xc401e80850892 0x181c02480790306 0xf4c34088a510ae 0x16c342863d0a0e) (w 0xf62e0851d039a 0x120c0c98a7b048d 0x116c1f0857b03e6 0x14740188079039a)) (q (w 0x204545884c8103 0x60c259862d0c0e 0x112407088bb10ae 0x169c1b285f70956) (w 0xf4c47e86fd01f6 0x734342863d0a0e 0x12403c85c10a3a 0xf44d180b70062))) (q (q (w 0x13402d8681114a 0x18c2d0408181e2 0xe5c135808100c7 0x215c30382a90592) (w 0x1a0445289a305fe 0x17dc255844901c2 0x3ec2d3803d06ca 0x141c1e988fd0dfa)) (q (w 0x13402d86850c7a 0x170428e81cd01e2 0xeba040c0310092 0x38445d808100c6) (w 0x17dc05b84ab0892 0xf4c01e83651346 0x1bf407d85070b4e 0x1a1447e88a50c7a)))) (q (q (q (w 0x134303805b0d02 0x14742e0818301e2 0x12403c8031039a 0x12ca01ec8570552) (w 0x1cc0bb88170002 0x181c411848f0eca 0xf440e85af1042 0x215c02480790062)) (q (w 0x24bc1f18018807b 0x198c35f89ff0f3e 0x67c36786c90c5e 0x14742e082c90a06) (w 0xaa402480eb039a 0x267c1a685768033 0x183c091848f0186 0xaa442b8019007a))) (q (q (w 0xc40e6851d0b82 0x16bc3ea401980f2 0x6442b8615007b 0xd341bb824a809b) (w 0x181c31c405b8aee 0xc442b805b0fae 0x1f4402687bf00f2 0x65c2f8404d8032)) (q (w 0xf6303803c80c7 0xf4c01e86a90fad 0x1a1442b863d0a0e 0x14742e087d1009a) (w 0x6403c8031039a 0x1f5403181e6807b 0xc402d87bf0c2a 0x18bc42b801900f2))))) (q (q (q (q (w 0xf601e85030d9e 0x1363ea85b10be1 0x215c01e87d70c0e 0x3441e3403d8032) (w 0x85c1a6891b104e 0x60c0f282c90176 0x3841e3405b85ea 0x16c153889f00c7)) (q (w 0x12417a818303ca 0x16e01e803100f2 0x7c40c9885b0eb9 0xcec1d9407384ee) (w 0x1a1431680730103 0x14740c182f500b6 0xf40248079039a 0x18542d9889480b7))) (q (q (w 0x16c01e882310ae 0x181c2d9882080e7 0x16c03988570c1e 0x8fc2bb403d807a) (w 0xf424780490fea 0x21202dc0790062 0x12402d81830206 0x1e4018803d091e)) (q (w 0x3441e9826c8093 0x734158844b088e 0x229c024405b891e 0xf428e85c100b6) (w 0x6431c80790062 0xd3421488268033 0x140c367862f0aee 0xc401e848f0032)))) (q (q (q (w 0xa04037401980f2 0xf6126873e8063 0x8e2ed802312b9 0x1263ed80090f09) (w 0x2da02dc245016d 0x12a440a406f8436 0x1ce06880e10e2e 0x2da03cc22f068d)) (q (w 0xcf405b40c3866a 0x3c614c80b681c3 0x2da07dc297016d 0x159c05b4103836e) (w 0x58e2b480b68247 0xd2a0cbc559016d 0x93c05b41b7845e 0x19e03380b683d7))) (q (q (w 0x2da035c22f00d5 0xd1405b41f1852a 0x19603280b683e7 0x2da0ffc223016d) (w 0x17c05b42178516 0x1a603480b680bf 0x2da10dc9df016d 0x1d405b4223851a)) (q (w 0x8fe1b880b680eb 0x2da122c8eb016d 0x20b405b42479176 0x8b611680b68497) (w 0x2da126ca7b016d 0x203c05b424f92a2 0x44e08980b684d7 0x2da136ca97016d)))))))) (q (q (q (q (q (q (q (w 0x1fc05b41c38386 0x9e653a80b680ff 0x2da0c7c18f016d 0xf9c05b428793c6) (w 0x8a611782288517 0x2da117c963016d 0x174c05b412d825a 0x10602080b6851b)) (q (w 0x2da14ac733016d 0x1b7405b4297903e 0xa761d180b68533 0x2da158c587016d) (w 0x253c05b42b588f6 0x8ee11d80b68597 0x2da0a0c141016d 0xa6c05b400d801a))) (q (q (w 0x5460a880b68537 0x2da0c8c191016d 0x5405b425d84ba 0x2de15f8140802b) (w 0x1c1a144c28910e1 0x1c043898719005e 0x62e0c5820c85a3 0x8363a4845d108d)) (q (w 0x24ea169c4210945 0x8216bc11f030a 0xe641548471094e 0xace2b782b285b3) (w 0x45422383d70835 0xb6e24184a50966 0xb7e0be80e10271 0x3a2171c41f0fb1)))) (q (q (q (w 0x1c0c3b242e987be 0x28e051823e85ef 0x1bc0e7805300d1 0x7c4125817f125a) (w 0x1854043406985f2 0x5fe16b80b8810f 0x26740e7c4ef1109 0x1dfa11fc6071476)) (q (w 0x92e1cc82f9121a 0x70e03289750385 0x98a16bc0e10eb9 0x5bc08280ff00aa) (w 0x3c22a8852820b 0x3e174879b0fe6 0x271a0bbc1770eb9 0xb44e1400f801e))) (q (q (w 0x3c174879b0fe6 0x74e0e9875c801f 0x34422d89cb01fd 0x3c33986210e2e) (w 0xd3417c81c10fae 0x1b0c16b426390a6 0x25444a800f04c6 0xec41d981c10fae)) (q (w 0xe5a131c2f90546 0x95c1378155023e 0x64c055820901fe 0xaa416482bb117a) (w 0x25444a8023001e 0x8e17c81c10fae 0x6e40d781b5036d 0x4407f8209023e))))) (q (q (q (q (w 0x1c5c38880d10392 0x14b401186730c42 0xec41a68263111e 0x1f5c17c82a30766) (w 0x2544df800f0382 0x116c112888e801f 0x1f5c00b88a70a42 0x208c04a88950382)) (q (w 0x26fc0bb8853001e 0x3c1ef879a801f 0x4619181d2801f 0x3e4e3800f01d1) (w 0x8e3c488dd0fc1 0x8da04ac053077d 0x13a4074c42d02e2 0x12c0074155801e))) (q (q (w 0x6be44f80ba8097 0x99c0dac5b90f1d 0x6e622a8788836f 0x27ba05bc287016d) (w 0x5c4eb41c18c1a 0x30c037819083a7 0x1eec13a87d48413 0xad4081805a844b)) (q (w 0x21c2081c19100b7 0x2082131c6110002 0x1d213ac7bf074e 0x8ee1cc80010476) (w 0x155c211890700f5 0x14bc0f742878926 0x17f40a182290722 0x13842d78a9d0a86)))) (q (q (q (w 0x23bc44f829b1316 0xa1c2cd84930112 0x1e3a044c5790aae 0x84c044408b8116) (w 0x50e03e88168113 0x2262bc80890bf5 0x1d720f7c48504f5 0x79c43641f383e6)) (q (w 0x22a422a845b0362 0x29220d8c0890b62 0x123c2488ac908aa 0x6c604481b103cf) (w 0x13c411c42138aca 0x81c2cd42298966 0x115456f42078b02 0x81c247816f041a))) (q (q (w 0xf1420f85e50452 0x6c610985b10362 0x12ba103c2930ab5 0x81c08a805104f6) (w 0x1460d880890bb6 0x6a20f7c5db03dd 0x108c45185ff0926 0x7ba028c1b100a2)) (q (w 0x13e42ff41a98112 0x79c0d481b10216 0x14604480510aca 0x1204044c45b1491) (w 0x17a2085c5650b62 0x42c4f585db04f6 0x6a612580ba8217 0x2a72044c0890c35)))))) (q (q (q (q (q (w 0x172a0d8c25f0682 0x6c43ae41e78306 0x148c4b0410b8216 0x20740b888708363) (w 0x81e0b7892883df 0x50c3ae84bf0c65 0x83602881548287 0x155c2d881ef0286)) (q (w 0x7ba109c051001e 0x144007842d041a 0x16c40a1420d8216 0x84c0908565041a) (w 0x16bc028800f0216 0x4860b5875c8217 0x20ca0a1c155102d 0x115c3ae8adf094a))) (q (q (w 0x11c0b8807d01d6 0x14400781ef0286 0x11e2d8810b0b5e 0xd0409a802900d5) (w 0xa423984b28053 0x9141f584af0846 0x42c242804702fa 0x129425940298eba)) (q (w 0x108c0bd84ae80a3 0x1f6197875c80d7 0x180a0a1c57d09bd 0x12cc45181150b06) (w 0x104c524415589e2 0xf5c0a181550906 0x22bc24789f10d52 0x7a0a1c46308c2)))) (q (q (q (w 0xd4444287890cb6 0x5ae2da81558bd6 0x12d421e8057052d 0x93c21183cf07e2) (w 0xf447780af00f6 0x3940a788110836 0x11d416d85b90896 0x1c741f58483094a)) (q (w 0x15e4268749104a 0x2494155890302c9 0x53e2e8860f0b76 0x2bc0bdc1130eb9) (w 0x213441280eb007a 0x83638e89f10b6a 0x2ac1e4814107d1 0x1bfc47a82c30eba))) (q (q (w 0x16620a0c32507d6 0x5042f6856f09da 0x58c2e8860f0b76 0x73c16a4141815e) (w 0x15bc2f686fb0dda 0x8340a0894b0b32 0x88c0b187f9083e 0xae419280af029e)) (q (w 0x213420988250e3a 0x125425589f10b6a 0x3c2e8860f0b76 0x118407587a1091e) (w 0x5062dc803c815f 0x2be07589f1015e 0xfac057810b10a1 0x34c25740af88c2))))) (q (q (q (q (w 0x27c42308413083e 0x27c423084b08217 0x2be0858811015e 0x2922085c5b113e1) (w 0x123c252800f02aa 0x42c42880af08c2 0x3ac4f885b50f42 0x73e065875c829f)) (q (w 0x1e840a780e507b6 0x2042072c0eb13e2 0x184433782df023a 0x984007860702ca) (w 0x4443fc82ab063e 0x111c08383d70eba 0x214423084a508ea 0xf442687a10216))) (q (q (w 0x16d413480eb0b72 0x3964f880e5087a 0x16d4085815510a1 0x2bc0728a4913e2) (w 0x1e8423084e0823b 0x474007415581d6 0x2bc0728a4902aa 0x144c02b8a4881cb)) (q (w 0xd44442816b0f12 0x53c22383d703ba 0x2bc4f8846109d2 0x17ac07280eb0f42) (w 0x27c44b2810b10a2 0x1aa41eb826080af 0x118402b80e5801e 0x3ca02bc0eb0f42)))) (q (q (q (w 0x16e41a6803d064a 0x185423a8a4902da 0x112c40883d701ce 0x11840a1848f0d52) (w 0x214405787a113e2 0x3ac02b87a50216 0x3ce192830481cf 0x44c117826d07b5)) (q (w 0x1d743fc817d002a 0x5618a831f0652 0xf3c1ed80bd0879 0x47619785b502b6) (w 0x1704121816512c9 0x25920a1c2a90c0e 0x474089814f8c22 0x292415486070eba))) (q (q (w 0x540a187f902ce 0x39c00780f31022 0x1e8408588510f4a 0x27c4230805701d6) (w 0x196c4424015815e 0x27c400a814080af 0x11844f885a901d6 0x11640c18040802b)) (q (w 0x1342057c0150e92 0x7fc08140e78652 0x1944ba84cd0016 0x211c14e83db0792) (w 0x5d4089823b0e2a 0xc5418f875d0ff2 0xbe40a8400b8f8a 0x144c42680230546))))))) (q (q (q (q (w 0xa8408f40f38b6a 0x15c011806905f2 0x90428985b5109a 0xb2415482bb0326) (w 0x5d414e40238e92 0x22f405583db0046 0x9043a482c901e6 0x8fc4b2402382f6)) (q (w 0x15c15786ea80af 0x209438e80230ff2 0xaa415d88bd0c0e 0x110c27e80348047) (w 0x51412d84cf098a 0xd61b286d1031a 0xd43fc824102fd 0x1e2417c82a9002e))) (q (q (w 0x384039896e80af 0x15c229875d1092 0x19cc481866f0c42 0x181c05788470046) (w 0x1d243c482f9110a 0x5d43ae4023802a 0x15c53f802280af 0x1d2400580af108e)) (q (w 0x1f144428607002a 0x78c22881d08017 0x51c2a885b5108e 0x87c16789690a92) (w 0x17d431089030de2 0x13440cd86731166 0x5c412851d013a 0x213419485d10bb6)))) (w 0x1f1415486070c22 0x47 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,995364242830393397),(1,21270224108091135279036919809000701958),(2,14228562004),(4,100616656592982),(5,58337312196298270103232556),(6,9408681737044121247788),(7,2080894),(8,1139456889307177005),(9,128657491853511),(10,589849),(11,974901),(12,60480052191273),(14,1387146622408237061),(15,129204898570342),(16,103366307348534),(17,445696802149668599414353403945),(18,57732997045113125986312340),(20,2072672),(21,824251650809847895),(22,100616656592993),(23,106115154387097),(24,2555858464787174035735602555764742),(25,824257699197952052),(26,34896853230242881686000655088299340596160999342120),(27,589390329264606280287106192309975546863640),(30,12080840756),(31,1135009372758876221),(32,58336574331038922220937260),(33,140198873473065),(34,869299194304995488),(35,16980115552),(36,7084238822330750910504),(37,120404979794016),(38,12080611380),(39,1135023662853587028),(40,990912328974467168),(43,12953329817),(44,824251650809864295),(45,56825786176067840299278380),(46,38690238382116451589201965),(47,86321394720812),(48,130857454641328),(49,64986551962798152255479952),(50,86321126219820),(51,112710479093804),(53,120956816334944),(54,1134977483164008549),(55,102816082649132),(57,421985861899320988885035920265238202998837),(58,435803255584167921488086081580),(60,9298023808194401697837),(61,11678236816),(62,12953559227),(63,815244451823951916),(64,869295895300407456),(66,122059750637664),(67,14020088501502380302381),(68,128657491919052),(69,524941588980467221135763341372),(70,106115691372688),(72,7121298999747529859239),(74,7342565338744137859209),(79,309504959495711182305943158790),(81,7121285486197787639852),(82,2535571102215730766344075073740806),(83,117659959255191),(84,70377267855463),(86,1053963819376672864),(88,810740851927334964),(89,207993875130454222513822023684),(91,64382236712510170258890796),(92,869299194305118304),(93,7121298997547969486944),(96,68726389776481),(97,103916399468588),(98,316950432973880953748131848233),(100,115457101809208839960903742),(102,14295670933),(103,11275149415),(105,12953329760),(106,1711437685778513980),(107,15301640217),(108,116555279802452),(114,14429438048),(115,11363757329598632009769),(116,125357211508821),(118,14227767348),(119,16979787800),(120,11879653420),(122,8560320675132556468377),(123,824251650809847880),(124,38388006724525521289560086),(125,97318121644076),(128,11437512780695071793171),(129,539798683283541252770135842860),(130,55617339994323173896257632),(132,32644797613770723289374765),(137,102815277228076),(138,106114550341728),(139,100616656592981),(141,833265441161150488),(143,106115691405456),(144,10805829728),(145,16980484140),(146,14832853088),(147,121510733471942),(148,138548666663009),(150,477902286077384006810618495020),(157,8449572661638120054837),(159,1062975420101042345),(165,63475281926146218212527208989859954790),(166,105015038714000),(167,527401147047835649502240718893),(169,14093889002893778599998),(174,57181517652033),(175,14462684238689358585862),(176,62870636594534725597626501),(177,15906480172),(178,1020101282683417014855480549426),(183,95668317397088),(184,1026937271796539457),(187,10805780576),(189,12550692908),(192,88520954880096),(193,106113677860960),(194,106113677795424),(196,71947061722376946686559051478896926726),(197,574459795531526292528778248295),(199,66497856896835771717287980),(200,539798683283541258268901998636),(202,869294244153262124),(203,15906725932),(208,7121231435306416414822),(209,4612149944718035689517),(212,58337681351871520808796200),(213,981886983952621701),(214,7121271975399778410649),(215,7121298997546761527392),(216,11275149413),(217,70375522623529),(218,99517077291048),(219,12148080680),(220,11275001896),(221,7121271958905895845984),(222,15237542090670196015154),(223,8634058127777096007764),(224,8523677793),(225,567033364406015486306452283436),(226,1026919682362613907),(227,105563317608512),(229,69827377569833),(231,14295408773),(233,12215287927),(234,623988277804180847515549540405),(235,10201342024),(236,96218610196582),(237,100616656707686),(239,563014831520096297),(240,100067035119783),(241,1135023660840230984),(243,7121289985950198472800),(244,15906676780),(245,8707709976288884260908),(247,1026937276158959716),(248,106114751733804),(249,16980090924),(250,954832945695694908),(251,92367298920488),(252,11806353092076122857503),(253,1148524020469407897),(254,15301640279),(255,129205167022124),(256,1053962173263577112),(257,1026890542417977385),(258,14227873864),(259,64986551989824697419333728),(260,4422028337578875884419033611730988),(264,3547451),(266,92919336927334),(267,106114751782956),(268,1148521271623278762),(269,66497856761725583470239788),(270,8707921676258501705872),(271,1396146124611698710),(272,14811038588914364720594950),(273,11879563308),(274,1135012671428919348),(275,14228324449),(277,70375522770997),(278,465521676315952694070445441068),(279,66498779238544706290884652),(280,117108189331480),(281,69827377815593),(282,10201522200),(283,12885598272),(286,32644797613785567904186404),(291,106114751643692),(292,12953460780),(293,869296443176157224),(294,130306758639660),(299,869287647083921553),(302,626469599635504000322371829804),(304,140202161782880),(305,37887480817317776366187078114919989293),(306,125356406022196),(307,11274985512),(308,15302434957),(309,869294245227429932),(310,8043699253276222578732),(312,117659824365620),(314,9298154425228381814848),(316,1058449279075696684),(318,163421989087109479419942584324),(321,38690312263668339139059757),(322,12080291892),(324,125358553890916),(325,507612847020255638760138440748),(326,1071986465028489260),(327,130855642210348),(328,7121289990349184696464),(330,129205166456876),(332,1058450378587349036),(333,1071986467646193708),(335,15368618056),(338,105563317854232),(342,207993875831552096154192756740),(344,7121289990349184565292),(345,1044943972651024423),(347,32040039520045926950993986),(351,8117553784117240504468),(352,1026937274548166740),(357,981888085410471980),(358,1753173),(360,288260065650212871),(361,76170481078503498654556257),(362,14020097521898660306997),(363,12953559084),(364,106115086327859),(366,869298094525046944),(368,968376734759198867),(369,1044961021390094432),(370,2596457946921958837509613693607972),(379,1139539363417817152),(409,125352849416233),(413,12953559221),(424,139646365671449),(427,3568293473951001783872876796633421469012328454),(430,563014831385944129),(436,309516445692932055387276156969),(450,70729687574825176061419653),(458,9371810785588483047585),(474,1603406818917769252),(481,316950432973885457347759218724),(483,6789158511833712345232),(487,125358017388676),(491,1630311),(492,1753287),(518,121509793472608),(520,15368519732),(522,114912656490593),(524,68726456590391),(525,11745435750),(529,14026940512),(531,10256772556582583205911),(533,14499546213186808733714),(536,12214509622),(546,69827377823809),(572,14020102025497549692988),(577,121510733455456),(580,121510733455484),(583,140202699579488),(584,140202699612256),(585,140202699120736),(586,122609976205408),(589,128657693253756),(591,1135035763789889620),(596,106114751733918),(598,479175728945957366103030450852910527152158),(599,120960239009888),(600,122060086550624),(601,122060555944032),(602,999920077515260000),(603,1004422578033639521),(604,1144036915529629793),(609,1144036915530088606),(614,66196547783655892404306060),(617,106115490046105),(618,83571407069208),(619,309516445619311716127276900393),(620,68726456590389),(626,115457138711701986000511035),(632,122060555821152),(639,38690238368600704434978861),(644,130857454583910),(646,1071984267951915110),(648,130855172620390),(651,64079857665637325755564116),(652,7121271958906030162016),(659,15638241382),(660,1031433178601300070),(661,15637749862),(663,128108406833255),(667,563014831520391233),(669,8523677761),(688,17114718310),(693,427414925790639929054189556803552567246871),(696,95668317429913),(697,869299193969549478),(702,140203773485158),(703,16040452198),(721,38690238463181244881805353),(724,14832803936),(725,11364032118995359801380),(740,765111928764107804951758430261),(742,14228652096),(746,869299743725199456),(754,120960037683296),(760,14228553780),(761,12147957909),(773,70376663851081),(776,38690312263668338132402221),(784,3383607),(786,1783450743219552262),(787,1765436344710070278),(789,1769972933713297474),(791,3547447),(792,125358553686081),(794,869299193969320086),(800,65893320078453872773988488),(802,3252503),(803,954832948313096257),(804,15237560108916392214578),(805,14811038588914364519153670),(807,1044943977483411558),(813,15301681255),(816,1387177408666705940),(819,1053962173263904832),(823,3383611),(826,309517654655852345188011122724),(830,869295343665283174),(831,2580789),(833,11275083816),(845,3547457),(849,122056529289312),(851,8590786613),(856,1062977069368484009),(858,1026909785281298532),(860,3514721),(864,3449189),(870,140203102093414),(874,70376663851049),(875,15237582615918338859061),(879,954852191243370580),(880,810737003167514676),(881,968374537346556052),(883,11437553318590417379366),(884,130307497607292),(887,1134996176338190460),(889,7708197101385844333972135254269988),(892,855784545856987280),(904,1396149973036736550),(907,1396149973036736534),(915,129208186880102),(919,10201341976),(923,9297888682611179692156),(931,1245281),(942,156),(955,824251650810232934),(976,1753240),(996,1053962173263806516),(1006,70377267830825),(1010,8590786647),(1019,14362787959),(1027,828762947690086502),(1044,11437445230550093045801),(1047,855785096552456294),(1053,1071984266005733478),(1067,70375656841257),(1075,1135035763589218428),(1090,8523849832),(1099,14362091606),(1100,824258247879983201),(1103,12953460894),(1107,68727396433985),(1113,3449141),(1114,15301640277),(1115,140200551866512),(1118,1387141674270367764),(1120,1607818055877279780),(1121,869298094457921696),(1122,122608030015634),(1127,68726456901697),(1131,12886147136),(1133,14362869824),(1135,11363649245956354228269),(1144,14361993288),(1146,3547445),(1153,3383679),(1159,1071986469257093289),(1163,97318120980524),(1168,14227873876),(1169,968375087236587668),(1172,64986551989824697889136788),(1174,106114550341785),(1176,11363757329598632009764),(1180,114852675801898520173576237),(1183,8590786615),(1185,563005483121025065),(1190,125358017388681),(1196,70124745022643749386526856),(1197,846779546565075101),(1204,14020102026598940508220),(1205,14295441557),(1210,56826413320329801267052684),(1215,3137845),(1216,96718751605150747778801712),(1217,1878091758349754418),(1220,1071965574308085862),(1223,15302557796),(1228,1396180759362289671),(1234,119859250946199),(1256,14020102025498287677499),(1262,7121289988698977632404),(1266,15301681193),(1268,869299194036560032),(1269,16980123837),(1272,1736729),(1273,14228324436),(1274,116555279663145),(1275,138552693424252),(1277,70126146975193350909665413),(1278,92369177976872),(1281,106115557138476),(1284,1135012671696379957),(1286,10201243672),(1290,6491148538203333280464840870477855),(1294,819738703655927832),(1295,1736856),(1296,1026941675614929037),(1298,7822234731705210650708),(1302,6789163015433339699345),(1307,1022603456935466900481508827189),(1310,11400619292548458135574),(1314,117111142948957),(1315,7121289985950198505625),(1316,128657491853384),(1317,1387141674270367780),(1321,1031426577638334509),(1325,107598382910851808959569961),(1362,12885696576),(1363,16912449621),(1366,12214607926),(1382,1736801),(1383,16912449561),(1388,9298113878530835587125),(1391,117661972496470),(1392,999917328065093785),(1396,1053967671761666148),(1401,16912449633),(1402,138552827412577),(1403,12080390196)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2480437 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ac139849500f5 0x2ec3ae88490966 0x211c0f18451121e 0x543a482f90bb6) (w 0x15142da82a308ee 0x144c06a896900ae 0x18444268329110a 0x1a600a87490c0e)) (q (w 0x1ae1548607029d 0x3fc3fc832f00e5 0x1d740c180351092 0x1ac423845908a2) (w 0x240c47a88bd0156 0x1bac37a86210cde 0x8c3c482f900d2 0x5c154800b0652))) (q (q (w 0x221430380150e92 0x108c33e400b8f8a 0x11640c18023895e 0x1f8414f83990002) (w 0x221400589e50a3a 0xc9420840358572 0x14944fa81f510a2 0x1494426800f0b6a)) (q (w 0x16bc42640698a46 0x1a6291852500d2 0x2142035c48b0eb9 0x12343ae40738052) (w 0x2be2db89e4813b 0x1d2206ac5250409 0x21440078351006a 0x1f1429280d50052)))) (q (q (q (w 0x1a44088525015e 0xd64f285b50a4a 0xb9c46185d50171 0x15fc137850c80d3) (w 0x35609c875c815f 0x229a070c0a701f9 0x22342e080f393ca 0x47622f884c8217)) (q (w 0x42e08581418052 0x291a0a1c1fb001d 0xa8c0f341458546 0x5160a2875c829f) (w 0x5920a8c48f001d 0x55600b85d10c92 0x21d200ac4630029 0x118426a415b8052))) (q (q (w 0x5ae222864682cf 0x4f412a818704f9 0x1c44041809b0036 0xe7c45e8a4b0e2e) (w 0x1a6c47a862f1302 0xada00dc35b0c1e 0x54c1fc853108ce 0x1bfc16a85e30192)) (q (w 0x16ec1ad801b0dea 0x52a04dc5d10c1e 0x183c2dd86ff00b2 0x1643bb413d85e2) (w 0x9dc4fd86df01b6 0xbc407a860f073a 0x26c3f3813d0d36 0x1c84415851301da))))) (q (q (q (q (w 0x17442f580350f1e 0x16441740db8c8e 0x1f9c17880db069a 0x191c41587210136) (w 0x17ac01a878f01da 0x1f2a02cc4d502d6 0x16206dc3250b6e 0x18c432380db13e2)) (q (w 0x1fe03f875c80b3 0x36e30c861502b5 0x3d616182ad0575 0x1a9a09ec06f0431) (w 0x36c43880ed01b2 0x36e2b0800e81b3 0x2484366826107b1 0x16602c800f01b2))) (q (q (w 0x16206cc0c30eb9 0x146c0148875119e 0xb4076c059108e 0x52c11380ec8297) (w 0x14740ae80ec8297 0x52e0a5878f00b2 0x164423851b127d 0x52c3f380ed0c32)) (q (w 0xb3c12a815e80b3 0xb4c0b040ed9332 0x4bc03d82230222 0x52e2b8806512ea) (w 0x4e20a9c45900b1 0x1bbc2b880650296 0x30c007800d027a 0x70a006c1130e6e)))) (q (q (q (w 0x114c09d40c38186 0x7d406186ef05c2 0x44c006873702e2 0x11743ac875d0732) (w 0x87c389400d80b2 0x15ca01dc0390076 0xe12048c2e70122 0x1bba061c28b0532)) (q (w 0x64205ec0cb017a 0x19409b8149099a 0x2dc377822f0572 0xc9418a89f7017a) (w 0xc8c1cc8a090226 0xc2406140cb8eba 0x44c05e80b70dde 0x30c02d80ca8187))) (q (q (w 0x19411781370292 0x27dc05e80b70dde 0x28240898325062a 0x30e191875d0732) (w 0x19426682b90205 0x44c05e80b70dde 0x127c0ff875d062a 0xc944fb842d0186)) (q (w 0x32e19183991412 0xc3c09788b70729 0x1dc038810d12b6 0x30c24f81ff0196) (w 0x2f405b86ef00ca 0xc9418a89f7085a 0xc8c1cc8a090226 0x19408140718eba)))))) (q (q (q (q (q (w 0x9e4136810d0dde 0xae41f683f303fe 0xc941918113062a 0x1de1cc8a090eba) (w 0x434033820900f5 0xafc10d818f10ce 0x2b205bc1130e6e 0xae405b849b001a)) (q (w 0x1d741928323062a 0x1dc03883991412 0x4441fe8866801b 0x5cc07d812f012e) (w 0x1cdc02f80550436 0x1bc02d40978226 0x434377807b00ca 0x2b202dc113021e))) (q (q (w 0x16c0c7849b02a6 0x1cdc03b800d012e 0xe64504811300e2 0x1d741928323062a) (w 0x16c40a98028801b 0x11c446400d801a 0x11e1cc86150c32 0xf6202dc491001d)) (q (w 0x1c60048529087e 0x205a03bc0291041 0x7d402c409780b2 0x2de17781ac815b) (w 0xd205ec00d1495 0x183c27240358086 0x176194805c8087 0x412061c5d10191)))) (q (q (q (w 0xca426b40c985e2 0xc612c80308197 0xb9207dc60702c9 0x17e40074103801a) (w 0x44e2bc800e820b 0x3a09bc581001d 0xddc007413986fa 0x4f61c7800e8277)) (q (w 0x3a0a4c38d001d 0xe04007414b86fe 0x5761c5800e82b7 0x3a0afc389001d) (w 0x124c00741618afa 0x5ae301800e82cb 0x3a0b6c5fd001d 0x17ec00741718bfe))) (q (q (w 0x5d62f584c2801f 0xe5a0bec5eb0971 0x17ac1c9417f8bd6 0x43e087875c830f) (w 0x1d72086c10d0eb9 0x12743ae41118222 0x19e033875c831b 0x1d7205ac0b50eb9)) (q (w 0x5e43ae417382e6 0x4ae095875c82f3 0x1d7205fc0bf0eb9 0x17c3ae406580ca) (w 0x5a60b4875c80bf 0x1d720c7c40d0eb9 0x4c43ae41338266 0x4d609a875c8263))))) (q (q (q (q (w 0x236a097c12f0eb9 0x4dc0a641ad82a2 0x3c27881710966 0x70e09b816c829b) (w 0x536241805b0299 0x3c08984b10ccd 0x65c14d414d829a 0x13c4090807a83a3)) (q (w 0x55c0be41218966 0x16a421e4157889a 0x230452d417d92d6 0x2a9401441dd833e) (w 0x36c0d6800e83c7 0x67c1e188850c26 0x67e0f188210a46 0x6b611b85b5012d))) (q (q (w 0x4c400380d91189 0x153413483cf01aa 0x16a42f284b3033e 0x5dc410896b02fa) (w 0x6b440e81e3154a 0x4d20cfc8d70b9a 0x36c4c4413580be 0x78e29586b0835b)) (q (w 0x4bc0f581c50231 0xbe402b83b283eb 0x7fe102802883f7 0x16c40ff845f0051) (w 0x17cc01282c683ff 0x1a619d8068804b 0x2e41d98025113d 0x1ea012c1830676)))) (q (q (q (w 0x20205cc15b0296 0x454351408181a6 0x2922102c14b0172 0x5bc22d808508de) (w 0xa8c0404209826e 0x2832109c2f3041b 0x2b3c3ac421993e2 0x16a410c80048437)) (q (w 0x87e0098510800b 0x83601282f50419 0x16002822385ea 0x111a012c2f50049) (w 0x544007422982a2 0x214422d8874845f 0x108c05c816a8473 0x60c0a880850b16))) (q (q (w 0x116c3a7886d012e 0x8ee2d4801508aa 0x8bc29e858b0411 0x211c22882191092) (w 0x8262d4823b080e 0x5b2045c08b10e1 0x42c40e423b8292 0x59444f410b8fda)) (q (w 0x1554318423f82d6 0x25c22d88111492 0xb6400f82c08483 0x196c13282630002) (w 0x140448555032e 0x181c44282410732 0x162038209024a 0x1200fc19f0f09))))))) (q (q (q (q (q (q (w 0x2c3f040058b52 0x67e29587268113 0x14120c5a90471 0x9162cb82438052) (w 0x2de17780b7035d 0x412120c0290481 0x2142cd846f02ea 0x43c09940858486)) (q (w 0x93e13480d482eb 0x5f212ac5b10c61 0x1b4446424f849e 0x1b630785bb04aa) (w 0xc2a12aca2101a9 0x2fc06a406f80de 0x36c0b640bf80ca 0x97e15383b084b7))) (q (q (w 0x986284822f07b1 0x98e42885c10c15 0x9b644684190fd9 0x96a13bc16515c1) (w 0x44c0b642798172 0x5ac0a8827084f7 0x17c03d42718f8a 0x364086830c84fb)) (q (w 0x1be0af806e821b 0x1d52143c15d0219 0x1bd44e840d781ae 0x9b442b8189014a) (w 0x11c41a872d0bae 0x22023c7ed0bb6 0x22d402c41fd83fa 0x1ea136c5b900b3)))) (q (q (q (w 0x4520b7c16f0d46 0x85e1d583ad042e 0x5a40bc82470521 0x4e404841698562) (w 0x167421182788123 0x19435a428b81b6 0x63403380d480cb 0x15bc00c80da80cf)) (q (w 0x12d4002859a8523 0x5ac0b281ae800b 0x41608284b4852f 0xeb41d9815b113d) (w 0xbd419d829980ae 0x21604284ae8537 0x1d5417a811d0419 0x836136881d002a))) (q (q (w 0x91a0a1c9eb0285 0xb2c35a426d82ca 0x354088810f039e 0x91a088c05f026a) (w 0x44408f83af021a 0xb5c45a88710b52 0xaf2086c81d01a6 0x41c05583030cfe)) (q (w 0x2e402f813501aa 0xc7c2eb82ab05ae 0x504446820d0fa2 0x1043e84111869a) (w 0x73e0a0888d041a 0x44414ec249075d 0x1f4400081cf0c0e 0xb5c0a0888d041a))))) (q (q (q (q (w 0x25ac1274111903a 0xb5c06b81cf8b52 0x434402811110e2 0x192086c81d01a6) (w 0x36409980d5021e 0x16602c810c80cb 0x27a032c17b00c9 0x20d439682c9008e)) (q (w 0x194402842d001a 0x5dc02c85a912d6 0x1f4408680150eaa 0x11e0a0888d041a) (w 0x17c04786410261 0x5dc02d814900f6 0x2854110410f82b2 0x84401a839f073a))) (q (q (w 0x1bfc128826f0d36 0x43c02181870b9e 0xd340ac80470fda 0x341cc80170e5a) (w 0x12cc25584af0c2a 0x19440285d70556 0x5dc02c85a912d6 0x1f4408680150eaa)) (q (w 0xd60a0888d041a 0x11e02d827b15d1 0x20c12981ed0c95 0xe7415d8a150602) (w 0x1a6c47a8211073e 0xd5402185cf0dfe 0xaac2eb8035008e 0x12ac1fd8065100a)))) (q (q (q (w 0x25ac0be84b3095e 0x1d540bb80590b52 0x43400a800d0c2a 0x50444680170e5a) (w 0x1be201ac20d0fa2 0x91a021c2f1145a 0x1661d6804782b6 0x26a01ac11d0069)) (q (w 0x2e40b64065801a 0x16c57484230226 0x5f425784b307f6 0x474041c0570b52) (w 0x4c402980e08137 0x12cc13483cf02a2 0x5f408587950bca 0x26c4b581770b52))) (q (q (w 0xa2a029c11d131e 0x35a04dc2a30a56 0xccc3ca405380a6 0x192070c141111a) (w 0x1cb440e81ef085a 0x1f440a0888d106a 0x41c0984065841a 0x10f4068826901f2)) (q (w 0x263c4b585a90a32 0xbe40a2807d100a 0x223401a80e100ca 0x5dc02987ed0282) (w 0x3ca01ac11d01ae 0x1e540a0888d002e 0x14e40e820d0fa2 0x14c4c7808301ad)))))) (q (q (q (q (q (w 0xd408b828880a7 0x10a032c87100a6 0x5dc4b580c90292 0x14c03280150eaa) (w 0x2232021c11d006a 0x1e5402181410666 0x540fe87548087 0x70a01ac043006a)) (q (w 0x57403d404382be 0xdc1d0405384e6 0x54405340378d36 0x8ea032c4b301fa) (w 0x199c03d80650226 0x59402d8423004e 0x179425984af079e 0x16a40bb82690262))) (q (q (w 0x8dc04b817d12d6 0x1bc13e80d4804f 0x250c1424065850e 0x1f944244083806a) (w 0x106422d87e10dc6 0xd42f985230c2a 0x20e13380270106 0x16c06c81ab0261)) (q (w 0x73c13483cf02ca 0x16a40bb85e50966 0x25c053c17d12d6 0x1bd437940838106) (w 0x67413f80370d8a 0x6dc3bf4037864e 0x6c402e80370193 0xd401386150106)))) (q (q (q (w 0xa4553402781d6 0x1c02188c4806f 0x5941e7813100f6 0x12cc2f282690846) (w 0x16a44b5817d095e 0x9c0bb8037012e 0x594021807a804f 0x10e25784b30846)) (q (w 0x229a041c02711ad 0x117407789f7046a 0x1d62068c523085a 0x250c01e40d781de) (w 0x5406b403d806a 0x25c2dc803d01c3 0x9c01a808301a2 0xf400a873a807b))) (q (q (w 0x36c1464027804e 0x20e0ed81ac807b 0x5c2068c1510299 0x14e0a8822f00a6) (w 0x115440c80d10b99 0x1fdc2e740d19022 0x1bc03d40ef8c2a 0x2922037c0d9050e)) (q (w 0xf40cb81630096 0xf607785150a42 0x45c01e845110fd 0x114404b403d812e) (w 0x1a8a01ec03d15be 0xf5c13b404b8302 0x12c09b80db00f6 0x34401e8151045e))))) (q (q (q (q (w 0x25a01ec035004e 0x167201ec03d0432 0x20a077c0db0a56 0x622041c3d901ee) (w 0x10642eb86f50a2a 0x1f8438e87f9010e 0x12c0298615064e 0x544068803508b6)) (q (w 0x9c166843f0012 0x86401e8097154e 0x29c013c029012e 0x10c03c81ce807b) (w 0x10e01381770b52 0xf2029c5b9004d 0x1d2201ec0530086 0x1d6411886150456))) (q (q (w 0xd40688027007a 0x73a013c029002a 0xeca01ec02701a6 0xf417d812d008e) (w 0x9c06982d70b72 0x6ec1fd894c807b 0x25ac177817d095e 0x482021c5a901a6)) (q (w 0x35409a80b5118a 0x74410f404780be 0x644148842303c2 0xbec0238125031e) (w 0x52c123805f0766 0xb2409d815b0172 0x34c14e82d701a6 0x52c023405385ae)))) (q (q (q (w 0xb5c069813b0172 0x1cec000829d00f3 0x14c043c78f0efe 0x14e16b80d30732) (w 0xbec03c852f0489 0x34c0ad82470766 0x5aa03cc02705ae 0x15bc03c83af04da)) (q (w 0xb5c16480d30032 0xe640298087004e 0xb5c164803d01a6 0x16c1004053804e) (w 0x108c14781d1000a 0x91c04082f50522 0xa74069815b0172 0x20203cc2d701a6))) (q (q (w 0x14c03c811b00b2 0x9c1cc80d305ae 0x1e60a8808480a7 0x56c05c84230096) (w 0xf411c404b8306 0x5840b6403d8592 0xf6029803c8103 0x108c44f80790009)) (q (w 0x34c0ad80b90522 0x16c0df4005804e 0x77421a84b3095e 0x32c194808108ee) (w 0x148c2a681a30552 0x16e01a85f100a7 0x23d4073829104e1 0x5f41e084f70d8a)))))))) (q (q (q (q (q (q (q (w 0x148c2a6802500b6 0x9c0698035033a 0xebc148823e80b7 0x34c029873f0676) (w 0xd40d1825a80a7 0x1402d80530462 0x1601a803d004e 0x12e0ad889f0095)) (q (w 0x14e0a884550f21 0x36c025816b0f12 0x1cec012877f0346 0xf40138035000a) (w 0x54422a887e800b 0x12c148816b10a2 0x1406b80270f32 0xe6409c8020800b))) (q (q (w 0x85c1778020807b 0x9c1cc82d7007a 0x34c16b83ae807b 0x1d0409c805b8492) (w 0xf60028027007a 0x9a03cc0df0c69 0x943dd40818096 0x1fa422a87e0810f)) (q (w 0x29c17781ae814f 0x11dc259816502a2 0x60c2a683290cea 0xd40ce8523004e) (w 0x1f1411e87cc8197 0xa5c0e4806301b6 0xcec05b81af04be 0x32c04382ef075a)))) (q (q (q (w 0x9c0c1854d000a 0x20401a803d033a 0x5942c784b480c7 0x4040c1af052e) (w 0x6dc3bf80430f1e 0x1e0409c82ef0762 0x9c1cc818300c6 0x5443d04043800a)) (q (w 0x4dc11d40638966 0x19d423b8063022a 0x674291854d0652 0xcec04840638e76) (w 0x10c3a080630e7e 0xf40028027006a 0xec41208080807b 0x1fc40c1813905de))) (q (q (w 0x9c002803d01ae 0x108c0424005802a 0x2e40c2815b0952 0xf6013800502a2) (w 0x10e103812b0241 0xf601e8205004d 0x18e1eb82290f41 0x9c00282f90136)) (q (w 0x20406983b08103 0xf400280270546 0x54c55240058052 0xf65528004804f) (w 0x20604b84590009 0x173a037c17300dd 0x185c353408583a6 0x2bdc04dc523010f))))) (q (q (q (q (w 0x2de01e8005006a 0x148c22f893f0fc1 0xf401a80050c2e 0x1406388988197) (w 0x2de05b80cb0102 0x2dc29182350b9d 0xf400280350c2e 0x5c30c86d4816f)) (q (w 0x32e00280350faa 0xd4291893f0fe1 0x2bd2068c0050c32 0x31c06882eb1246) (w 0x1405b87590196 0x14341803d0102 0x2de23080048103 0x1bc03240818102))) (q (q (w 0x11642d8809680cb 0x204063c00500df 0x3c09e84b68103 0x972065c11302da) (w 0x3e0b6800f02b2 0x192068c5b102a5 0x2c206fc0d912d6 0x3b2079c07f127e)) (q (w 0x36403240ed8736 0x3ca032c96b0f7a 0x21c11880870c2e 0x254105408782a6) (w 0x26408081c9035a 0x2ca04ac0db1076 0x69c0cc8095104a 0xec45e80bd0326)))) (q (q (q (w 0x1bac37a862111ea 0xb240068017085a 0x40c1e08a44812b 0x37c3fc40998c2e) (w 0x27442f380b388ee 0x340788617012a 0x114c0048aac81b3 0x12b206cc0d901bf)) (q (w 0x18ac1ab86b301da 0x114c41280a50166 0x1ae434c803b03f2 0x19cc33d88b30c42) (w 0xaa404a80bd08f2 0x5c21686170592 0x10742a58547001a 0x36c06c85450b32))) (q (q (w 0x36427780df01e2 0x25629085150a26 0x63403582950f91 0x1f0404f80650f7a) (w 0x1fc04a870f0162 0x14843a4851503ca 0x1401a8153010e 0x14579803d0102)) (q (w 0x44c0074065816e 0x48c0f985e905ee 0x274065400f8592 0x48c0f985e905ee) (w 0x3c3ed8049087e 0x20400281c703ca 0x1403280d100ca 0xce0198224801f)))))) (q (q (q (q (q (w 0x1864154809909fd 0x12606f854d034a 0xcc024861904c5 0xb43f8406582a6) (w 0x54c019804900ca 0x20c21f8008805b 0x16e404b40498fc2 0xf4016845900cb)) (q (w 0x20401a8005001e 0x3e06380050e8e 0x22a016c9590315 0x1422c80110b62) (w 0xf6309805c8023 0x24b412f807900f5 0xec202ec2ef0272 0x50c34140798526))) (q (q (w 0x4203dc00f000a 0x3c4f581e509a6 0x46002807b15ee 0x117c42881a30091) (w 0x312024c68315ee 0x2bcc2a686130652 0xd40088af70092 0x46007829b000a)) (q (w 0x4400285b1044d 0x12406081288093 0x460088005006a 0xeac1d981790171) (w 0x18412b84148093 0x14ac06d82a301de 0x186008800f000a 0x1ee3c7802f0fcd)))) (q (q (q (w 0x1e24423896b00c1 0xca40a2879880c3 0x117c0304081862a 0x75a030c00508b2) (w 0xf409440838a42 0x7fc01a80050106 0xf4579406180c2 0xd400280610a46)) (q (w 0xf60028af703fe 0x23c1d982c5041d 0xa8c2ce82790126 0xbcc00880db0a56) (w 0xf40db803d001e 0x3c14d803c8023 0x6ca030c1ff0436 0x24401040838c26))) (q (q (w 0x20c043c3990676 0xd4008803d001e 0x7d2008c00500c2 0x56c05c824700be) (w 0x4400782d70276 0xb5c0f881fa807b 0x7fc22c887480c3 0x93401e4083800a)) (q (w 0x2e402f80d50912 0x15c16b8249075e 0x44041896b00c2 0x4a4002403d801e) (w 0xf604185b1007a 0x166024805700b1 0x1d6417a8a030531 0x3c008803d0b66))))) (q (q (q (q (w 0x1cea01ec00508c2 0xb5c02c804903e2 0x1d2417c878880b3 0x20e00780350a42) (w 0x184c00786a70495 0x1cfa045c005007a 0x20c045808f8d4e 0x164002803d0c26)) (q (w 0x21202cc011001e 0x184c291800f05de 0xd402c8005007a 0x1401e8613011e) (w 0x16602c80350a46 0x12616b82490091 0x1184008800f00b2 0x1fc0da4059800a))) (q (q (w 0x1d3c066826a8107 0x122041c0830e76 0x16400783990236 0x24fc04340118022) (w 0x1401e8613001e 0x16401a80110a46 0x125410a4005816e 0x4622c8028801f)) (q (w 0x1b4410806f0051 0x27ac010403d800a 0x27ac16e40498fe2 0x15c01782ef0f32) (w 0x14540e0800480b3 0x11b42b5406f806a 0x188433787170606 0x153c1a685d90dae)))) (q (q (q (w 0x42405d88090ce6 0xa8c17c807d11be 0x20f43cc81450102 0xb64024806f0052) (w 0xd4271803d00b2 0x2a9201ec00500da 0x24a2024c00500da 0x21d44b580598836)) (q (w 0x114c17c887f08b2 0x12402b81ff0f32 0x108c0074049807a 0x115425784b310fe) (w 0xa43cc824110a2 0x38401e804902ee 0x1430687dc801f 0x2312024c035007b))) (q (q (w 0x9a41e78131000e 0x5f425985e500fa 0x116c43a896b039e 0x5dc014824110a2) (w 0x1b4007804900ee 0x1c1a003c0e1000a 0x114c55680f50012 0x24c41418459003a)) (q (w 0x1b041da86f511ea 0x1bc4230854d034a 0xd419486071272 0x117c2308749000a) (w 0xca42d1400f800e 0x10e40be80968093 0x69414182c30782 0x181c49c86f511ea))))))) (q (q (q (q (q (q (w 0x1be01a8329000a 0xb0c00e843901e9 0xed437a88f50506 0x181c49c86f10d82) (w 0x15340d28329000a 0xe64168801d806a 0x23d449880eb00de 0x69419489390dea)) (q (w 0x142e886070092 0x1c0400e406f806a 0x124007806f002a 0xd400385d10c0e) (w 0x3e0268007800a 0x1c00282651109 0x11640328007801e 0x17cc066874e801f))) (q (q (w 0x21b406e80fe803b 0x1d3c512805708a6 0xcec00e89dd05e6 0x183449f40498b72) (w 0x114c28b404d800a 0x1d3c17a804d0042 0x7419d83990582 0x1c22c800f0092)) (q (w 0x3e23080070b72 0x35a00ec8850009 0x1b403b80070446 0x1a024c005001e) (w 0x54024404d8426 0x19407480048093 0x3c026806f800e 0x1bc0128006809b)))) (q (q (q (w 0x2872012c04d001e 0x148c002860700d2 0x12402680250e76 0x1c007806f006a) (w 0x55c2234007802a 0x184070400f824e 0x1403680770f32 0x72012c029000e)) (q (w 0xd400a87490a42 0x1c0304049804a 0x54152404d8092 0x22034c04d000a) (w 0x14ac327402b8056 0x2421f83d90056 0x74012400980d2 0xd402688110a42))) (q (q (w 0x1360bb81ce8057 0x14dc01a406f862a 0x229a040c0050b76 0x21600285bb04ca) (w 0xd43f085211109 0x28dc07d4087800a 0x214043835b0552 0x1bc30385d1006a)) (q (w 0xacc061408b800a 0x3ec31089030dce 0x214043835b0552 0x22c1ec80810a56) (w 0x1bc00285bb006a 0x1a4012802b0b72 0xb5c02640098012 0x243c2802b800e))))) (q (q (q (q (w 0xd743c440498092 0x16ec0128049006a 0x382004c009000a 0x2401a8523003a) (w 0x1b403b401d8056 0xd200ec01d000a 0x7430380090fba 0xa43ea4009800a)) (q (w 0x65410989fc803b 0x11741524025800e 0x18c43c2807f0057 0x1401280070012) (w 0x1e640f380e0804b 0x1c16b80290492 0x92c22e873e8093 0x9412480410766))) (q (q (w 0x181c069800705ae 0x1dc020c0050092 0x12600280090c62 0x245c03a81770055) (w 0x1043df8785000e 0x181c01280090c62 0xda012c0050092 0x942918005110a)) (q (w 0x244f98025806a 0xa402780048057 0xaa020c0250012 0x25c00382d7029e) (w 0x2600480250f1e 0xd400485230081 0x22012c4590013 0x22015c035007a)))) (q (q (q (w 0x764494403d959a 0xa543c1819f05f2 0x1ac00780030026 0x14306825508ee) (w 0xb5c4b580670012 0xf444b800700ae 0x1f32001c00908a6 0x15c3bf824b00b2)) (q (w 0x162007c03d12d6 0xc0fb887f05f2 0x20c0048453001e 0x25ac02b8007004a) (w 0xb5c1cc8021007a 0x22001c0070056 0x1c72001c0030e5e 0x7fc004800308be))) (q (q (w 0x201c0e2822c8007 0x4bc03589a50232 0x2341bd805f01aa 0x16e412483a906f2) (w 0xbbc017896b0146 0x3e00382d700ae 0x4e3ac83330009 0x4c39d82ed02d1)) (q (w 0x1c16b803d001e 0x2a2001c1ff0006 0x1454004800f8c1a 0xe0018005006a) (w 0x1454004800f0009 0x4e2308008801f 0x117c41240038006 0x2082001c0030012)))))) (q (q (q (q (q (w 0x992015c00500da 0x3242e7800700fe 0x14004860d0b76 0x2f44bf80c2807b) (w 0x20443f085bb06b6 0x14003828d0ade 0x148427787890056 0xf42e780350a8a)) (q (w 0x18342dd8013054a 0x1e00180050012 0x188401d801b01bd 0x3416a86eb0dea) (w 0x245528009000a 0x4c152803d0056 0xee00380050006 0x3416a801b0de9))) (q (q (w 0xec3c287810e0e 0x1c00982a5007a 0x1b54001802b000a 0x2430685bb006a) (w 0x16c401a800f000a 0x1e0128003012e 0x22007c5b90161 0x22009c00502ce)) (q (w 0x1e2200dc003154a 0xee164800901be 0x3a009c0130035 0x80c064400f8592) (w 0x25c003801b001e 0xc0158013004a 0xec152400f800a 0x14ec00a809b0a42)))) (q (q (q (w 0xd4015800f0036 0x1c0018009000a 0x9400180970b62 0x940018064800f) (w 0x1e1c15480de801f 0x1f04006809b02aa 0x20340368013001e 0x183400383b90776)) (q (w 0x2400280350006 0xa002c5b50007 0x72c3e240078b6e 0x14b400140098efe) (w 0x4e0f48002801f 0xa00aca530005 0x149c001401b8dd2 0xae1718002804b))) (q (q (w 0xa01ac13f0005 0x28f4498400380e2 0x145664017802e 0xf600280268077) (w 0x287a006c00d0159 0x90c2574041800a 0x11408f842303c6 0x11601d807d01a6)) (q (w 0x106c0bf81590085 0x12600285f08087 0x2ac0c981a1040d 0x21b42e486610b56) (w 0x211c3ff836508aa 0x181c17c80050fce 0x12ca00ac061002a 0xf64057817f02b2))))) (q (q (q (q (w 0xa8c021c3b10086 0xbe4069852b029e 0x561cc80150002 0x53c15182410085) (w 0x5417c80d30a56 0xec02280410092 0xfe01f80ac802b 0x894021c00d046d)) (q (w 0x560028015012e 0x54022c0db04c1 0x1f2200ac03b0a56 0x1f52026c125031e) (w 0x72c42340098012 0x16643a878f009f 0x2e218845b0015 0x540028059154e))) (q (q (w 0x25c021800880b3 0x2600a800500b2 0xec00ac0250089 0x75400f40098012) (w 0x260038008803f 0x22012c3270159 0x1ea004c03b0052 0x40114043809e)) (q (w 0xe6416480050086 0x12401d823900ae 0x8e0208009000a 0x24011813904b5) (w 0x1b8405a81748047 0xa5402680bf02f6 0xfc0128177062a 0x1f543df803d015a)))) (q (q (q (w 0x2a940bb4025800a 0x940068275003e 0x1040018023000a 0x9c00a40038012) (w 0x1c00180050046 0x1e402e400383fe 0x7aa004c13905de 0x20a402f86811306)) (q (w 0x9241d7834d0172 0xc15482d70026 0x22428d88848027 0x125410e40158006) (w 0x144259801b10ce 0x15401580290482 0xec4007802f005a 0xc0c182a305f2))) (q (q (w 0xf1a00ac02f002a 0x12bc17780e30846 0x143c780010016 0xa41cc80150f32) (w 0x181c353400b8306 0x2c424887f0a36 0x12401d80290082 0x10fc3d0400b8006)) (q (w 0x6e22a8072802b 0x22200ac0150015 0x6c0dc802f08aa 0x8cc01d800b002a) (w 0x1443a400b8006 0x2c039802908b6 0x824082400b8076 0x2e421180350b3a))))))))) (q (q (q (q (w 0x18c00140158546 0x6a200dc03b0016 0x79400782a3002a 0x12c0b5401f8306) (w 0xa4422a87cd02a2 0x1eec3e2801f0efe 0xbe400a89e8803f 0x4a007c183001e)) (q (w 0x42d4878f15b2 0x4ec05c814b008e 0xe6416b802100b6 0x600785db0306) (w 0x5aa009c27702dd 0x544009401580a6 0x5409b84550f22 0x4e00183d70f12))) (q (q (w 0x110405084270855 0x18941f281bd0c8a 0x20a40a380310c4e 0xa0400b86210072) (w 0x640cd867304b2 0x16f40738369039a 0x33c00980030552 0x4025800301d6)) (q (w 0x29a000c01f001e 0x6c005800101ca 0xa443f40018076 0xf5c03984550452) (w 0xec00580010006 0x2c00d81830012 0x1dfa000c0070076 0x2600080410066)))) (q (q (w 0x2e001851d09b1 0x3e0028001012d 0x23c2009c001046e 0xf5c006845b0452) (w 0x360028003001e 0xdc007800b04cd 0x4c0a9800c8017 0x60028001044a)) (q (w 0x3600781170081 0x16f400481df0039 0x2c002800302a6 0x40098153001a) (w 0x3c0088005001e 0xe 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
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
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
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
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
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
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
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
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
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
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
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
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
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
  intro h14 h28 h44 h56 h58 h60 h100 h120 h122 h128 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2480437 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4057,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1004,(R u101 Z1935 101),(R (R Z3261 u125 125) u128 128)⟩,⟨⟨(R u7 Z340 7),Z4146,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1194,(R Z2351 u14 14),Z3574⟩,⟨(R Z596 u108 108),Z1469,Z2615,Z3895⟩,⟨Z802,Z1589,(R u120 Z2841 120),Z3982⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4077,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1056,(R u120 Z2053 120),Z3322⟩,⟨(R u1 Z402 1),Z1225,Z2375,Z3645⟩,⟨Z683,Z1509,(R u60 Z2661 60),Z3921⟩,⟨Z880,(R Z1632 u28 28),(R u57 Z2919 57),Z4001⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4102,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1109,(R u44 Z2174 44),Z3412⟩,⟨Z478,(R Z1313 u58 58),Z2432,Z3778⟩,⟨(R u7 Z714 7),Z1542,(R u101 Z2742 101),Z3943⟩,⟨Z908,Z1712,(R u60 (R u57 Z3003 57) 60),Z4020⟩⟩,⟨⟨⟨Z288,Z4120,Z288,Z288⟩,(R u7 Z1149 7),(R u60 (R u44 Z2242 44) 60),Z3512⟩,⟨Z526,(R (R Z1391 u89 89) u123 123),(R (R Z2487 u108 108) u128 128),Z3841⟩,⟨Z775,Z1564,(R u120 Z2791 120),(R Z3963 u14 14)⟩,⟨Z964,(R u44 Z1827 44),(R Z3180 u58 58),(R Z4038 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4063,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1018,(R u101 Z1940 101),Z3267⟩,⟨⟨(R u71 Z364 71),Z4152,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1209,Z2361,Z3589⟩,⟨Z611,Z1487,(R (R Z2641 u113 113) u123 123),Z3900⟩,⟨(R u1 Z823 1),Z1594,Z2858,(R Z3987 u100 100)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4084,(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z1070 u69 69),(R u57 Z2074 57),Z3328⟩,⟨(R (R Z436 u89 89) u105 105),(R u57 Z1239 57),Z2381,Z3666⟩,⟨Z696,Z1518,Z2677,Z3925⟩,⟨Z887,Z1653,(R u57 Z2925 57),Z4006⟩⟩,⟨⟨⟨Z155,(R Z4106 u100 100),Z155,Z155⟩,Z1125,(R (R Z2218 u105 105) u108 108),Z3443⟩,⟨Z483,Z1341,(R u44 Z2442 44),Z3786⟩,⟨(R u71 Z733 71),Z1550,Z2762,(R Z3948 u100 100)⟩,⟨Z917,Z1756,(R u57 Z3014 57),Z4024⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4130,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u71 Z1167 71),(R u37 Z2285 37),Z3530⟩,⟨Z545,Z1422,Z2541,Z3868⟩,⟨Z787,Z1569,(R u120 Z2795 120),(R (R Z3968 u14 14) u100 100)⟩,⟨Z974,(R u101 Z1890 101),(R (R Z3208 u125 125) u128 128),Z4042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4067 u100 100),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1023,(R u37 (R u7 Z1973 7) 37),Z3274⟩,⟨⟨(R u71 Z368 71),Z4160,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u120 Z1215 120),Z2367,Z3610⟩,⟨Z635,(R (R Z1498 u89 89) u125 125),(R (R Z2646 u113 113) u123 123),Z3904⟩,⟨(R (R Z859 u89 89) u113 113),Z1600,(R u120 Z2897 120),Z3991⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4089,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1080,(R u44 Z2121 44),Z3341⟩,⟨Z456,(R u57 Z1248 57),Z2409,Z3746⟩,⟨Z700,Z1531,(R u37 Z2703 37),Z3929⟩,⟨Z895,(R Z1657 u128 128),(R u122 (R u121 Z2978 121) 122),Z4010⟩⟩,⟨⟨⟨Z179,(R Z4112 u100 100),Z179,Z179⟩,Z1129,(R u60 (R u44 Z2226 44) 60),Z3472⟩,⟨Z493,(R Z1364 u28 28),Z2465,Z3810⟩,⟨(R u71 Z745 71),Z1555,Z2773,Z3952⟩,⟨Z940,(R Z1762 u100 100),(R u57 Z3106 57),Z4028⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4134,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u71 Z1174 71),(R u101 Z2311 101),Z3550⟩,⟨(R u44 Z555 44),Z1428,(R Z2563 u58 58),Z3876⟩,⟨Z794,Z1580,Z2817,(R Z3972 u14 14)⟩,⟨(R Z992 u28 28),(R u101 Z1898 101),Z3234,Z4048⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4071,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z1046 u5 5),(R u101 (R u71 Z1999 71) 101),(R u60 Z3283 60)⟩,⟨Z387,(R u120 Z1221 120),Z2371,Z3616⟩,⟨(R Z651 u69 69),Z1502,Z2651,Z3909⟩,⟨Z873,Z1606,(R u120 Z2908 120),Z3997⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4093,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1103,(R u44 Z2132 44),Z3385⟩,⟨Z470,Z1288,Z2418,Z3762⟩,⟨Z704,Z1537,(R u37 Z2714 37),(R Z3939 u14 14)⟩,⟨Z903,(R u37 (R u1 Z1677 1) 37),(R u122 (R u121 Z2982 121) 122),Z4016⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4116,(R Z190 u100 100),(R Z190 u100 100)⟩,(R u7 Z1139 7),(R u60 (R u44 Z2235 44) 60),Z3505⟩,⟨Z515,Z1384,(R Z2483 u108 108),Z3825⟩,⟨(R u71 Z751 71),Z1559,(R u120 Z2783 120),Z3958⟩,⟨Z950,(R Z1813 u100 100),(R u57 Z3118 57),Z4034⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4140,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1183,Z2332,Z3568⟩,⟨Z586,Z1437,(R Z2590 u113 113),Z3881⟩,⟨Z798,Z1584,(R u120 Z2834 120),(R Z3978 u14 14)⟩,⟨Z999,(R u37 Z1913 37),Z3257,(R Z4053 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4058,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1005,(R u101 Z1937 101),(R (R Z3262 u123 123) u128 128)⟩,⟨⟨(R u7 Z342 7),Z4147,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1196,Z2356,Z3575⟩,⟨(R Z597 u108 108),Z1470,Z2616,Z3896⟩,⟨Z803,Z1590,Z2843,Z3983⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4078,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1058,(R u120 Z2057 120),Z3324⟩,⟨(R u65 Z415 65),(R u120 Z1226 120),Z2376,Z3661⟩,⟨Z685,Z1511,(R u60 Z2662 60),Z3922⟩,⟨Z881,Z1633,(R u57 Z2920 57),Z4002⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4103 u100 100),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1121,(R u44 Z2177 44),Z3422⟩,⟨Z479,(R (R Z1314 u28 28) u58 58),Z2434,Z3780⟩,⟨(R u7 Z716 7),Z1543,(R (R Z2748 u113 113) u125 125),Z3944⟩,⟨Z909,Z1724,(R u57 Z3010 57),Z4021⟩⟩,⟨⟨⟨Z289,Z4122,Z289,Z289⟩,(R u71 Z1161 71),(R u60 (R u44 Z2243 44) 60),Z3515⟩,⟨Z529,(R Z1392 u123 123),(R u57 Z2490 57),Z3854⟩,⟨Z778,Z1565,(R u120 Z2792 120),(R Z3964 u14 14)⟩,⟨Z969,(R u44 Z1833 44),(R Z3181 u58 58),Z4039⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4064,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1019,(R u101 Z1941 101),Z3268⟩,⟨⟨(R u71 Z365 71),Z4153,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1210,Z2362,Z3591⟩,⟨(R (R Z621 u5 5) u14 14),(R (R Z1495 u89 89) u125 125),(R (R Z2642 u113 113) u123 123),Z3901⟩,⟨(R u65 Z840 65),Z1595,(R u120 Z2888 120),Z3988⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4085,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1072 u69 69),Z2086,Z3333⟩,⟨Z440,(R u57 Z1242 57),Z2382,Z3670⟩,⟨Z697,Z1527,(R u120 Z2680 120),Z3926⟩,⟨Z891,(R Z1654 u128 128),(R u57 Z2927 57),Z4007⟩⟩,⟨⟨⟨Z161,(R Z4107 u100 100),Z161,Z161⟩,Z1126,(R (R (R Z2219 u105 105) u108 108) u123 123),Z3446⟩,⟨Z484,Z1352,(R u44 Z2448 44),Z3787⟩,⟨(R u71 Z736 71),Z1551,Z2770,Z3949⟩,⟨Z922,(R Z1759 u100 100),(R u57 Z3015 57),Z4025⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4131,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u71 Z1169 71),(R u37 Z2291 37),Z3545⟩,⟨Z546,Z1423,Z2542,Z3873⟩,⟨Z788,Z1571,Z2799,(R Z3969 u14 14)⟩,⟨Z977,(R u101 Z1891 101),Z3211,Z4043⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4068,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1025,(R u37 (R u7 Z1974 7) 37),(R u60 Z3276 60)⟩,⟨⟨(R u71 Z369 71),Z4161,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u120 Z1217 120),Z2368,Z3613⟩,⟨Z644,(R (R Z1499 u89 89) u125 125),Z2647,Z3905⟩,⟨Z864,Z1603,(R u120 Z2904 120),Z3992⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4090,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1083,Z2124,Z3353⟩,⟨(R Z462 u14 14),(R u57 Z1250 57),Z2411,Z3752⟩,⟨Z701,Z1532,(R u37 Z2706 37),Z3930⟩,⟨Z897,(R Z1658 u128 128),(R u122 (R u121 Z2979 121) 122),Z4011⟩⟩,⟨⟨⟨Z181,(R Z4113 u100 100),Z181,Z181⟩,(R u7 Z1132 7),(R u60 (R u44 Z2229 44) 60),Z3473⟩,⟨Z496,(R Z1365 u28 28),Z2470,Z3820⟩,⟨(R u71 Z746 71),Z1556,(R Z2776 u56 56),Z3953⟩,⟨Z945,Z1765,(R u57 Z3110 57),Z4029⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4135,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u71 Z1175 71),(R u101 Z2317 101),Z3563⟩,⟨(R u44 Z559 44),Z1431,(R Z2565 u58 58),Z3877⟩,⟨Z795,Z1581,(R Z2829 u56 56),(R Z3973 u14 14)⟩,⟨(R Z994 u28 28),(R u101 Z1901 101),Z3235,Z4049⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4072,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1051,(R u101 (R u71 Z2000 71) 101),Z3317⟩,⟨(R u1 Z389 1),Z1222,Z2372,Z3619⟩,⟨Z679,Z1504,(R u60 Z2655 60),Z3910⟩,⟨Z875,Z1614,(R (R u120 Z2909 120) u128 128),Z3998⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4094,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1105,(R u122 Z2162 122),Z3386⟩,⟨Z472,(R (R Z1310 u28 28) u58 58),Z2420,Z3763⟩,⟨(R u7 Z707 7),Z1538,(R u37 Z2716 37),Z3940⟩,⟨Z904,(R u37 (R u1 Z1678 1) 37),(R u60 (R u57 Z3000 57) 60),Z4017⟩⟩,⟨⟨⟨Z284,Z4117,Z284,Z284⟩,(R u7 Z1145 7),(R u60 (R u44 Z2237 44) 60),Z3506⟩,⟨Z522,(R Z1388 u89 89),(R (R Z2484 u108 108) u128 128),Z3830⟩,⟨Z754,Z1560,Z2786,Z3959⟩,⟨Z952,(R Z1814 u100 100),Z3158,Z4035⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z4141,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1184,Z2335,Z3569⟩,⟨Z593,(R Z1444 u124 124),Z2594,Z3882⟩,⟨Z799,Z1585,(R u120 Z2836 120),(R Z3979 u14 14)⟩,⟨Z1000,(R u101 Z1932 101),(R (R (R Z3258 u123 123) u125 125) u128 128),Z4054⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4059,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1008,(R u101 Z1938 101),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u71 Z361 71),Z4148,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1199,Z2358,Z3577⟩,⟨(R Z598 u108 108),Z1471,Z2618,(R Z3898 u14 14)⟩,⟨Z804,Z1591,Z2847,Z3984⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4079 u100 100),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1064,(R Z2059 u100 100),Z3325⟩,⟨(R u65 Z418 65),(R u120 Z1227 120),Z2378,Z3663⟩,⟨Z687,Z1513,(R u60 Z2667 60),Z3923⟩,⟨Z882,Z1634,(R u57 Z2922 57),Z4004⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4104 u100 100),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1123,Z2214,Z3425⟩,⟨Z480,(R u122 Z1332 122),Z2435,Z3783⟩,⟨(R u7 Z720 7),Z1546,Z2753,Z3945⟩,⟨Z914,Z1726,(R u57 Z3012 57),(R Z4022 u100 100)⟩⟩,⟨⟨⟨Z290,Z4128,Z290,Z290⟩,(R u71 Z1163 71),Z2276,Z3519⟩,⟨Z535,(R (R Z1393 u89 89) u123 123),(R u57 Z2499 57),Z3861⟩,⟨(R Z780 u14 14),Z1566,(R u120 Z2793 120),(R Z3965 u14 14)⟩,⟨Z970,(R u37 Z1885 37),(R Z3183 u58 58),Z4040⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4065,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1021,Z1957,(R u60 Z3270 60)⟩,⟨⟨(R u71 Z366 71),Z4156,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u120 Z1212 120),Z2365,Z3593⟩,⟨Z628,(R (R Z1496 u89 89) u125 125),(R Z2643 u113 113),Z3902⟩,⟨(R u65 Z843 65),Z1597,(R u120 Z2891 120),Z3989⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4086,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1075 u69 69),Z2117,Z3335⟩,⟨Z450,(R u57 Z1244 57),Z2404,Z3699⟩,⟨Z698,Z1528,(R u120 Z2686 120),Z3927⟩,⟨Z892,(R Z1655 u128 128),(R (R u57 Z2929 57) u58 58),Z4008⟩⟩,⟨⟨⟨Z163,(R Z4108 u100 100),Z163,Z163⟩,Z1127,(R (R (R Z2220 u105 105) u108 108) u123 123),Z3449⟩,⟨Z485,(R Z1362 u28 28),Z2459,Z3789⟩,⟨(R u71 Z739 71),Z1553,Z2771,Z3950⟩,⟨Z926,(R Z1760 u100 100),(R u60 (R u44 Z3069 44) 60),Z4026⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4132,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u71 Z1171 71),(R u37 Z2294 37),Z3547⟩,⟨(R u44 Z550 44),Z1425,Z2545,Z3874⟩,⟨Z790,Z1572,Z2804,(R Z3970 u14 14)⟩,⟨Z983,(R u101 Z1892 101),Z3232,Z4044⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4069,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1028,(R u101 (R u71 Z1988 71) 101),(R u60 Z3277 60)⟩,⟨⟨(R u71 Z370 71),Z4167,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1219,Z2369,Z3614⟩,⟨(R Z647 u69 69),Z1500,(R u60 Z2649 60),Z3906⟩,⟨Z868,Z1604,(R (R u120 Z2906 120) u128 128),Z3993⟩⟩,⟨⟨⟨Z87,Z4091,Z87,Z87⟩,Z1089,(R u44 Z2128 44),Z3382⟩,⟨Z467,(R u57 Z1251 57),Z2414,Z3755⟩,⟨Z702,Z1534,(R u37 Z2710 37),Z3936⟩,⟨Z901,(R u37 (R u1 Z1666 1) 37),(R u122 (R u121 Z2980 121) 122),Z4012⟩⟩,⟨⟨⟨Z184,Z4114,Z184,Z184⟩,(R u7 Z1135 7),(R u60 (R u44 Z2231 44) 60),Z3488⟩,⟨Z499,(R Z1366 u28 28),Z2476,Z3823⟩,⟨(R u71 Z748 71),Z1557,(R u120 Z2780 120),Z3954⟩,⟨Z947,Z1773,(R u57 Z3111 57),Z4032⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4138,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1177,(R (R Z2325 u105 105) u125 125),Z3564⟩,⟨Z577,Z1432,(R Z2566 u58 58),Z3879⟩,⟨Z796,Z1582,(R Z2830 u56 56),(R Z3974 u14 14)⟩,⟨(R Z996 u28 28),(R u101 (R Z1904 u69 69) 101),Z3236,Z4050⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4073,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1053,Z2011,Z3319⟩,⟨(R u1 Z392 1),(R u120 Z1223 120),Z2373,Z3620⟩,⟨Z680,Z1505,(R u60 Z2656 60),(R Z3915 u100 100)⟩,⟨Z877,(R Z1628 u28 28),(R (R u120 Z2910 120) u128 128),Z3999⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4099,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1107,(R (R Z2165 u105 105) u108 108),Z3388⟩,⟨Z473,(R (R Z1311 u28 28) u58 58),Z2427,Z3775⟩,⟨(R u7 Z710 7),Z1540,(R u101 Z2729 101),Z3941⟩,⟨Z906,(R u101 (R u65 Z1692 65) 101),(R u60 (R u57 Z3001 57) 60),Z4018⟩⟩,⟨⟨⟨Z285,Z4118,Z285,Z285⟩,(R u7 Z1146 7),(R u60 (R u44 Z2239 44) 60),Z3508⟩,⟨Z523,(R (R Z1389 u89 89) u123 123),(R Z2485 u128 128),Z3833⟩,⟨Z764,Z1562,Z2788,(R Z3960 u14 14)⟩,⟨Z958,(R u44 Z1820 44),Z3161,Z4036⟩⟩,⟨⟨⟨Z334,Z4142,Z334,Z334⟩,Z1187,Z2341,Z3570⟩,⟨(R Z594 u108 108),(R Z1445 u124 124),Z2601,Z3883⟩,⟨Z800,Z1586,(R u120 Z2837 120),Z3980⟩,⟨Z1002,(R u101 Z1933 101),(R (R (R Z3259 u123 123) u125 125) u128 128),Z4055⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4060,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1017,(R u101 Z1939 101),(R u60 Z3265 60)⟩,⟨⟨(R u71 Z362 71),Z4151,(R u71 Z362 71),(R u71 Z362 71)⟩,(R Z1205 u56 56),Z2359,Z3579⟩,⟨Z599,Z1475,Z2619,Z3899⟩,⟨(R u1 Z814 1),Z1592,Z2850,Z3985⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4080 u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1067,(R u57 Z2067 57),Z3327⟩,⟨(R u65 Z424 65),(R u120 Z1228 120),Z2380,Z3665⟩,⟨Z688,Z1515,(R u120 Z2674 120),Z3924⟩,⟨Z884,Z1637,(R u57 Z2923 57),(R Z4005 u100 100)⟩⟩,⟨⟨⟨Z141,(R Z4105 u100 100),Z141,Z141⟩,Z1124,(R (R (R Z2217 u105 105) u108 108) u123 123),Z3441⟩,⟨Z482,(R Z1335 u89 89),(R u44 Z2436 44),Z3784⟩,⟨(R u7 Z722 7),Z1548,Z2758,Z3947⟩,⟨Z915,Z1728,(R u57 Z3013 57),Z4023⟩⟩,⟨⟨⟨Z293,Z4129,Z293,Z293⟩,(R u71 Z1165 71),(R u37 Z2278 37),Z3524⟩,⟨Z540,Z1421,(R u57 Z2503 57),Z3866⟩,⟨Z785,Z1568,(R u120 Z2794 120),(R Z3967 u14 14)⟩,⟨Z971,(R u37 (R Z1888 u5 5) 37),(R Z3184 u58 58),Z4041⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4066,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1022,(R u37 (R u7 Z1971 7) 37),(R u60 Z3271 60)⟩,⟨⟨(R u71 Z367 71),Z4157,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1213,Z2366,Z3596⟩,⟨Z631,(R Z1497 u125 125),(R (R Z2644 u113 113) u123 123),Z3903⟩,⟨(R u65 Z849 65),Z1598,(R u120 Z2895 120),Z3990⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4088,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1076,(R u44 Z2118 44),Z3339⟩,⟨Z454,(R u57 Z1245 57),Z2408,Z3742⟩,⟨Z699,Z1529,(R (R Z2697 u100 100) u124 124),Z3928⟩,⟨Z894,(R Z1656 u128 128),(R u122 (R u121 Z2977 121) 122),Z4009⟩⟩,⟨⟨⟨Z178,(R Z4109 u100 100),Z178,Z178⟩,Z1128,(R (R Z2222 u105 105) u123 123),Z3469⟩,⟨Z491,(R Z1363 u28 28),Z2463,Z3792⟩,⟨(R u71 Z742 71),Z1554,Z2772,Z3951⟩,⟨Z935,(R Z1761 u100 100),(R (R u60 (R (R Z3074 u28 28) u58 58) 60) u188 188),Z4027⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4133,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u71 Z1172 71),(R u101 Z2304 101),Z3548⟩,⟨(R u44 Z553 44),Z1426,Z2554,Z3875⟩,⟨Z791,Z1577,Z2806,(R Z3971 u14 14)⟩,⟨(R Z991 u28 28),(R u101 Z1896 101),Z3233,Z4045⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4070,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1032,(R u101 (R u71 Z1997 71) 101),Z3280⟩,⟨Z386,Z1220,Z2370,Z3615⟩,⟨(R Z649 u69 69),Z1501,Z2650,Z3908⟩,⟨Z869,Z1605,(R (R u120 Z2907 120) u128 128),Z3994⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4092,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1098,(R u44 Z2130 44),Z3384⟩,⟨Z469,(R u57 Z1254 57),Z2415,Z3756⟩,⟨Z703,Z1536,(R u37 Z2712 37),Z3938⟩,⟨Z902,(R u37 (R u1 Z1672 1) 37),(R u122 (R u121 Z2981 121) 122),Z4015⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4115,(R Z189 u100 100),(R Z189 u100 100)⟩,(R u7 Z1137 7),(R u60 (R u44 Z2233 44) 60),Z3501⟩,⟨Z503,Z1373,(R (R Z2482 u108 108) u128 128),Z3824⟩,⟨(R u71 Z749 71),Z1558,(R u120 Z2781 120),Z3955⟩,⟨Z948,Z1787,(R u57 Z3112 57),Z4033⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4139,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1182,Z2329,Z3566⟩,⟨Z583,Z1434,(R Z2567 u58 58),Z3880⟩,⟨Z797,Z1583,(R u120 Z2833 120),(R Z3975 u14 14)⟩,⟨Z997,(R u37 Z1910 37),Z3237,Z4052⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4074,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1054,(R u120 Z2051 120),Z3321⟩,⟨(R u1 Z398 1),(R u120 Z1224 120),Z2374,Z3644⟩,⟨Z682,Z1507,Z2657,(R Z3916 u100 100)⟩,⟨Z879,(R Z1629 u28 28),(R (R u120 Z2911 120) u128 128),Z4000⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4100,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1108,Z2170,Z3390⟩,⟨Z477,(R (R Z1312 u28 28) u58 58),Z2430,Z3776⟩,⟨(R u7 Z713 7),Z1541,(R u101 Z2736 101),Z3942⟩,⟨Z907,(R u101 (R u65 Z1698 65) 101),(R u60 (R u57 Z3002 57) 60),Z4019⟩⟩,⟨⟨⟨Z287,Z4119,Z287,Z287⟩,(R u7 Z1148 7),(R u60 (R u44 Z2240 44) 60),Z3509⟩,⟨Z525,(R (R Z1390 u89 89) u123 123),(R (R Z2486 u108 108) u128 128),Z3835⟩,⟨Z768,Z1563,(R u120 Z2790 120),(R Z3961 u14 14)⟩,⟨Z961,Z1822,Z3173,Z4037⟩⟩,⟨⟨⟨(R u7 Z339 7),Z4145,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1193,Z2346,Z3572⟩,⟨(R Z595 u108 108),Z1447,Z2607,Z3886⟩,⟨Z801,Z1588,(R u120 Z2839 120),Z3981⟩,⟨Z1003,(R u101 Z1934 101),(R (R (R Z3260 u123 123) u125 125) u128 128),Z4056⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
